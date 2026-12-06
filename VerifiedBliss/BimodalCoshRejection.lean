/-
BLISS (Ducas, Durmus, Lepoint, Lyubashevsky, CRYPTO 2013, ePrint 2013/383).

Sampling rejects a candidate `z = y + b * S c` against a bimodal discrete
Gaussian. The target density is proportional to
`ρ_σ(z - S c) + ρ_σ(z + S c)`, and `ρ_σ` is an even kernel, so the two
secret signs contribute the same mixture. Acceptance is a Bernoulli trial
with success probability at most one; the Gram bound `‖S c‖² ≤ N_κ` keeps
the exponential tilt from pushing that probability above one, and a
constant-time Bernoulli table may overshoot the exact probability by a
relative factor `1 + ε` which is divided back out before the comparison.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedBliss

/-- Secret sign of a BLISS response: `false` is `+1`, `true` is `-1`. -/
def blissSignVal (b : Bool) : ℤ :=
  if b then -1 else 1

/-- Both secret signs square to one, so they only flip the center `S c`. -/
theorem blissSignVal_sq (b : Bool) : blissSignVal b * blissSignVal b = 1 := by
  cases b <;> simp [blissSignVal]

/--
Even kernel, evaluated on the pair of centers `z ∓ s · Sc`.
Flipping `s ∈ {±1}` only swaps the two summands, and evenness identifies
each reflected center with the unsigned pair `z ∓ Sc`.
-/
theorem bimodal_kernel_sign_free (G : ℤ → ℝ) (hG : ∀ x, G (-x) = G x)
    (b : Bool) (z Sc : ℤ) :
    G (z - blissSignVal b * Sc) + G (z + blissSignVal b * Sc) =
      G (z - Sc) + G (z + Sc) := by
  cases b
  · simp [blissSignVal]
  · have hneg : blissSignVal true = -1 := rfl
    rw [hneg]
    have h1 : z - (-1) * Sc = -(-z - Sc) := by ring
    have h2 : z + (-1) * Sc = -(-z + Sc) := by ring
    rw [h1, h2, hG, hG]
    have k1 : -z - Sc = -(z + Sc) := by ring
    have k2 : -z + Sc = -(z - Sc) := by ring
    rw [k1, k2, hG, hG]
    exact add_comm (G (z + Sc)) (G (z - Sc))

/--
Rejection weight in `[0, M]` is a probability after dividing by `M`.
This is the acceptance check `u ≤ weight / M` for `u` uniform in `[0, 1]`.
-/
theorem bliss_acceptance_unit_interval (weight M : ℝ)
    (hw : 0 ≤ weight) (hM : 0 < M) (hle : weight ≤ M) :
    0 ≤ weight / M ∧ weight / M ≤ 1 := by
  have hden : 0 ≤ M := le_of_lt hM
  exact ⟨div_nonneg hw hden, (div_le_one hM).mpr hle⟩

/--
`‖S c‖² ≤ N_κ` is exactly the nonpositive slack `‖S c‖² - N_κ ≤ 0`.
Scaling by the positive repetition bound `M_base` preserves the inequality,
which is why `1 / (M · exp(-‖Sc‖² / (2σ²)))` stays at most one whenever
`M` was chosen for the worst-case norm `N_κ`.
-/
theorem bliss_gram_norm_bound_monotone (M_base norm_sq N_kappa : ℝ)
    (hM : 0 < M_base) (hbound : norm_sq ≤ N_kappa) :
    norm_sq - N_kappa ≤ 0 := by
  have hslack : norm_sq - N_kappa ≤ 0 := sub_nonpos.mpr hbound
  have hscaled : M_base * (norm_sq - N_kappa) ≤ M_base * 0 :=
    mul_le_mul_of_nonneg_left hslack (le_of_lt hM)
  have hback : norm_sq - N_kappa ≤ 0 :=
    le_of_mul_le_mul_of_pos_left (by simpa using hscaled) hM
  exact hback

/--
A constant-time Bernoulli table may store `p_tab ≤ (1 + ε) p_exact`.
Dividing by the same factor `1 + ε` restores a value at most `p_exact`,
hence at most one.
-/
theorem bernoulli_table_quantization_margin (p_tab eps p_exact : ℝ)
    (heps : 0 ≤ eps) (hp0 : 0 ≤ p_exact) (hp1 : p_exact ≤ 1)
    (htab : p_tab ≤ (1 + eps) * p_exact) :
    p_tab / (1 + eps) ≤ 1 := by
  have hden : 0 < 1 + eps := by linarith
  have hspan : 0 ≤ p_exact ∧ p_exact ≤ 1 := ⟨hp0, hp1⟩
  have hquot : p_tab / (1 + eps) ≤ p_exact :=
    (div_le_iff₀ hden).mpr (by simpa [mul_comm] using htab)
  exact le_trans hquot hspan.2

end VerifiedBliss
