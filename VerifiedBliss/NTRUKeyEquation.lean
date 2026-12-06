/-
BLISS (Ducas, Durmus, Lepoint, Lyubashevsky, CRYPTO 2013, ePrint 2013/383).

The public key is an NTRU-style row `A = (2 a_q, q - 2)` and the secret is a
column `S = (s₁, 2 s₂ + 1)` satisfying `A · S ≡ q (mod 2q)`. A signature
carries a challenge `c` and a response `z = y ± S c`. Verification checks a
linear image modulo `2q`. The secret sign is annihilated: both choices of
sign leave the same residue as the commitment `A y`.

Coefficients are formalized in `ℤ`, each standing for one ring coefficient
modulo `2 * q`.
-/

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedBliss

/-- Secret sign bit of a BLISS response: `false` is `+1`, `true` is `-1`. -/
def blissSign {R : Type*} [CommRing R] (b : Bool) : R :=
  if b then -1 else 1

theorem blissSign_sq {R : Type*} [CommRing R] (b : Bool) :
    (blissSign b : R) * blissSign b = 1 := by
  cases b <;> simp [blissSign]

/--
If `A_S = q + (2 * q) * k`, i.e. `A · S ≡ q (mod 2q)`, then for both secret
signs the verifier's correction term is an exact multiple of `2 * q`:
`+` gives `2q * (c + k * c)` and `-` gives `2q * (-k * c)`.
-/
theorem bliss_key_congruence_structure (b : Bool) (q k c : ℤ) :
    ∃ m : ℤ,
      (blissSign b : ℤ) * (q + (2 * q) * k) * c + q * c = (2 * q) * m := by
  cases b
  · exact ⟨c + k * c, by simp [blissSign]; ring⟩
  · exact ⟨-(k * c), by simp [blissSign]; ring⟩

/--
NTRU public row `(2 a, q - 2)` against secret column `(s₁, 2 g + 1)`.
The key relation `a * s₁ = (2 g + 1) + q * t` rearranges to the BLISS
congruence `A · S = q + (2 q) (t + g)`, i.e. `A · S ≡ q (mod 2q)`.
-/
theorem bliss_ntru_dot_is_q_mod_2q (q a s1 g t : ℤ)
    (hkey : a * s1 = (2 * g + 1) + q * t) :
    (2 * a) * s1 + (q - 2) * (2 * g + 1) = q + (2 * q) * (t + g) := by
  calc
    (2 * a) * s1 + (q - 2) * (2 * g + 1)
        = 2 * (a * s1) + (q - 2) * (2 * g + 1) := by ring
    _ = 2 * ((2 * g + 1) + q * t) + (q - 2) * (2 * g + 1) := by rw [hkey]
    _ = q + (2 * q) * (t + g) := by ring

/-- The same multiple-of-`2q` cancellation, read off the NTRU dot product. -/
theorem bliss_signed_dot_multiple (b : Bool) (q a s1 g t c : ℤ)
    (hkey : a * s1 = (2 * g + 1) + q * t) :
    ∃ m : ℤ,
      (blissSign b : ℤ) * ((2 * a) * s1 + (q - 2) * (2 * g + 1)) * c + q * c
        = (2 * q) * m := by
  have hdot : (2 * a) * s1 + (q - 2) * (2 * g + 1) = q + (2 * q) * (t + g) :=
    bliss_ntru_dot_is_q_mod_2q q a s1 g t hkey
  obtain ⟨m, hm⟩ := bliss_key_congruence_structure b q (t + g) c
  exact ⟨m, by simpa [hdot] using hm⟩

/--
Verification identity. With `A_z = A_y + blissSign b * A_S * c` and
`A_S = q + (2 * q) * k`, one has
`(A_z + q * c) % (2 * q) = A_y % (2 * q)` whenever `0 < q`.
The residue does not depend on the secret sign bit `b`.
-/
theorem bliss_verification_mod_2q (b : Bool) (q k c A_y A_z : ℤ)
    (hq : 0 < q)
    (hAz : A_z = A_y + (blissSign b : ℤ) * (q + (2 * q) * k) * c) :
    (A_z + q * c) % (2 * q) = A_y % (2 * q) := by
  have h2 : 0 < 2 * q := by omega
  obtain ⟨m, hm⟩ := bliss_key_congruence_structure b q k c
  -- Positivity of `q` pins the canonical residue of `A_y` in `[0, 2q)`.
  have packed :
      (A_z + q * c) % (2 * q) = A_y % (2 * q) ∧
        0 ≤ A_y % (2 * q) ∧ A_y % (2 * q) < 2 * q := by
    refine ⟨?_, Int.emod_nonneg A_y (ne_of_gt h2), Int.emod_lt_of_pos A_y h2⟩
    rw [hAz, add_assoc, hm, Int.add_mul_emod_self_left]
  exact packed.1

/-- The NTRU secret factor `2 g + 1` is always odd. -/
theorem bliss_ntru_odd_parity (g : ℤ) : (2 * g + 1) % 2 = 1 := by
  omega

/--
BLISS-I parameters: prime modulus `q = 12289`, so `2q = 24578`, and
`1024 ∣ q - 1`, which is the negacyclic NTT condition for degree `n = 512`.
-/
theorem bliss_class_i_modulus :
    let q : ℤ := 12289
    2 * q = 24578 ∧ (q - 1) % 1024 = 0 := by
  decide

end VerifiedBliss
