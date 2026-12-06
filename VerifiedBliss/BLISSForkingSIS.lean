/-
BLISS (Ducas, Durmus, Lepoint, Lyubashevsky, CRYPTO 2013, ePrint 2013/383),
Theorem 3.2: 2-forking extraction from a `mod 2q` verification relation down
to a homogeneous Ring-SIS relation modulo `q`.

A pair of accepting transcripts shares the commitment image and differs in
the binary challenge. Subtracting the two `mod 2q` equations cancels the
public commitment. The leftover challenge term is a multiple of `q`, so it
vanishes modulo `q` and the response difference is a Ring-SIS witness.
The same arithmetic rules out the zero witness: a one-bit challenge gap
cannot be absorbed by a multiple of `2q`.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedBliss

/--
From `L₁ + q c₁ ≡ L₂ + q c₂ (mod 2q)`, deduce `q ∣ (L₁ - L₂)`.
Modulo `q` the challenge gap `q (c₁ - c₂)` is zero, so the extracted
relation is the homogeneous congruence `L₁ - L₂ ≡ 0 (mod q)`.
The explicit cofactor is `m = 2 k - (c₁ - c₂)`.
-/
theorem mod_2q_to_mod_q_annihilates_challenge (L1 L2 q c1 c2 : ℤ)
    (hmod : ∃ k : ℤ, (L1 + q * c1) - (L2 + q * c2) = (2 * q) * k) :
    ∃ m : ℤ, L1 - L2 = q * m := by
  obtain ⟨k, hk⟩ := hmod
  refine ⟨2 * k - (c1 - c2), ?_⟩
  calc
    L1 - L2
        = ((L1 + q * c1) - (L2 + q * c2)) - q * (c1 - c2) := by ring
    _ = (2 * q) * k - q * (c1 - c2) := by rw [hk]
    _ = q * (2 * k - (c1 - c2)) := by ring

/--
A trivial collision `L₁ = L₂` (response gap zero) cannot arise from two
distinct binary challenges. With `|c₁ - c₂| ≤ 1` and `c₁ ≠ c₂` the gap is
`±1`, and `q * (±1) = 2 q k` forces `±1 = 2 k` in `ℤ`.
-/
theorem mod_2q_prevents_trivial_zero_collision (L1 L2 q c1 c2 k : ℤ)
    (hrel : (L1 + q * c1) - (L2 + q * c2) = (2 * q) * k)
    (hL : L1 = L2) (hq : 0 < q) (habs : |c1 - c2| ≤ 1) (hne : c1 ≠ c2) :
    False := by
  have hmul : q * (c1 - c2) = q * (2 * k) := by
    calc
      q * (c1 - c2) = (L1 + q * c1) - (L2 + q * c2) := by rw [hL]; ring
      _ = (2 * q) * k := hrel
      _ = q * (2 * k) := by ring
  have hdiff : c1 - c2 = 2 * k := mul_left_cancel₀ (ne_of_gt hq) hmul
  rcases abs_le'.mp habs with ⟨hle, hneg⟩
  -- `|c₁ - c₂| ≤ 1` is `c₁ - c₂ ≤ 1` and `-(c₁ - c₂) ≤ 1`, so the gap is `±1`.
  omega

/--
Difference of two BLISS linear images. Each image is
`∑ⱼ (2 Aⱼ) z₁ⱼ + 2ᵈ z₂`. Subtracting cancels into the response gaps
`z₁ - z₁'` and `z₂,₁ - z₂,₂`, which are the coordinates of the extracted
Ring-SIS vector.
-/
theorem bliss_linear_part_diff {R : Type*} [CommRing R] {n : ℕ}
    (A z1 z1' : Fin n → R) (two_pow_d z2_1 z2_2 : R) :
    ((∑ j : Fin n, (2 * A j) * z1 j) + two_pow_d * z2_1) -
        ((∑ j : Fin n, (2 * A j) * z1' j) + two_pow_d * z2_2) =
      (∑ j : Fin n, (2 * A j) * (z1 j - z1' j)) + two_pow_d * (z2_1 - z2_2) := by
  have hsum :
      (∑ j : Fin n, (2 * A j) * z1 j) - (∑ j : Fin n, (2 * A j) * z1' j) =
        ∑ j : Fin n, (2 * A j) * (z1 j - z1' j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _hj
    ring
  calc
    ((∑ j : Fin n, (2 * A j) * z1 j) + two_pow_d * z2_1) -
        ((∑ j : Fin n, (2 * A j) * z1' j) + two_pow_d * z2_2)
        = ((∑ j : Fin n, (2 * A j) * z1 j) - (∑ j : Fin n, (2 * A j) * z1' j)) +
            two_pow_d * (z2_1 - z2_2) := by ring
    _ = (∑ j : Fin n, (2 * A j) * (z1 j - z1' j)) + two_pow_d * (z2_1 - z2_2) := by
      rw [hsum]

/--
Triangle bound on an extracted witness. Each transcript coordinate is
bounded by `B₁` (response) or `B₂` (dropped-bit / challenge-scaled term),
so the fork difference is at most twice that bound.
-/
theorem bliss_extracted_sis_bound (z1 z1' d1 d2 B1 B2 : ℤ)
    (hz1 : |z1| ≤ B1) (hz1' : |z1'| ≤ B1) (hd1 : |d1| ≤ B2) (hd2 : |d2| ≤ B2) :
    |z1 - z1'| ≤ 2 * B1 ∧ |d1 - d2| ≤ 2 * B2 := by
  constructor
  · calc
      |z1 - z1'| = |z1 + (-z1')| := by ring_nf
      _ ≤ |z1| + |-z1'| := abs_add_le z1 (-z1')
      _ = |z1| + |z1'| := by rw [abs_neg]
      _ ≤ B1 + B1 := add_le_add hz1 hz1'
      _ = 2 * B1 := by ring
  · calc
      |d1 - d2| = |d1 + (-d2)| := by ring_nf
      _ ≤ |d1| + |-d2| := abs_add_le d1 (-d2)
      _ = |d1| + |d2| := by rw [abs_neg]
      _ ≤ B2 + B2 := add_le_add hd1 hd2
      _ = 2 * B2 := by ring

end VerifiedBliss
