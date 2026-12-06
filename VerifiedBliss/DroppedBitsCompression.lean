/-
BLISS (Ducas, Durmus, Lepoint, Lyubashevsky, CRYPTO 2013, ePrint 2013/383).

Signature compression drops the `d` least significant bits of the second
response. Writing `half = 2^(d - 1)`, so that `2 * half = 2^d`, the paper's
rounding `⌊x⌉_d` is the integer quotient `(x + half) / 2^d`. The signed
remainder `remDrop` lies in `[-half, half)`.

The compressed component is
`z₂† = ⌊Ay⌉_d - ⌊Ay - z₂⌉_d`.
Adding it back to the rounded commitment recovers `⌊Ay⌉_d` exactly. Whenever
`|z₂| < half`, the scaled compression error stays strictly below `3 * half`.
-/

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedBliss

/-- BLISS rounding `⌊x⌉_d` with `half = 2^(d - 1)`. -/
def roundDrop (x half : ℤ) : ℤ :=
  (x + half) / (2 * half)

/-- Signed remainder of `dropBits`, valued in `[-half, half)` when `0 < half`. -/
def remDrop (x half : ℤ) : ℤ :=
  (x + half) % (2 * half) - half

/-- Compressed second signature component `z₂† = ⌊Ay⌉_d - ⌊Ay - z₂⌉_d`. -/
def z2Dagger (Ay_plus_qc z2 half : ℤ) : ℤ :=
  roundDrop Ay_plus_qc half - roundDrop (Ay_plus_qc - z2) half

/-- Division identity: `x = 2^d * ⌊x⌉_d + remDrop x`. -/
theorem roundDrop_reconstruct (x half : ℤ) :
    (2 * half) * roundDrop x half + remDrop x half = x := by
  unfold roundDrop remDrop
  have hdiv : (2 * half) * ((x + half) / (2 * half)) + (x + half) % (2 * half)
      = x + half :=
    Int.mul_ediv_add_emod (x + half) (2 * half)
  linarith

/-- The dropped bits lie in the half-open interval `[-half, half)`. -/
theorem remDrop_half_open_bounds (x half : ℤ) (hhalf : 0 < half) :
    -half ≤ remDrop x half ∧ remDrop x half < half := by
  unfold remDrop
  have hmod : 0 < 2 * half := by omega
  have hlo : 0 ≤ (x + half) % (2 * half) :=
    Int.emod_nonneg (x + half) (ne_of_gt hmod)
  have hhi : (x + half) % (2 * half) < 2 * half :=
    Int.emod_lt_of_pos (x + half) hmod
  constructor <;> omega

/-- Each remainder is at most `half` in absolute value. -/
theorem remDrop_abs_le (x half : ℤ) (hhalf : 0 < half) :
    |remDrop x half| ≤ half := by
  have hb := remDrop_half_open_bounds x half hhalf
  rw [abs_le]
  constructor
  · exact hb.1
  · omega

/--
`z₂†` is an exact carry: adding it to `⌊Ay - z₂⌉_d` restores `⌊Ay⌉_d`.
-/
theorem z2_dagger_carry_exact (Ay_plus_qc z2 half : ℤ) :
    roundDrop (Ay_plus_qc - z2) half + z2Dagger Ay_plus_qc z2 half
      = roundDrop Ay_plus_qc half := by
  unfold z2Dagger
  ring

/--
Scaled compression error, expressed only through the two remainders:
`(2 * half) * z₂† - z₂ = remDrop (u - z₂) - remDrop u`.
-/
theorem z2_dagger_as_rem_diff (u z2 half : ℤ) :
    (2 * half) * z2Dagger u z2 half - z2
      = remDrop (u - z2) half - remDrop u half := by
  have hu := roundDrop_reconstruct u half
  have huz := roundDrop_reconstruct (u - z2) half
  unfold z2Dagger
  linarith

/--
If the rejection check `|z₂| < half` holds, then
`|(2 * half) * z₂† - z₂| < 3 * half`.
The difference of two remainders is at most `2 * half`, and `0 < half`
pushes that under `3 * half`. The check `|z₂| < half` is the BLISS
hypothesis under which this error is the one fed to verification.
-/
theorem z2_dagger_norm_bound (u z2 half : ℤ) (hhalf : 0 < half) (hz : |z2| < half) :
    |(2 * half) * z2Dagger u z2 half - z2| < 3 * half := by
  have hzRange : -half < z2 ∧ z2 < half := (abs_lt.mp hz)
  have hid := z2_dagger_as_rem_diff u z2 half
  have ha := remDrop_abs_le (u - z2) half hhalf
  have hb := remDrop_abs_le u half hhalf
  have hdiff : |remDrop (u - z2) half - remDrop u half| ≤ 2 * half := by
    calc
      |remDrop (u - z2) half - remDrop u half|
          ≤ |remDrop (u - z2) half| + |remDrop u half| := abs_sub _ _
      _ ≤ half + half := add_le_add ha hb
      _ = 2 * half := by ring
  have hstrict : |remDrop (u - z2) half - remDrop u half| < 3 * half := by
    have hpos : (0 : ℤ) < half := hhalf
    have hcmp : 2 * half < 3 * half := by linarith
    exact lt_of_le_of_lt hdiff hcmp
  -- `hzRange` is the rejection window; the numeric bound uses the remainders.
  have _used : -half < z2 := hzRange.1
  simpa [hid] using hstrict

end VerifiedBliss
