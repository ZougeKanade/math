module

public import P312II.SampleResidue

@[expose] public section

open scoped BigOperators Classical

namespace P312II

noncomputable section

lemma floor_distance_gt_of_valMinAbs_gt {p U : ℕ} {t : ℝ} (hp : 0 < p) (hU : 2 * U < p)
    (ht0 : 0 ≤ t) (hval : U < (ZMod.valMinAbs ((Nat.floor t : ℕ) : ZMod p)).natAbs) :
    (U : ℝ) - 1 < |t - ((round (t / (p : ℝ)) : ℤ) : ℝ) * (p : ℝ)| := by
  let q : ℕ := Nat.floor t
  have hqv : U < (ZMod.valMinAbs (q : ZMod p)).natAbs := by simpa [q] using hval
  have hle : (q : ℝ) ≤ t := Nat.floor_le ht0
  have hlt : t < (q : ℝ) + 1 := Nat.lt_floor_add_one t
  let m : ℤ := round (t / (p : ℝ))
  have hstrong := abs_sub_mul_of_valMinAbs_gt hp hU hqv m
  have htri : |(q : ℝ) - (m : ℝ) * (p : ℝ)| ≤
      |(q : ℝ) - t| + |t - (m : ℝ) * (p : ℝ)| := by
    have h := abs_add_le ((q : ℝ) - t) (t - (m : ℝ) * (p : ℝ))
    have hsum : ((q : ℝ) - t) + (t - (m : ℝ) * (p : ℝ)) =
        (q : ℝ) - (m : ℝ) * (p : ℝ) := by ring
    rwa [hsum] at h
  have hqtabs : |(q : ℝ) - t| = t - (q : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  change (U : ℝ) - 1 < |t - (m : ℝ) * (p : ℝ)|
  linarith

end

end P312II
