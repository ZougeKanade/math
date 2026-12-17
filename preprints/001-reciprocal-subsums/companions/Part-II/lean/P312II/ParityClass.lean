module

public import P312II.BlockDet
public import P312II.DetSize
public import P312II.ModImage

/-! Cardinal lower bound from a nonsingular integer matrix with small determinant. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

def parityClass (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2) (x : ℝ)
    (s : Fin u → ZMod 2) : Finset ℕ :=
  T.P.filter (fun p => hashSig T c x p = s)

@[simp] lemma mem_parityClass (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (x : ℝ) (s : Fin u → ZMod 2) (p : ℕ) :
    p ∈ parityClass T c x s ↔ p ∈ T.P ∧ hashSig T c x p = s := by
  simp [parityClass]

lemma parityClass_subset (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (x : ℝ) (s : Fin u → ZMod 2) : parityClass T c x s ⊆ T.P := by
  intro p hp
  exact (mem_parityClass T c x s p).mp hp |>.1

lemma parityClass_card_le (T : TableData) {u : ℕ} (c : Fin u → T.Q → ZMod 2)
    (x : ℝ) (s : Fin u → ZMod 2) : (parityClass T c x s).card ≤ T.P.card :=
  Finset.card_le_card (parityClass_subset T c x s)

lemma modImage_card_sq_ge_two_pow {r M : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (hdet : A.det ≠ 0)
    (hlt : (A.det.natAbs : ℝ) ^ 2 < (2 : ℝ) ^ (M * r)) :
    (2 ^ M) ^ r ≤ (Nat.card (modImage r (2 ^ M) A)) ^ 2 := by
  classical
  by_cases hr : r = 0
  · subst r
    rw [Matrix.det_fin_zero] at hdet
    have hlow := modImage_card_lower (n := 0) (q := 2 ^ M) (by positivity) A hdet
    rw [Matrix.det_fin_zero] at hlow
    let c := Nat.card (modImage 0 (2 ^ M) A)
    have hc : 1 ≤ c := by simpa [c] using hlow
    have hc2 : 1 ≤ c ^ 2 := by
      calc 1 ≤ c := hc
        _ = c * 1 := (mul_one c).symm
        _ ≤ c * c := Nat.mul_le_mul_left c hc
        _ = c ^ 2 := by rw [pow_two]
    simpa [c] using hc2
  · let q := 2 ^ M
    let c := Nat.card (modImage r q A)
    have hq0 : 0 < q := by positivity
    have hlow := modImage_card_lower (n := r) (q := q) hq0 A hdet
    have hdetposNat : 0 < A.det.natAbs := Int.natAbs_pos.mpr hdet
    have hdetposR : 0 < (A.det.natAbs : ℝ) := by exact_mod_cast hdetposNat
    have hlowR : (q : ℝ) ^ r ≤ (c : ℝ) * (A.det.natAbs : ℝ) := by
      exact_mod_cast hlow
    have hqr : (2 : ℝ) ^ (M * r) = (q : ℝ) ^ r := by
      rw [pow_mul]
      simp [q]
    have hltq : (A.det.natAbs : ℝ) ^ 2 < (q : ℝ) ^ r := by
      simpa [hqr] using hlt
    have hdet_lt_c : (A.det.natAbs : ℝ) < (c : ℝ) := by
      nlinarith [hdetposR, hlowR, hltq]
    have hsq : (q : ℝ) ^ r < (c : ℝ) ^ 2 := by
      nlinarith [hlowR, hdet_lt_c, hdetposR]
    have hsqNat : q ^ r < c ^ 2 := by exact_mod_cast hsq
    exact le_of_lt hsqNat

end
end P312II
