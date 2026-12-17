module

public import P312II.RankMono
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Pulling a bounded-degree evaluation space back through affine linear forms. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

lemma totalDegree_aeval_le {σ τ : Type*}
    (L : σ → MvPolynomial τ ℚ) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (p : MvPolynomial σ ℚ) :
    (MvPolynomial.aeval L p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  rw [MvPolynomial.aeval_monomial]
  have hprod : ((s.prod fun i k => L i ^ k)).totalDegree ≤ s.sum (fun _ e => e) := by
    rw [Finsupp.prod]
    calc (∏ i ∈ s.support, L i ^ s i).totalDegree
        ≤ ∑ i ∈ s.support, (L i ^ s i).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ s.support, s i * (L i).totalDegree := by
          apply Finset.sum_le_sum
          intro i hi
          exact MvPolynomial.totalDegree_pow (L i) (s i)
      _ ≤ ∑ i ∈ s.support, s i * 1 := by
          apply Finset.sum_le_sum
          intro i hi
          exact Nat.mul_le_mul_left (s i) (hL i)
      _ = s.sum (fun _ e => e) := by simp [Finsupp.sum]
  calc (MvPolynomial.C (p.coeff s) * s.prod (fun i k => L i ^ k)).totalDegree
      ≤ (MvPolynomial.C (p.coeff s)).totalDegree +
          (s.prod (fun i k => L i ^ k)).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + s.sum (fun _ e => e) := by
        rw [MvPolynomial.totalDegree_C]
        exact add_le_add_right hprod _
    _ = s.sum (fun _ e => e) := by rw [zero_add]
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs

lemma Hd_le_of_aeval (T S : TableData) (d : ℕ)
    (hP : S.P ⊆ T.P) (L : S.Q → MvPolynomial T.Q ℚ)
    (hLdeg : ∀ q, (L q).totalDegree ≤ 1)
    (heval : ∀ p ∈ S.P, ∀ f : MvPolynomial S.Q ℚ,
        evalAt S p f = evalAt T p (MvPolynomial.aeval L f)) :
    Hd S S.P d ≤ Hd T T.P d := by
  classical
  let pull : MvPolynomial.restrictTotalDegree S.Q ℚ d →ₗ[ℚ]
      MvPolynomial.restrictTotalDegree T.Q ℚ d :=
    { toFun := fun f => ⟨MvPolynomial.aeval L f.1, by
          rw [MvPolynomial.mem_restrictTotalDegree]
          have hfd : f.1.totalDegree ≤ d :=
            (MvPolynomial.mem_restrictTotalDegree (p := f.1) (m := d)).mp f.2
          exact (totalDegree_aeval_le L hLdeg f.1).trans hfd⟩
      map_add' := by intro f g; apply Subtype.ext; simp
      map_smul' := by intro a f; apply Subtype.ext; simp }
  let rho : (T.P → ℚ) →ₗ[ℚ] (S.P → ℚ) := {
    toFun := fun f p => f ⟨p.1, hP p.2⟩
    map_add' := by intro f g; rfl
    map_smul' := by intro a f; rfl }
  let gS : MvPolynomial.restrictTotalDegree S.Q ℚ d →ₗ[ℚ] (S.P → ℚ) :=
    evalMap S S.P d
  let hT : MvPolynomial.restrictTotalDegree S.Q ℚ d →ₗ[ℚ] (T.P → ℚ) :=
    (evalMap T T.P d).comp pull
  have hcomp : gS = rho.comp hT := by
    ext f p
    change evalAt S p.1 f.1 = evalAt T p.1 (MvPolynomial.aeval L f.1)
    exact heval p.1 p.2 f.1
  have hrange : LinearMap.range hT ≤ LinearMap.range (evalMap T T.P d) := by
    intro y hy
    obtain ⟨f, rfl⟩ := hy
    exact ⟨pull f, rfl⟩
  have hfr : Module.finrank ℚ (LinearMap.range hT) ≤
      Module.finrank ℚ (LinearMap.range (evalMap T T.P d)) :=
    Submodule.finrank_mono hrange
  have hmap : Module.finrank ℚ (LinearMap.range gS) ≤
      Module.finrank ℚ (LinearMap.range hT) := by
    rw [hcomp, LinearMap.range_comp]
    exact Submodule.finrank_map_le rho (LinearMap.range hT)
  exact hmap.trans hfr

end
end P312II
