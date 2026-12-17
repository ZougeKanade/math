module

public import P312II.RankMono

/-! Monotonicity of the evaluation-space rank in the degree bound. -/

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section
set_option linter.style.haveILetI false

lemma Hd_mono_degree (T : TableData) (I : Finset ℕ) {d D : ℕ} (hdD : d ≤ D) :
    Hd T I d ≤ Hd T I D := by
  classical
  let inc : MvPolynomial.restrictTotalDegree T.Q ℚ d →ₗ[ℚ]
      MvPolynomial.restrictTotalDegree T.Q ℚ D :=
    { toFun := fun f => ⟨f.1, by
          rw [MvPolynomial.mem_restrictTotalDegree]
          exact ((MvPolynomial.mem_restrictTotalDegree (p := f.1) (m := d)).mp f.2).trans hdD⟩
      map_add' := by intro f g; apply Subtype.ext; simp
      map_smul' := by intro a f; apply Subtype.ext; simp }
  have hcomp : evalMap T I D ∘ₗ inc = evalMap T I d := by
    ext f p
    rfl
  calc Hd T I d = Module.finrank ℚ (LinearMap.range (evalMap T I d)) := rfl
    _ = Module.finrank ℚ (LinearMap.range (evalMap T I D ∘ₗ inc)) := by rw [hcomp]
    _ ≤ Hd T I D := by
        rw [hcomp]
        apply Submodule.finrank_mono
        rintro y ⟨f, rfl⟩
        exact ⟨inc f, rfl⟩

lemma Hd_one_le (T : TableData) (I : Finset ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Hd T I 1 ≤ Hd T I d := Hd_mono_degree T I hd

end
end P312II
