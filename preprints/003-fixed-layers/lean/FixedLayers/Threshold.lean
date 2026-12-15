module

public import FixedLayers.RealModel
public import FixedLayers.Domains

/-!
# Exact targets and the order argument

The proposition `MainResult` is the target. The final implication in this
module is conditional on the transfer theorems, named in its signature.
-/

@[expose] public section

noncomputable section
open Set
namespace FixedLayers

/-- Adjoining zero implements the empty-family convention. -/
def cutoff (P : ℝ → Prop) : ℝ := sSup (insert 0 {x | P x})

def InUnit (P : ℝ → Prop) : Prop := ∀ ⦃x⦄, P x → x ∈ Ioo (0 : ℝ) 1

def Below (P Q : ℝ → Prop) : Prop := ∀ ⦃x y : ℝ⦄, P x → 0 < y → y < x → Q y

theorem cutoff_nonneg {P : ℝ → Prop} (h : InUnit P) : 0 ≤ cutoff P := by
  apply le_csSup _ (mem_insert 0 _)
  refine ⟨1, ?_⟩
  rintro x (rfl | hx)
  · exact zero_le_one
  · exact (h hx).2.le

theorem le_cutoff {P : ℝ → Prop} (h : InUnit P) {x} (hx : P x) : x ≤ cutoff P := by
  refine le_csSup ?_ (mem_insert_of_mem _ hx)
  refine ⟨1, ?_⟩
  rintro y (rfl | hy)
  · exact zero_le_one
  · exact (h hy).2.le

theorem of_lt_cutoff {P Q : ℝ → Prop} (h : Below P Q) {y : ℝ}
    (hy : 0 < y) (hy' : y < cutoff P) : Q y := by
  obtain ⟨x, hx, hyx⟩ := exists_lt_of_lt_csSup (s := insert 0 {x | P x})
    ⟨0, mem_insert _ _⟩ hy'
  rcases hx with rfl | hx
  · exact False.elim (hy.asymm hyx)
  · exact h hx hy hyx

theorem cutoff_mono_below {P Q : ℝ → Prop} (hq : InUnit Q)
    (h : Below P Q) : cutoff P ≤ cutoff Q := by
  by_contra! hlt
  obtain ⟨y, hy, hy'⟩ := exists_between hlt
  exact hy.not_ge (le_cutoff hq (of_lt_cutoff h ((cutoff_nonneg hq).trans_lt hy) hy'))

def MainResult (K : ℕ) : Prop :=
  Below (Arithmetic K) (Continuum K) ∧
  (∀ θ, Grid K θ → Continuum K θ) ∧
  Below (Continuum K) (Grid K) ∧ Below (Continuum K) (Arithmetic K) ∧
  cutoff (Arithmetic K) = cutoff (Continuum K) ∧
  cutoff (Grid K) = cutoff (Continuum K) ∧
  (∀ θ, 0 < θ → θ < cutoff (Continuum K) →
    Arithmetic K θ ∧ Grid K θ ∧ Continuum K θ) ∧
  (∀ θ, cutoff (Continuum K) < θ → θ < 1 →
    ¬ Arithmetic K θ ∧ ¬ Grid K θ ∧ ¬ Continuum K θ)

def QuantitativeObstruction (K : ℕ) : Prop :=
  ∀ θ, cutoff (Continuum K) < θ → θ < 1 → TypicalLoss K θ

theorem continuum_below_self (K : ℕ) : Below (Continuum K) (Continuum K) := by
  rintro x y ⟨hx, η, C, hη, hC, g, hg, hb, he⟩ hy hyx
  refine ⟨⟨hy, hyx.trans hx.2⟩, η, C, hη, hC, g, hg, hb, ?_⟩
  intro r hr f hf ht
  exact he r hr f hf ⟨ht.1, fun a ha => ht.2 a (hyx.le.trans ha)⟩

/-- Separate mathematical obligations. In particular the final quantitative
claim needs an argument beyond equality of suprema. -/
theorem assemble {K : ℕ}
    (necessary : Below (Arithmetic K) (Continuum K))
    (compactness : ∀ θ, Grid K θ → Continuum K θ)
    (sampling : Below (Continuum K) (Grid K))
    (realization : Below (Continuum K) (Arithmetic K)) :
    MainResult K := by
  have ha : InUnit (Arithmetic K) := fun _ h => h.1
  have hc : InUnit (Continuum K) := fun _ h => h.1
  have hg : InUnit (Grid K) := fun _ h => h.1
  have hgc : Below (Grid K) (Continuum K) :=
    fun _ _ h => continuum_below_self K (compactness _ h)
  have ea := le_antisymm (cutoff_mono_below hc necessary) (cutoff_mono_below ha realization)
  have eg := le_antisymm (cutoff_mono_below hc hgc) (cutoff_mono_below hg sampling)
  refine ⟨necessary, compactness, sampling, realization, ea, eg, ?_, ?_⟩
  · exact fun _ hp hb => ⟨of_lt_cutoff realization hp hb, of_lt_cutoff sampling hp hb,
      of_lt_cutoff (continuum_below_self K) hp hb⟩
  · intro θ ht hu
    exact ⟨fun h => ht.not_ge ((le_cutoff ha h).trans_eq ea),
      fun h => ht.not_ge ((le_cutoff hg h).trans_eq eg),
      fun h => ht.not_ge (le_cutoff hc h)⟩

end FixedLayers
