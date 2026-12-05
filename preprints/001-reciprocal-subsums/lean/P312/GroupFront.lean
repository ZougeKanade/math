module

public import P312.GroupDef

/-! Charge the additive cost of the common-interval lemma once per
ratio, before passing to individual dyadic cells. -/

@[expose] public section
namespace P312.Composite
open Finset
noncomputable section

def row (n : ℕ) := Nat.log 2 n
def col (s : Multiset ℕ) (n : ℕ) := Nat.log 2 (s.count n)
def key (s : Multiset ℕ) (n : ℕ) := row n - col s n
def alpha (k : ℕ) : ℝ := 2 / 2^k
def wt (s : Multiset ℕ) (n : ℕ) : ℝ := (s.count n : ℝ) / n

private theorem dyad {m : ℕ} (hm : 0 < m) :
    2^Nat.log 2 m ≤ m ∧ m < 2*2^Nat.log 2 m := by
  exact ⟨Nat.pow_log_le_self 2 hm.ne',by
    simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) m⟩

theorem col_le {s : Multiset ℕ} {x : ℝ} (hs : Stable x s) {n} (hn : n ∈ s) :
    col s n ≤ row n := by
  have h := hs n hn
  exact Nat.log_mono_right (h.2.2.le.trans (Nat.minFac_le (by have := h.1; omega)))

theorem alpha_eq {i j : ℕ} (h : j ≤ i) : alpha (i-j) = ratio (2^i) (2^j) := by
  unfold alpha ratio
  push_cast
  rw [pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) h]
  field_simp

theorem wt_cell {s : Multiset ℕ} {x : ℝ} (hs : Stable x s) {n} (hn : n ∈ s) :
    alpha (key s n) / 4 < wt s n ∧ wt s n ≤ alpha (key s n) := by
  have hn0 : 0 < n := by have := (hs n hn).1; omega
  have hm := Multiset.count_pos.mpr hn
  let P := 2 ^ row n
  let u := 2 ^ col s n
  have hp : (0:ℝ) < P := by unfold P; positivity
  have hu : (0:ℝ) < u := by unfold u; positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have h₁ : (P:ℝ) ≤ n := by exact_mod_cast (dyad hn0).1
  have h₂ : (n:ℝ) < 2*P := by exact_mod_cast (dyad hn0).2
  have h₃ : (u:ℝ) ≤ s.count n := by exact_mod_cast (dyad hm).1
  have h₄ : (s.count n:ℝ) < 2*u := by exact_mod_cast (dyad hm).2
  unfold key
  rw [alpha_eq (col_le hs hn)]
  change 2 * (u:ℝ) / P / 4 < (s.count n:ℝ) / n ∧ (s.count n:ℝ) / n ≤ 2 * u / P
  constructor
  · field_simp
    nlinarith [mul_lt_mul_of_pos_left h₂ hu,mul_le_mul_of_nonneg_right h₃ hp.le]
  · exact div_le_div₀ (by positivity) h₄.le hp h₁

private theorem filtered (s : Multiset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    mass (s.filter p) = ∑ n ∈ s.toFinset.filter p, wt s n := by
  rw [mass_eq_count_sum]
  have e : (s.filter p).toFinset = s.toFinset.filter p := by ext; simp
  rw [e]
  exact sum_congr rfl fun n hn => by
    rw [Multiset.count_filter_of_pos (p := p) (mem_filter.mp hn).2]; rfl

def Covered (D x h : ℝ) (F : Finset ℕ) : Prop :=
  h*x ≤ 1 → ∃ a b : ℝ, b ≤ Real.exp (3*x) ∧ b-a ≤ D*Real.sqrt (x/h) ∧
    ∀ n ∈ F, Hits a b n

private theorem select_ratio {D x : ℝ} (hd : 0 < D) (hx : 1 ≤ x)
    (hi : IntervalEstimate D x) {s : Multiset ℕ} (hb : Bad x s) (hs : Stable x s)
    (k : ℕ) :
    ∃ T : Finset ℕ, T ⊆ s.toFinset.filter (fun n => key s n = k) ∧
      Covered D x (alpha k) T ∧
      (∑ n ∈ s.toFinset.filter (fun n => key s n = k), wt s n) ≤
        (D+1)*(2 + ∑ n ∈ T, wt s n) := by
  classical
  let p := fun n => key s n = k
  let t := s.filter p
  have hw (T : Finset ℕ) : 0 ≤ ∑ n ∈ T, wt s n :=
    sum_nonneg fun n _ => div_nonneg (by positivity) (by positivity)
  by_cases h : alpha k*x ≤ 1
  · have ha : 0 < alpha k := by unfold alpha; positivity
    have ha' : alpha k ≤ 1 := by nlinarith
    have ht : t ≤ s := Multiset.filter_le _ _
    obtain ⟨a,b,h₁,_,h₂,h₃,h₄⟩ := hi _ ha ha' t (hb.sub ht) (hs.sub ht) (by
      intro n hn
      obtain ⟨hm,he⟩ := Multiset.mem_filter.mp hn
      change key s n = k at he
      have hw' := wt_cell hs hm
      rw [he] at hw'
      unfold t
      rw [Multiset.count_filter_of_pos (p := p) (show p n from he)]
      exact hw')
    let q := fun n : ℕ => ∃ m : ℕ, a ≤ (m:ℝ) ∧ (m:ℝ) ≤ b ∧ n ∣ m
    let T := s.toFinset.filter (fun n => q n ∧ p n)
    have em : mass (intervalPart t a b) = ∑ n ∈ T, wt s n := by
      unfold intervalPart t
      rw [Multiset.filter_filter]
      simpa [T,q,and_comm] using filtered s (fun n => q n ∧ p n)
    refine ⟨T,fun n hn => mem_filter.mpr
      ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.2⟩,?_,?_⟩
    · have he : x ≤ 1 / alpha k := (le_div_iff₀ ha).mpr (by linarith)
      rw [max_eq_right he,← div_eq_mul_one_div] at h₃
      refine fun _ => ⟨a,b,h₂,h₃,?_⟩
      intro n hn
      obtain ⟨m,hm,hm',hdiv⟩ := (mem_filter.mp hn).2.1
      exact ⟨m,by exact_mod_cast h₁.trans hm,hm,hm',hdiv⟩
    · rw [em,show mass t = _ from filtered s p] at h₄
      change (∑ n ∈ s.toFinset.filter p, wt s n) ≤ _
      nlinarith [hw T]
  · refine ⟨_,Subset.rfl,fun h' => False.elim (h h'),?_⟩
    nlinarith [hw (s.toFinset.filter p)]

theorem select_all {D x : ℝ} (hd : 0 < D) (hx : 1 ≤ x)
    (hi : IntervalEstimate D x) {s : Multiset ℕ} (hb : Bad x s) (hs : Stable x s) :
    ∃ R : Finset ℕ, R ⊆ s.toFinset ∧
      (∀ k, Covered D x (alpha k) (R.filter fun n => key s n = k)) ∧
      mass s ≤ (D+1)*(2 * (height x : ℝ) + ∑ n ∈ R, wt s n) := by
  classical
  choose T hT hcov hmass using select_ratio hd hx hi hb hs
  let R := s.toFinset.filter (fun n => n ∈ T (key s n))
  have e (k) : R.filter (fun n => key s n = k) = T k := by
    ext n
    constructor
    · intro h
      obtain ⟨hr,hk⟩ := mem_filter.mp h
      exact hk ▸ (mem_filter.mp hr).2
    · intro h
      obtain ⟨hn,hk⟩ := mem_filter.mp (hT k h)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hn,by rwa [hk]⟩,hk⟩
  have map : Set.MapsTo (key s) s.toFinset (range (height x)) := by
    intro n hn
    obtain ⟨hn',hx',_⟩ := hs n (Multiset.mem_toFinset.mp hn)
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (below_height (by omega) hx'))
  have map' : Set.MapsTo (key s) R (range (height x)) :=
    fun n hn => map (mem_filter.mp hn).1
  refine ⟨R, filter_subset _ _, fun k => e k |>.symm ▸ hcov k, ?_⟩
  rw [mass_eq_count_sum,← sum_fiberwise_of_maps_to map,← sum_fiberwise_of_maps_to map' (wt s)]
  have h := sum_le_sum (s := range (height x)) (fun k _ => hmass k)
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_comm _ (2:ℝ)] at h
  simp only [e]
  exact h

end
end P312.Composite
