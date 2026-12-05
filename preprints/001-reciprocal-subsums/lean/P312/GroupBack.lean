module

public import P312.GroupFront

/-! Pass the retained denominators to individual cells and sum the budget. -/

public section
namespace P312.Composite
open Finset

private theorem cell_data {x : ℝ} {s : Multiset ℕ} (hs : Stable x s)
    (hc : InBand CompositeBand x s) {i j : ℕ} {n : ℕ}
    (hn : n ∈ s) (hi : row n = i) (hj : col s n = j) :
    ((2^i:ℕ) : ℝ) < Real.exp x ∧ ((2^j:ℕ) : ℝ)^2 < 2 * ((2^i:ℕ) : ℝ) ∧
      2^i ≤ n ∧ n < 2*2^i ∧ Rough (2^j) n ∧ ¬ n.Prime ∧ 2 ≤ n := by
  subst i j
  obtain ⟨hn2,hx,hm⟩ := hs n hn
  have hn0 : 0 < n := by omega
  have np : ¬n.Prime := hc n hn
  have hp : 2^row n ≤ n := Nat.pow_log_le_self 2 hn0.ne'
  have hu : n < 2*2^row n := by
    simpa [row,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hv : 2^col s n < n.minFac :=
    (Nat.pow_log_le_self 2 (Multiset.count_pos.mpr hn).ne').trans_lt hm
  have hq := (Nat.pow_le_pow_left hv.le 2).trans (Nat.minFac_sq_le_self hn0 np)
  refine ⟨(Nat.cast_le.mpr hp).trans_lt hx,by exact_mod_cast hq.trans_lt hu,
    hp,hu,⟨hn0,?_⟩,np,hn2⟩
  intro p hpr hd
  exact hv.trans_le (Nat.minFac_le_of_dvd hpr.two_le hd)

theorem retained_bound {x D : ℝ} {s : Multiset ℕ} (hs : Stable x s)
    (hc : InBand CompositeBand x s) {cost} (hb : CellBound D x cost)
    {R : Finset ℕ} (hr : R ⊆ s.toFinset)
    (hcov : ∀ k, Covered D x (alpha k) (R.filter fun n => key s n = k)) :
    (∑ n ∈ R, wt s n) ≤ ∑ i ∈ range (height x), ∑ j ∈ range (i+1), cost i j := by
  have mem (n) (hn : n ∈ R) : n ∈ s := Multiset.mem_toFinset.mp (hr hn)
  have hm : Set.MapsTo row R (range (height x)) := by
    intro n hn
    obtain ⟨hn',hx',_⟩ := hs n (mem n hn)
    exact mem_range.mpr (below_height (by omega) hx')
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_le_sum fun i _ => ?_
  have hm' : Set.MapsTo (col s) (R.filter fun n => row n = i) (range (i+1)) := by
    intro n hn
    obtain ⟨h,e⟩ := mem_filter.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le ((col_le hs (mem n h)).trans_eq e))
  rw [← sum_fiberwise_of_maps_to hm']
  refine sum_le_sum fun j hj => ?_
  have hji := Nat.le_of_lt_succ (mem_range.mp hj)
  let F := (R.filter fun n => row n = i).filter (fun n => col s n = j)
  change (∑ n ∈ F, wt s n) ≤ cost i j
  by_cases hf : F.Nonempty
  · have facts (n) (hn : n ∈ F) : n ∈ R ∧ row n = i ∧ col s n = j := by
      obtain ⟨h,hj'⟩ := mem_filter.mp hn
      exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,hj'⟩
    have data (n) (hn : n ∈ F) := cell_data hs hc (mem n (facts n hn).1)
      (facts n hn).2.1 (facts n hn).2.2
    have hk (n) (hn : n ∈ F) : key s n = i-j := by
      rw [key,(facts n hn).2.1,(facts n hn).2.2]
    obtain ⟨n,hn⟩ := hf
    have hg : Group D x (2^i) (2^j) F := by
      refine ⟨by positivity,by positivity,(data n hn).1,(data n hn).2.1,
        fun m h => (data m h).2.2,?_⟩
      have hv := hcov (i-j)
      rw [alpha_eq hji] at hv
      intro h
      obtain ⟨a,b,h₁,h₂,h₃⟩ := hv h
      exact ⟨a,b,h₁,h₂,fun m hm => h₃ m (mem_filter.mpr ⟨(facts m hm).1,hk m hm⟩)⟩
    apply le_trans _ ((hb i j hji).2 F hg)
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun m hm => ?_
    simpa only [hk m hm,alpha_eq hji] using (wt_cell hs (mem m (facts m hm).1)).2
  · rw [not_nonempty_iff_eq_empty.mp hf,sum_empty]
    exact (hb i j hji).1

theorem composite_of_budget (hi : CommonInterval) (h : Budget) :
    Estimate id CompositeBand := by
  obtain ⟨D,hd,X,hI⟩ := hi
  obtain ⟨C,Z,hc,hB⟩ := h D hd
  have hl := log2pos
  refine ⟨(D+1)*(2*(1 / Real.log 2 + 1) + C), by positivity, max 1 (max X Z), ?_⟩
  intro x hx s hb hs hn
  obtain ⟨h₁,h₂,h₃⟩ := (show 1 ≤ x ∧ X ≤ x ∧ Z ≤ x by simpa only [max_le_iff] using hx)
  obtain ⟨cost,hcell,hsum⟩ := hB x h₃
  obtain ⟨R,hr,hcov,hm⟩ := select_all hd h₁ (hI x h₂) hb hs
  have ht := (retained_bound hs hn hcell hr hcov).trans hsum
  rw [id_eq,mul_assoc,add_mul _ C,mul_assoc 2]
  exact hm.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (height_le h₁) (by norm_num)) ht) (by positivity))

end P312.Composite
