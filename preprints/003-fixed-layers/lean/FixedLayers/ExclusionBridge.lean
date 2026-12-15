module

public import FixedLayers.Exclusion
public import FixedLayers.RealModel
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import FixedLayers.Domains
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

/-!
# From actual interval rows to marked logarithmic boxes

Every nonzero perturbation is supported on a bounded number of factors.
The only row used is the ordinary progression modulo one. The loss for a
test with r ordered marks is at most K^r, independently of the box and
of the number of small-prime subsets.
-/

open Finset
open scoped Classical


namespace FixedLayers.Exclusion

variable {N K D Q r : ℕ} {w : ℕ → ℝ} {C R : ℝ}

def changeAt (w : ℕ → ℝ) (p : ℕ) : ℝ := if p.Prime then w p - 1 else 0

theorem active_card_le (hw : Admissible K N C w) {p : ℕ} (hp : p < N)
    (hn : changeAt w p ≠ 0) : (N-p).primeFactors.card ≤ K := by
  by_cases hprime : p.Prime
  · apply (distinct_le_total _).trans
    rw [ArithmeticFunction.cardFactors_apply]
    by_contra! h
    have he := (hw p hp hprime).2.2.2 h
    simp [changeAt, hprime, he] at hn
  · simp [changeAt, hprime] at hn

/-- Intersecting an order interval, open or closed, with a finite range
always gives a closed integer interval on that range. -/
theorem closed_on_range (N : ℕ) (s : Set ℕ) (hs : s.OrdConnected) :
    ∃ l u : ℕ, ∀ p < N, p ∈ s ↔ l ≤ p ∧ p ≤ u := by
  let t := (range N).filter fun p => p ∈ s
  by_cases h : t.Nonempty
  · have hl := (mem_filter.mp (min'_mem t h)).2
    have hu := (mem_filter.mp (max'_mem t h)).2
    refine ⟨t.min' h, t.max' h, fun p hp => ⟨fun hps => ?_, fun hpu => hs.out hl hu hpu⟩⟩
    have ht : p ∈ t := mem_filter.mpr ⟨mem_range.mpr hp, hps⟩
    exact ⟨min'_le _ _ ht, le_max' _ _ ht⟩
  · refine ⟨1, 0, fun p hp => ⟨fun hps => ?_, fun hbad => by omega⟩⟩
    exact (h ⟨p, mem_filter.mpr ⟨mem_range.mpr hp, hps⟩⟩).elim

private theorem ordinary_eq_row (N d : ℕ) (w : ℕ → ℝ) (s : Set ℕ) (hs : s.OrdConnected) :
    ∃ l u : ℕ, (∑ p ∈ range N, if d ∣ N-p ∧ p ∈ s then changeAt w p else 0) =
      row N d l u 1 0 w := by
  obtain ⟨l, u, h⟩ := closed_on_range N s hs
  refine ⟨l, u, sum_congr rfl fun p hp => ?_⟩
  rw [h p (mem_range.mp hp)]
  by_cases hp' : p.Prime
  · by_cases hd : d ∣ N-p <;> simp [changeAt, hp', hd, Nat.mod_one]
  · simp [changeAt, hp']

variable {small : ℕ → ℕ → Prop} {tag : ℕ → (Fin r → ℕ) → Prop}

private theorem regroup (hw : Admissible K N C w)
    (hlarge : ∀ m ≤ N, ∀ a ∈ marks m.primeFactors r, tag m a → ∀ i, ¬small m (a i))
    (hbound : ∀ m ≤ N, m.primeFactors.card ≤ K →
      ∀ a ∈ marks m.primeFactors r, tag m a → ∀ t ⊆ smallSet m (small m), modulus a t ≤ D) :
    (∑ p ∈ range N, changeAt w p * roughTagged (N-p) (small (N-p)) (tag (N-p))) =
      ∑ d ∈ moduli K D, ∑ a ∈ marks d.primeFactors r,
        (-1 : ℝ) ^ (rest d a).card *
          ∑ p ∈ range N, if d ∣ N-p ∧ keeps d a (small (N-p)) (tag (N-p))
            then changeAt w p else 0 := by
  calc
    _ = ∑ p ∈ range N, ∑ d ∈ moduli K D, ∑ a ∈ marks d.primeFactors r,
          (-1 : ℝ) ^ (rest d a).card *
            (if d ∣ N-p ∧ keeps d a (small (N-p)) (tag (N-p))
             then changeAt w p else 0) := by
      refine sum_congr rfl fun p hp => ?_
      by_cases hf : changeAt w p = 0
      · simp [hf]
      have hlt := mem_range.mp hp
      have hc := active_card_le hw hlt hf
      have hle : N-p ≤ N := Nat.sub_le _ _
      have hm : N-p ≠ 0 := by omega
      rw [roughTagged_eq_sum hm hc (hlarge _ hle) (hbound _ hle hc), mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split <;> simp [mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_comm]
      simp only [mul_sum]

/-- Abstract interval-test version. The bound and interval hypotheses
are discharged below for the actual logarithmic boxes. -/
theorem abs_sum_roughTagged_le (hw : Admissible K N C w)
    (hQ : 1 ≤ Q) (hr : RowsAt N D Q w R)
    (hlarge : ∀ m ≤ N, ∀ a ∈ marks m.primeFactors r, tag m a → ∀ i, ¬small m (a i))
    (hbound : ∀ m ≤ N, m.primeFactors.card ≤ K →
      ∀ a ∈ marks m.primeFactors r, tag m a → ∀ t ⊆ smallSet m (small m), modulus a t ≤ D)
    (hseg : ∀ d ∈ moduli K D, ∀ a ∈ marks d.primeFactors r,
      Set.OrdConnected {p : ℕ | keeps d a (small (N-p)) (tag (N-p))}) :
    |∑ p ∈ range N, changeAt w p * roughTagged (N-p) (small (N-p)) (tag (N-p))| ≤
      (K : ℝ)^r * R := by
  obtain ⟨e, he, hsum⟩ := hr
  rw [regroup hw hlarge hbound]
  calc
    _ ≤ ∑ d ∈ moduli K D, (K : ℝ)^r * e d := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hmem, hc, _⟩ := mem_filter.mp hd
      obtain ⟨he0, he'⟩ := he d hmem
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _a ∈ marks d.primeFactors r, e d := by
          refine sum_le_sum fun a ha => ?_
          simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          obtain ⟨l, u, h⟩ := ordinary_eq_row N d w _ (hseg d hd a ha)
          simp only [Set.mem_ofPred_eq] at h
          rw [h]
          exact he' l u 1 0 le_rfl hQ (by decide)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ he0
          have h := (card_marks_le d.primeFactors r).trans (Nat.pow_le_pow_left hc r)
          exact_mod_cast h
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun d hd _ => (he d hd).1)).trans hsum

/-- Prime-factor logarithmic coordinate normalized at the actual complement. -/
def coord (m q : ℕ) : ℝ := Real.log q / Real.log m

def tiny (η : ℝ) (m q : ℕ) : Prop := coord m q < η

/-- An arbitrary product of intervals, intersected with the visible region.
The complementary interval I can be open or closed. -/
def box (I : Set ℕ) (W : Fin r → Set ℝ) (η β : ℝ) (m : ℕ) (a : Fin r → ℕ) : Prop :=
  1 < m ∧ m ∈ I ∧
  (∀ i, η ≤ coord m (a i) ∧ coord m (a i) ∈ W i) ∧
  (∑ i, coord m (a i)) < β

theorem coord_antitone {m n q : ℕ} (hm : 1 < m) (hmn : m ≤ n) (hq : 1 ≤ q) :
    coord n q ≤ coord m q := by
  have hmr : 1 < (m : ℝ) := by exact_mod_cast hm
  unfold coord
  exact div_le_div_of_nonneg_left
    (Real.log_nonneg (by exact_mod_cast hq))
    (Real.log_pos hmr)
    (Real.log_le_log (by linarith) (by exact_mod_cast hmn))

theorem keeps_box_interval {I : Set ℕ} {W : Fin r → Set ℝ}
    (hI : I.OrdConnected) (hW : ∀ i, (W i).OrdConnected)
    (N d : ℕ) {a : Fin r → ℕ} (ha : a ∈ marks d.primeFactors r) (η β : ℝ) :
    Set.OrdConnected {p : ℕ | keeps d a (tiny η (N-p)) (box I W η β (N-p))} := by
  constructor
  intro p hp t ht v hv
  obtain ⟨⟨_, hpI, hpW, _⟩, _⟩ := hp
  obtain ⟨⟨ht1, htI, htW, hts⟩, htr⟩ := ht
  obtain ⟨hpv, hvt⟩ := hv
  have htv : N-t ≤ N-v := by omega
  have hvp : N-v ≤ N-p := by omega
  have hv1 : 1 < N-v := ht1.trans_le htv
  have hi : ∀ i, 1 ≤ a i :=
    fun i => Nat.pos_of_mem_primeFactors ((mem_marks.mp ha).1 i)
  refine ⟨⟨hv1, hI.out htI hpI ⟨htv, hvp⟩, ?_, ?_⟩, ?_⟩
  · intro i
    have hl := coord_antitone hv1 hvp (hi i)
    have hu := coord_antitone ht1 htv (hi i)
    exact ⟨(hpW i).1.trans hl, (hW i).out (hpW i).2 (htW i).2 ⟨hl, hu⟩⟩
  · exact (sum_le_sum fun i _ => coord_antitone ht1 htv (hi i)).trans_lt hts
  · intro q hq
    have hq' := Nat.pos_of_mem_primeFactors (mem_sdiff.mp hq).1
    exact (coord_antitone ht1 htv hq').trans_lt (htr q hq)

/-- Logarithmic size of a marked modulus. Each additional small prime
costs at most eta and the number of such primes is bounded by K. -/
theorem modulus_le_level {m : ℕ} {I : Set ℕ} {W : Fin r → Set ℝ}
    {η β θ : ℝ} (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hgap : β + K * η ≤ θ)
    (hmN : m ≤ N) (hc : m.primeFactors.card ≤ K)
    {a : Fin r → ℕ} (ha : a ∈ marks m.primeFactors r) (hb : box I W η β m a)
    {t : Finset ℕ} (ht : t ⊆ smallSet m (tiny η m)) :
    modulus a t ≤ level N θ := by
  obtain ⟨hm, _, hW, hsum⟩ := hb
  have hmr : 1 < (m : ℝ) := by exact_mod_cast hm
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hNr : 0 < (N : ℝ) := by linarith
  have ht' : t ⊆ m.primeFactors := ht.trans (filter_subset _ _)
  have hdis : Disjoint (picked a) t := by
    rw [Finset.disjoint_left]
    intro q hq hqt
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    exact (not_lt.mpr (hW i).1) (mem_filter.mp (ht hqt)).2
  have hsub : picked a ∪ t ⊆ m.primeFactors := union_subset (picked_subset ha) ht'
  have hd : 0 < modulus a t := prod_pos fun _ h => Nat.pos_of_mem_primeFactors (hsub h)
  have hd' : 0 < (modulus a t : ℝ) := by exact_mod_cast hd
  have htail : ∑ q ∈ t, coord m q ≤ K * η := by
    calc
      _ ≤ ∑ _q ∈ t, η := sum_le_sum fun q hq =>
        (show coord m q < η from (mem_filter.mp (ht hq)).2).le
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hη
        exact_mod_cast (card_le_card ht').trans hc
  have hlog : Real.log (modulus a t) / Real.log m ≤ θ := by
    have hne : ∀ q ∈ picked a ∪ t, (q : ℝ) ≠ 0 := by
      intro q hq
      exact_mod_cast (Nat.pos_of_mem_primeFactors (hsub hq)).ne'
    rw [modulus, Nat.cast_prod, Real.log_prod hne, sum_div, sum_union hdis,
      picked, sum_image (mem_marks.mp ha).2.injOn]
    exact (add_le_add hsum.le htail).trans hgap
  apply Nat.le_floor
  apply (Real.log_le_log_iff hd' (Real.rpow_pos_of_pos hNr θ)).mp
  rw [Real.log_rpow hNr]
  exact ((div_le_iff₀ (Real.log_pos hmr)).mp hlog).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hmN') hθ)

/-- Total contribution of the selected ordered marks after the rough cutoff.
This definition uses the real source primes and the actual complementary integer. -/
def boxSum (N : ℕ) (w : ℕ → ℝ) (I : Set ℕ) (W : Fin r → Set ℝ) (η β : ℝ) : ℝ :=
  ∑ p ∈ range N, changeAt w p *
    roughTagged (N-p) (tiny η (N-p)) (box I W η β (N-p))

/-- Uniform bound for every product of order intervals, also for zero marks.
No squarefreeness of the complement is assumed. -/
theorem abs_boxSum_le {I : Set ℕ} {W : Fin r → Set ℝ}
    {η β θ : ℝ} (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hgap : β + K * η ≤ θ)
    (hw : Admissible K N C w) (hQ : 1 ≤ Q) (hr : RowsAt N (level N θ) Q w R)
    (hI : I.OrdConnected) (hW : ∀ i, (W i).OrdConnected) :
    |boxSum N w I W η β| ≤ (K : ℝ)^r * R := by
  apply abs_sum_roughTagged_le hw hQ hr
  · exact fun _ _ _ _ hb i => not_lt.mpr (hb.2.2.1 i).1
  · exact fun _ hm hc _ ha hb _ ht => modulus_le_level hη hθ hgap hm hc ha hb ht
  · exact fun d _ _ ha => keeps_box_interval hI hW N d ha η β

end FixedLayers.Exclusion

/-!
# Removing repeated factors after small-prime inclusion-exclusion

The loss is explicit and uniform over all interval boxes, including the
empty mark. We use no distribution hypothesis for integers divisible
by squares.
-/

open Finset
open scoped Classical
namespace FixedLayers.Exclusion

variable {N K Q r B : ℕ} {C R η β θ : ℝ} {w : ℕ → ℝ}
  {I : Set ℕ} {W : Fin r → Set ℝ}

/-- All source indices with a square divisor above the threshold, without
any primality condition. The reflected integer ranges from one to N. -/
def squareExceptions (N B : ℕ) : Finset ℕ :=
  (Ioc B N).biUnion fun q => (range N).filter fun p => q^2 ∣ N-p

private theorem card_reflected_multiples (N d : ℕ) :
    ((range N).filter fun p => d ∣ N-p).card ≤ N / d := by
  rw [← Nat.card_multiples']
  apply card_le_card_of_injOn (fun p => N-p)
  · intro p hp
    obtain ⟨h, hd⟩ := mem_filter.mp hp
    have := mem_range.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (show N-p < N.succ by omega),
      (show N-p ≠ 0 by omega), hd⟩
  · intro p hp t ht he
    have hp' := mem_range.mp (mem_filter.mp hp).1
    have ht' := mem_range.mp (mem_filter.mp ht).1
    change N-p = N-t at he
    omega

theorem card_squareExceptions_le (N : ℕ) (hB : 0 < B) :
    ((squareExceptions N B).card : ℝ) ≤ N / (B : ℝ) := by
  have hsum : (∑ q ∈ Ioc B N, ((q : ℝ)^2)⁻¹) ≤ (B : ℝ)⁻¹ := by
    by_cases h : B ≤ N
    · exact (sum_Ioc_inv_sq_le_sub hB.ne' h).trans (sub_le_self _ (by positivity))
    · rw [Ioc_eq_empty_of_le (le_of_not_ge h), sum_empty]
      positivity
  have hc : (squareExceptions N B).card ≤ ∑ q ∈ Ioc B N, N / q^2 :=
    card_biUnion_le.trans (sum_le_sum fun q _ => card_reflected_multiples N (q^2))
  calc
    _ ≤ ((∑ q ∈ Ioc B N, N / q^2 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ q ∈ Ioc B N, (N : ℝ) * ((q : ℝ)^2)⁻¹ := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun q _ => ?_
      rw [← div_eq_mul_inv]
      apply (Nat.cast_div_le (α := ℝ) (m := N) (n := q^2)).trans_eq
      congr 1
      norm_cast
    _ ≤ _ := by
      rw [← mul_sum, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- At a genuinely rough complement the order of the operations matters.
First use the empty small-factor set, then charge nonsquarefree terms here. -/
theorem mem_squareExceptions_of_rough {p : ℕ} (hp : p < N) (hm : 1 < N-p)
    (hsize : (B : ℝ) < ((N-p : ℕ) : ℝ)^η)
    (hrough : smallSet (N-p) (tiny η (N-p)) = ∅)
    (hsq : ¬Squarefree (N-p)) :
    p ∈ squareExceptions N B := by
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  simp only [not_forall, not_not] at hsq
  obtain ⟨q, hq, hd⟩ := hsq
  have hmem : q ∈ (N-p).primeFactors :=
    hq.mem_primeFactors ((dvd_mul_right q q).trans hd) (by omega)
  have hcoord : η ≤ coord (N-p) q := by
    by_contra! h
    have hs : q ∈ smallSet (N-p) (tiny η (N-p)) := mem_filter.mpr ⟨hmem, h⟩
    simp [hrough] at hs
  have hmr : 1 < ((N-p : ℕ) : ℝ) := by exact_mod_cast hm
  have hpos : 0 < ((N-p : ℕ) : ℝ) := by linarith
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hle : ((N-p : ℕ) : ℝ)^η ≤ q := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hpos η) hqp).mp
    rw [Real.log_rpow hpos]
    exact (le_div_iff₀ (Real.log_pos hmr)).mp hcoord
  have hBq : B < q := by exact_mod_cast hsize.trans_le hle
  exact mem_biUnion.mpr ⟨q, mem_Ioc.mpr ⟨hBq, (Nat.le_of_mem_primeFactors hmem).trans
    (Nat.sub_le _ _)⟩, mem_filter.mpr ⟨mem_range.mpr hp, by simpa [sq] using hd⟩⟩

private theorem roughTagged_abs_le {m : ℕ} (hc : m.primeFactors.card ≤ K)
    (small : ℕ → Prop) (tag : (Fin r → ℕ) → Prop) :
    |roughTagged m small tag| ≤ (K : ℝ)^r := by
  unfold roughTagged
  split
  · rw [abs_of_nonneg (by positivity)]
    have h := (card_filter_le (marks m.primeFactors r) tag).trans
      ((card_marks_le m.primeFactors r).trans (Nat.pow_le_pow_left hc r))
    exact_mod_cast h
  · rw [abs_zero]
    positivity

theorem nonzero_roughTagged {m : ℕ}
    (h : roughTagged m (tiny η m) (box I W η β m) ≠ 0) :
    1 < m ∧ m ∈ I ∧ smallSet m (tiny η m) = ∅ := by
  unfold roughTagged at h
  split at h
  next hs =>
    have hn : ((marks m.primeFactors r).filter (box I W η β m)).Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro hz
      simp [hz] at h
    obtain ⟨a, ha⟩ := hn
    have hb := (mem_filter.mp ha).2
    exact ⟨hb.1, hb.2.1, hs⟩
  next => exact (h rfl).elim

/-- The squarefree part of the marked empirical total. -/
def squarefreeBoxSum (N : ℕ) (w : ℕ → ℝ) (I : Set ℕ)
    (W : Fin r → Set ℝ) (η β : ℝ) : ℝ :=
  ∑ p ∈ range N, if Squarefree (N-p) then changeAt w p *
    roughTagged (N-p) (tiny η (N-p)) (box I W η β (N-p)) else 0

theorem squarefreeBoxSum_sub_le (hC : 0 ≤ C) (hw : Admissible K N C w)
    (hB : 0 < B) (hsize : ∀ m ∈ I, 1 < m → (B : ℝ) < (m : ℝ)^η) :
    |squarefreeBoxSum N w I W η β - boxSum N w I W η β| ≤
      ((N : ℝ) / B) * ((C+1) * (K : ℝ)^r) := by
  let A := (C+1) * (K : ℝ)^r
  have hA : 0 ≤ A := by unfold A; positivity
  have hsub : squareExceptions N B ⊆ range N := by
    intro p hp
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp h).1
  rw [squarefreeBoxSum, boxSum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ range N, if p ∈ squareExceptions N B then A else 0 := by
      refine sum_le_sum fun p hp => ?_
      have hnn : 0 ≤ if p ∈ squareExceptions N B then A else 0 := by split <;> simp [hA]
      have hp' := mem_range.mp hp
      by_cases hs : Squarefree (N-p)
      · simpa only [ite_eq_left hs, sub_self, abs_zero] using hnn
      rw [ite_eq_right hs, zero_sub, abs_neg, abs_mul]
      by_cases hf : changeAt w p = 0
      · simpa only [hf, abs_zero, zero_mul] using hnn
      by_cases ht : roughTagged (N-p) (tiny η (N-p)) (box I W η β (N-p)) = 0
      · simpa only [ht, abs_zero, mul_zero] using hnn
      obtain ⟨hm, hI, he⟩ := nonzero_roughTagged ht
      rw [ite_eq_left (mem_squareExceptions_of_rough hp' hm (hsize _ hI hm) he hs)]
      have hd : |changeAt w p| ≤ C+1 := by
        by_cases hpr : p.Prime
        · obtain ⟨hlo, hhi, _⟩ := hw p hp' hpr
          rw [changeAt, ite_eq_left hpr, abs_le]
          constructor <;> linarith
        · simp [changeAt, hpr] at hf
      exact mul_le_mul hd (roughTagged_abs_le (active_card_le hw hp' hf) _ _)
        (abs_nonneg _) (by linarith)
    _ ≤ _ := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub,
        sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_squareExceptions_le N hB) hA

/-- Explicit simultaneous row and square-tail bound, valid for every
admissible weight at each individual target. -/
theorem abs_squarefreeBoxSum_le
    (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hgap : β + K * η ≤ θ)
    (hC : 0 ≤ C) (hw : Admissible K N C w)
    (hQ : 1 ≤ Q) (hr : RowsAt N (level N θ) Q w R)
    (hI : I.OrdConnected) (hW : ∀ i, (W i).OrdConnected)
    (hB : 0 < B) (hsize : ∀ m ∈ I, 1 < m → (B : ℝ) < (m : ℝ)^η) :
    |squarefreeBoxSum N w I W η β| ≤
      (K : ℝ)^r * R + ((N : ℝ) / B) * ((C+1) * (K : ℝ)^r) := by
  have h := squarefreeBoxSum_sub_le (W := W) (β := β) hC hw hB hsize
  have he := abs_boxSum_le hη hθ hgap hw hQ hr hI hW
  have ht := abs_sub_le (squarefreeBoxSum N w I W η β) (boxSum N w I W η β) 0
  simp only [sub_zero] at ht
  rw [add_comm] at ht
  exact ht.trans (add_le_add he h)

end FixedLayers.Exclusion

/-!
# Ordered logarithmic coordinates and the arithmetic projection

The identity is independent of the ordering of the prime factors.
One can therefore average over all orderings before taking a limit.
-/

open Finset
open scoped Classical

namespace FixedLayers.Exclusion

variable {m j r K N Q B : ℕ} {η β θ C R : ℝ} {w : ℕ → ℝ}
  {I : Set ℕ} {W : Fin r → Set ℝ}

/-- A choice of ordering is an equivalence from the subtype of distinct
prime factors to the index set. -/
def orderedCoord (m : ℕ) (e : ↥m.primeFactors ≃ Fin j) : Vec j :=
  fun i => coord m (e.symm i).val

private theorem sum_coords (m : ℕ) (e : ↥m.primeFactors ≃ Fin j) :
    ∑ i, orderedCoord m e i = ∑ q ∈ m.primeFactors, coord m q := by
  refine sum_bij (fun i _ => (e.symm i).val) (fun i _ => (e.symm i).property)
    (fun _ _ _ _ h => e.symm.injective (Subtype.ext h)) ?_ (fun _ _ => rfl)
  intro q hq
  refine ⟨e ⟨q,hq⟩, mem_univ _, ?_⟩
  simp

theorem orderedCoord_mem_simplex (hm : 1 < m) (hsq : Squarefree m)
    (e : ↥m.primeFactors ≃ Fin j) : orderedCoord m e ∈ simplex j := by
  have hl : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  refine ⟨?_, ?_⟩
  · intro i
    have hq := (Nat.prime_of_mem_primeFactors (e.symm i).property).one_lt
    change 0 < Real.log (e.symm i).val / Real.log m
    exact div_pos (Real.log_pos (by exact_mod_cast hq)) hl
  · rw [sum_coords]
    simp only [coord, ← sum_div]
    have hn : ∀ q ∈ m.primeFactors, (q : ℝ) ≠ 0 :=
      fun q hq => by exact_mod_cast (Nat.pos_of_mem_primeFactors hq).ne'
    rw [← Real.log_prod hn, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq,
      div_self hl.ne']

theorem rough_iff_min_coord (m : ℕ) (e : ↥m.primeFactors ≃ Fin j) (η : ℝ) :
    smallSet m (tiny η m) = ∅ ↔ ∀ i, η ≤ orderedCoord m e i := by
  constructor
  · intro hs i
    apply le_of_not_gt
    intro h
    have hmem : (e.symm i).val ∈ smallSet m (tiny η m) :=
      mem_filter.mpr ⟨(e.symm i).property, h⟩
    simp [hs] at hmem
  · intro h
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨hmem, ht⟩ := mem_filter.mp hq
    have he := h (e ⟨q,hmem⟩)
    simp only [orderedCoord, Equiv.symm_apply_apply] at he
    exact not_lt.mpr he ht

theorem enum_marks (s : Finset ℕ) (e : ↥s ≃ Fin j) (f : (Fin r → ℕ) → ℝ) :
    (∑ a ∈ marks s r, f a) =
      ∑ u : Fin r ↪ Fin j, f (fun i => (e.symm (u i)).val) := by
  symm
  refine sum_bij (fun u _ i => (e.symm (u i)).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact mem_marks.mpr ⟨fun i => (e.symm (u i)).property,
      fun _ _ h => u.injective (e.symm.injective (Subtype.ext h))⟩
  · intro u _ v _ h
    exact Function.Embedding.ext fun i => e.symm.injective (Subtype.ext (congrFun h i))
  · intro a ha
    obtain ⟨hmem, hinj⟩ := mem_marks.mp ha
    let u : Fin r ↪ Fin j := ⟨fun i => e ⟨a i,hmem i⟩, fun _ _ h =>
      hinj (congrArg Subtype.val (e.injective h))⟩
    refine ⟨u, mem_univ _, ?_⟩
    funext i
    change (e.symm (e ⟨a i,hmem i⟩)).val = a i
    rw [Equiv.symm_apply_apply]

def boxIndicator (W : Fin r → Set ℝ) (β : ℝ) (x : Vec r) : ℝ :=
  if (∀ i, x i ∈ W i) ∧ (∑ i, x i) < β then 1 else 0

theorem boxIndicator_test (W : Fin r → Set ℝ) (β : ℝ) : TestAt β (boxIndicator W β) := by
  constructor
  · intro x
    unfold boxIndicator
    split <;> norm_num
  · intro x h
    simp [boxIndicator, not_lt.mpr h]

theorem roughTagged_eq_projects (hm : 1 < m) (hI : m ∈ I)
    (hrough : smallSet m (tiny η m) = ∅) (e : ↥m.primeFactors ≃ Fin j)
    (W : Fin r → Set ℝ) (β : ℝ) :
    roughTagged m (tiny η m) (box I W η β m) =
      projects (boxIndicator W β) (orderedCoord m e) := by
  rw [roughTagged, ite_eq_left hrough]
  have hl := (rough_iff_min_coord m e η).mp hrough
  calc
    _ = ∑ a ∈ marks m.primeFactors r, if box I W η β m a then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [enum_marks _ e]
      refine sum_congr rfl fun u _ => ?_
      have hu : ∀ i, η ≤ coord m (e.symm (u i)).val := fun i => hl (u i)
      simp only [box, hm, hI, hu, true_and, boxIndicator, Function.comp_apply,
        orderedCoord]
      apply ite_congr <;> intros <;> rfl

/-- All source indices retained in the squarefree empirical measure.
The zero mark corresponds to its total mass. -/
def retained (K m : ℕ) (I : Set ℕ) (η : ℝ) : Prop :=
  1 < m ∧ m ∈ I ∧ Squarefree m ∧ m.primeFactors.card ≤ K ∧
    smallSet m (tiny η m) = ∅

/-- One may choose a different ordering for every complement. -/
abbrev Ordering := (m : ℕ) → ↥m.primeFactors ≃ Fin m.primeFactors.card

def defaultOrdering : Ordering := fun m => m.primeFactors.equivFin

def empirical (order : Ordering) (K N : ℕ) (w : ℕ → ℝ)
    (I : Set ℕ) (η : ℝ) (f : Vec r → ℝ) : ℝ :=
  ∑ p ∈ range N, if retained K (N-p) I η then
    changeAt w p * projects f (orderedCoord (N-p) (order (N-p))) else 0

theorem empirical_box_eq (hw : Admissible K N C w) (order : Ordering) :
    empirical order K N w I η (boxIndicator W β) = squarefreeBoxSum N w I W η β := by
  refine sum_congr rfl fun p hp => ?_
  by_cases hf : changeAt w p = 0
  · simp [hf]
  have hc := active_card_le hw (mem_range.mp hp) hf
  by_cases h : retained K (N-p) I η
  · obtain ⟨hm, hI, hs, _, he⟩ := h
    rw [ite_eq_left (show retained K (N-p) I η from ⟨hm, hI, hs, hc, he⟩), ite_eq_left hs,
      roughTagged_eq_projects hm hI he (order (N-p))]
  · rw [ite_eq_right h]
    split
    next hs =>
      have hz : roughTagged (N-p) (tiny η (N-p)) (box I W η β (N-p)) = 0 := by
        by_contra hn
        obtain ⟨hm, hI, he⟩ := nonzero_roughTagged hn
        exact h ⟨hm, hI, hs, hc, he⟩
      rw [hz, mul_zero]
    next => rfl

theorem abs_empirical_box_le (order : Ordering)
    (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hgap : β + K * η ≤ θ)
    (hC : 0 ≤ C) (hw : Admissible K N C w)
    (hQ : 1 ≤ Q) (hr : RowsAt N (level N θ) Q w R)
    (hI : I.OrdConnected) (hW : ∀ i, (W i).OrdConnected)
    (hB : 0 < B) (hsize : ∀ m ∈ I, 1 < m → (B : ℝ) < (m : ℝ)^η) :
    |empirical order K N w I η (boxIndicator W β)| ≤
      (K : ℝ)^r * R + ((N : ℝ) / B) * ((C+1) * (K : ℝ)^r) := by
  rw [empirical_box_eq hw]
  exact abs_squarefreeBoxSum_le hη hθ hgap hC hw hQ hr hI hW hB hsize

end FixedLayers.Exclusion

/-!
# Averaging the necessary inequalities on two fixed windows

For each scale we choose one family of admissible weights. The choices are
independent of the number of marks and of the tested intervals. All estimates
in this module use only interval rows, once the family has been selected.
-/

open Finset Filter
open scoped Classical Topology

namespace FixedLayers.Exclusion

variable {K r : ℕ} {η β θ C c b : ℝ}

/-- The window on both integers, pulled back to the complement m. -/
def doubleWindow (Y : ℝ) (N : ℕ) : Set ℕ :=
  {m | 11*Y/20 < (m : ℝ) ∧ (m : ℝ) ≤ 13*Y/20 ∧
       11*Y/20 < ((N-m : ℕ) : ℝ) ∧ ((N-m : ℕ) : ℝ) ≤ 13*Y/20}

theorem doubleWindow_interval (Y : ℝ) (N : ℕ) : (doubleWindow Y N).OrdConnected := by
  constructor
  intro x hx y hy z hz
  have hxz : (x : ℝ) ≤ z := by exact_mod_cast hz.1
  have hzy : (z : ℝ) ≤ y := by exact_mod_cast hz.2
  have hny : ((N-y : ℕ) : ℝ) ≤ ((N-z : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left hz.2 N
  have hnx : ((N-z : ℕ) : ℝ) ≤ ((N-x : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left hz.1 N
  exact ⟨hx.1.trans_le hxz, hzy.trans hy.2.1, hy.2.2.1.trans_le hny, hnx.trans hx.2.2.2⟩

/-- At large scales the log-four cutoff lies below every rough prime
in the two windows. -/
theorem eventually_cutoff (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop, ∀ N m : ℕ, m ∈ doubleWindow Y N →
      (⌈Real.log Y ^ 4⌉₊ : ℝ) < (m : ℝ)^η := by
  have hc : 0 < (1/2 : ℝ)^η / 2 := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop (4 : ℕ) hη).bound hc
  filter_upwards [ho, eventually_ge_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with Y h hY hlog
  intro N m hm
  change ‖Real.log Y ^ ((4 : ℕ) : ℝ)‖ ≤ (1/2 : ℝ)^η / 2 * ‖Y^η‖ at h
  rw [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
  have hpow : 1 ≤ Real.log Y ^ 4 := one_le_pow₀ hlog
  have hm' : (1/2 : ℝ)*Y ≤ m := by linarith [hm.1]
  calc
    _ < Real.log Y ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    _ ≤ ((1/2 : ℝ)*Y)^η := by rw [Real.mul_rpow (by norm_num) hY]; linarith
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hm' hη.le

/-- Parameters A=J=4 and progression exponent one. The chosen weight is
used only on the good set. -/
def FamilyAt (K : ℕ) (θ C c b Y : ℝ) (E : Finset ℕ) (w : ℕ → ℕ → ℝ) : Prop :=
  (E.card : ℝ) ≤ b * Y / Real.log Y ^ 4 ∧
  ∀ N ∈ targets Y, N ∉ E → Admissible K N C (w N) ∧
    RowsAt N (level N θ) (period N 1) (w N) (c * Y / Real.log Y ^ 4)

private theorem choose_or_default {α γ : Type*} [Nonempty γ] (P : α → γ → Prop) :
    ∃ g : α → γ, ∀ a, (∃ z, P a z) → P a (g a) := by
  refine ⟨fun a => if h : ∃ z, P a z then Classical.choose h else Classical.arbitrary _, ?_⟩
  intro a h
  dsimp only
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem arithmetic_family (h : Arithmetic K θ) :
    ∃ C c b : ℝ, 0 < C ∧ 0 < c ∧ 0 < b ∧
      ∃ (E : ℝ → Finset ℕ) (w : ℝ → ℕ → ℕ → ℝ),
        ∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (w Y) := by
  obtain ⟨_, C, hC, ha⟩ := h
  obtain ⟨c, hc, b, hb, he⟩ := ha 4 1 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨g, hg⟩ := choose_or_default
    (fun Y (z : Finset ℕ × (ℕ → ℕ → ℝ)) => FamilyAt K θ C c b Y z.1 z.2)
  refine ⟨C, c, b, hC, hc, hb, fun Y => (g Y).1, fun Y => (g Y).2, ?_⟩
  filter_upwards [he] with Y hY
  obtain ⟨E, hE, hgood⟩ := hY
  obtain ⟨w, hw⟩ := choose_or_default (fun N u => Admissible K N C u ∧
    RowsAt N (level N θ) (period N 1) u (c * Y / Real.log Y ^ (4 : ℝ)))
  have hp : Real.log Y ^ (4 : ℝ) = Real.log Y ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  apply hg
  refine ⟨⟨E,w⟩, ?_, ?_⟩
  · simpa only [hp] using hE
  · intro N hN hn
    simpa only [hp] using hw N (hgood N hN hn)

theorem target_card_le {Y : ℝ} (hY : 1 ≤ Y) (E : Finset ℕ) :
    ((targets Y \ E).card : ℝ) ≤ 3*Y := by
  have hc : (targets Y \ E).card ≤ ⌈2*Y⌉₊ :=
    (card_le_card (sdiff_subset.trans (filter_subset _ _))).trans_eq (card_range _)
  have hceil := Nat.ceil_lt_add_one (a := 2*Y) (by linarith)
  exact (show ((targets Y \ E).card : ℝ) ≤ (⌈2*Y⌉₊ : ℝ) by exact_mod_cast hc).trans
    (by linarith)

theorem period_one_pos {Y : ℝ} (hY : 1 ≤ Y) (hlog : 1 ≤ Real.log Y)
    {N : ℕ} (hN : N ∈ targets Y) : 1 ≤ period N 1 := by
  have hYN := (mem_filter.mp hN).2.2.1
  rw [period, Real.rpow_one]
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact hlog.trans (Real.log_le_log (by linarith) hYN)

/-- Sum of absolute marked changes on the good targets. -/
def batch (order : Ordering) (K : ℕ) (Y : ℝ) (E : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (η β : ℝ) (W : Fin r → Set ℝ) : ℝ :=
  ∑ N ∈ targets Y \ E,
    |empirical order K N (w N) (doubleWindow Y N) η (boxIndicator W β)|

theorem batch_le {Y : ℝ} {E : Finset ℕ} {w : ℕ → ℕ → ℝ}
    (hY : 1 ≤ Y) (hlog : 1 ≤ Real.log Y)
    (hsize : ∀ N m : ℕ, m ∈ doubleWindow Y N → (⌈Real.log Y ^ 4⌉₊ : ℝ) < (m : ℝ)^η)
    (hη : 0 ≤ η) (hθ : 0 ≤ θ) (hgap : β + K * η ≤ θ)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hf : FamilyAt K θ C c b Y E w)
    (order : Ordering) {W : Fin r → Set ℝ} (hW : ∀ i, (W i).OrdConnected) :
    batch order K Y E w η β W ≤
      3 * Y * ((K : ℝ)^r * (c*Y / Real.log Y ^ 4) +
        (2*Y / Real.log Y ^ 4) * ((C+1)*(K : ℝ)^r)) := by
  have hy : 0 < Y := by linarith
  have hl : 0 < Real.log Y := by linarith
  have hc' : Real.log Y ^ 4 ≤ (⌈Real.log Y ^ 4⌉₊ : ℝ) := Nat.le_ceil _
  have hp : 0 < ⌈Real.log Y ^ 4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  unfold batch
  apply le_trans _ (mul_le_mul_of_nonneg_right (target_card_le hY E) (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun N hN => ?_
  obtain ⟨ht, hn⟩ := mem_sdiff.mp hN
  obtain ⟨ha, hr⟩ := hf.2 N ht hn
  apply (abs_empirical_box_le order hη hθ hgap hC ha (period_one_pos hY hlog ht)
    hr (doubleWindow_interval Y N) hW hp (fun m hm _ => hsize N m hm)).trans
  have hn' := (mem_filter.mp ht).2.2.2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div₀ (by positivity) hn'.le (by positivity) hc') (by positivity))

/-- Every admissible family as above has vanishing normalized empirical
box projections. The same family works for every fixed r and box. -/
theorem tendsto_batch {E : ℝ → Finset ℕ} {w : ℝ → ℕ → ℕ → ℝ}
    (hη : 0 < η) (hθ : 0 ≤ θ) (hgap : β + K * η ≤ θ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hf : ∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (w Y))
    (order : Ordering) {W : Fin r → Set ℝ} (hW : ∀ i, (W i).OrdConnected) :
    Tendsto (fun Y => ((Real.log Y)^2 / Y^2) * batch order K Y (E Y) (w Y) η β W)
      atTop (𝓝 0) := by
  let a := 3 * ((K : ℝ)^r * c + 2 * ((C+1)*(K : ℝ)^r))
  have hlim : Tendsto (fun Y : ℝ => a / Real.log Y ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      Real.tendsto_log_atTop)
  apply squeeze_zero' (Eventually.of_forall (fun Y => by unfold batch; positivity)) _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_cutoff hη, hf] with Y hY hl hs hg
  have hy : 0 < Y := by linarith
  have hx : 0 < Real.log Y := by linarith
  apply (mul_le_mul_of_nonneg_left (batch_le hY hl hs hη.le hθ hgap hC hc hg order hW)
    (by positivity : 0 ≤ Real.log Y ^ 2 / Y^2)).trans_eq
  unfold a
  field_simp

end FixedLayers.Exclusion

/-!
# Reindexing the reference measure on the two windows

Before discarding exceptional targets the two variables are independent.
This is a finite identity for all test functions of the complement. The
exceptional loss estimate uses only the number of exceptional targets.
-/

open Finset Filter
open scoped Classical Topology

namespace FixedLayers.Exclusion

variable {Y η : ℝ} {K N p m : ℕ}

def inWindow (Y : ℝ) (n : ℕ) : Prop :=
  11*Y/20 < (n : ℝ) ∧ (n : ℝ) ≤ 13*Y/20

def sources (Y : ℝ) : Finset ℕ :=
  (range ⌈2*Y⌉₊).filter (fun p => p.Prime ∧ inWindow Y p)

def complements (K : ℕ) (Y η : ℝ) : Finset ℕ :=
  (range ⌈2*Y⌉₊).filter (fun m => retained K m {x | inWindow Y x} η)

def atTarget (K : ℕ) (Y η : ℝ) (N : ℕ) : Finset ℕ :=
  (range N).filter (fun p => p.Prime ∧ retained K (N-p) (doubleWindow Y N) η)

theorem mem_atTarget_iff (hp : p < N) :
    p ∈ atTarget K Y η N ↔
      p.Prime ∧ inWindow Y p ∧ retained K (N-p) {x | inWindow Y x} η := by
  have he : N-(N-p) = p := by omega
  rw [atTarget, mem_filter]
  simp only [mem_range, hp, true_and, retained, doubleWindow,
    Set.mem_ofPred_eq, he, inWindow]
  tauto

private theorem odd_of_rough (hm : 1 < m)
    (hsize : 2 < (m : ℝ)^η) (he : smallSet m (tiny η m) = ∅) : Odd m := by
  apply Nat.not_even_iff_odd.mp
  intro hev
  have hd : 2 ∣ m := even_iff_two_dvd.mp hev
  have hmem := Nat.prime_two.mem_primeFactors hd (by omega)
  have hmr : 1 < (m : ℝ) := by exact_mod_cast hm
  have ht : tiny η m 2 := by
    apply (div_lt_iff₀ (Real.log_pos hmr)).mpr
    rw [← Real.log_rpow (by linarith : 0 < (m : ℝ))]
    push_cast
    exact Real.log_lt_log (by norm_num) hsize
  have ha : 2 ∈ smallSet m (tiny η m) := mem_filter.mpr ⟨hmem, ht⟩
  simp [he] at ha

private theorem add_mem_targets (hY : 4 ≤ Y)
    (hsize : ∀ m, inWindow Y m → 2 < (m : ℝ)^η)
    (hp : p ∈ sources Y) (hm : m ∈ complements K Y η) :
    p+m ∈ targets Y ∧ p ∈ atTarget K Y η (p+m) := by
  obtain ⟨hprime, hwp⟩ := (mem_filter.mp hp).2
  have hret : retained K m {x | inWindow Y x} η := (mem_filter.mp hm).2
  have hwm : inWindow Y m := hret.2.1
  have hodd := odd_of_rough hret.1 (hsize m hwm) hret.2.2.2.2
  have hpne : p ≠ 2 := by
    intro h
    have := hwp.1
    rw [h] at this
    norm_num at this
    linarith
  have he := (hprime.odd_of_ne_two hpne).add_odd hodd
  have hl : Y ≤ ((p+m : ℕ) : ℝ) := by push_cast; linarith [hwp.1, hwm.1]
  have hu : ((p+m : ℕ) : ℝ) < 2*Y := by push_cast; linarith [hwp.2, hwm.2]
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hu), he, hl, hu⟩, ?_⟩
  have hm1 := hret.1
  exact (mem_atTarget_iff (by omega : p < p+m)).mpr
    ⟨hprime, hwp, by simpa only [Nat.add_sub_cancel_left] using hret⟩

private theorem split_atTarget (hN : N ∈ targets Y) (hp : p ∈ atTarget K Y η N) :
    p ∈ sources Y ∧ N-p ∈ complements K Y η := by
  have hn := mem_range.mp (mem_filter.mp hN).1
  have hl := mem_range.mp (mem_filter.mp hp).1
  obtain ⟨hprime, hwp, hm⟩ := (mem_atTarget_iff hl).mp hp
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hprime, hwp⟩,
    mem_filter.mpr ⟨mem_range.mpr (by omega), hm⟩⟩

/-- Exact product identity, before exceptional targets are removed. -/
theorem full_reference (hY : 4 ≤ Y)
    (hsize : ∀ m, inWindow Y m → 2 < (m : ℝ)^η) (F : ℕ → ℝ) :
    (∑ N ∈ targets Y, ∑ p ∈ atTarget K Y η N, F (N-p)) =
      ((sources Y).card : ℝ) * ∑ m ∈ complements K Y η, F m := by
  symm
  calc
    _ = ∑ _p ∈ sources Y, ∑ m ∈ complements K Y η, F m := by
      rw [sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_sigma' (sources Y) (fun _ => complements K Y η) (fun _ m => F m),
        sum_sigma' (targets Y) (atTarget K Y η) (fun N p => F (N-p))]
      refine sum_nbij' (fun x => ⟨x.1+x.2, x.1⟩) (fun x => ⟨x.2, x.1-x.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨p,m⟩ h
        obtain ⟨hp,hm⟩ := mem_sigma.mp h
        exact mem_sigma.mpr (add_mem_targets hY hsize hp hm)
      · rintro ⟨N,p⟩ h
        obtain ⟨hN,hp⟩ := mem_sigma.mp h
        exact mem_sigma.mpr (split_atTarget hN hp)
      · rintro ⟨p,m⟩ _
        change (⟨p, p+m-p⟩ : Σ _ : ℕ, ℕ) = ⟨p,m⟩
        simp
      · rintro ⟨N,p⟩ h
        have hp : p < N := mem_range.mp (mem_filter.mp (mem_sigma.mp h).2).1
        change (⟨p+(N-p),p⟩ : Σ _ : ℕ, ℕ) = ⟨N,p⟩
        rw [show p+(N-p) = N by omega]
      · rintro ⟨p,m⟩ _
        change F m = F (p+m-p)
        simp

theorem reference_loss (hY : 4 ≤ Y)
    (hsize : ∀ m, inWindow Y m → 2 < (m : ℝ)^η)
    (E : Finset ℕ) (F : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) (hF : ∀ m, |F m| ≤ A) :
    |((sources Y).card : ℝ) * (∑ m ∈ complements K Y η, F m) -
      ∑ N ∈ targets Y \ E, ∑ p ∈ atTarget K Y η N, F (N-p)| ≤
      (E.card : ℝ) * (2*Y*A) := by
  rw [← full_reference hY hsize, ← sum_inter_add_sum_sdiff (targets Y) E, add_sub_cancel_right]
  apply (abs_sum_le_sum_abs _ _).trans
  have hcard : ((targets Y ∩ E).card : ℝ) ≤ (E.card : ℝ) := by
    exact_mod_cast card_le_card (inter_subset_right (s₁ := targets Y) (s₂ := E))
  apply le_trans _ (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2*Y*A))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun N hN => ?_
  have hn := (mem_filter.mp (mem_inter.mp hN).1).2.2.2.le
  have ht : (atTarget K Y η N).card ≤ N := (card_filter_le _ _).trans_eq (card_range N)
  have ht' : ((atTarget K Y η N).card : ℝ) ≤ 2*Y :=
    (show ((atTarget K Y η N).card : ℝ) ≤ N by exact_mod_cast ht).trans hn
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht' hA)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun _ _ => hF _

end FixedLayers.Exclusion

/-!
# Positive and signed totals

The finite sample uses every prime in the source window. Both the order
inequalities and the prime-layer identity hold before normalization.
-/

namespace FixedLayers.Exclusion

variable {Y C η : ℝ} {K N r : ℕ} {E : Finset ℕ} {w : ℕ → ℕ → ℝ}

def referenceMass (K : ℕ) (Y η : ℝ) (E : Finset ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ N ∈ targets Y \ E, ∑ p ∈ atTarget K Y η N, F (N-p)

def signedMass (K : ℕ) (Y η : ℝ) (E : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (F : ℕ → ℝ) : ℝ :=
  ∑ N ∈ targets Y \ E, ∑ p ∈ atTarget K Y η N, (w N p-1) * F (N-p)

theorem signed_bounds (hw : ∀ N ∈ targets Y \ E, Admissible K N C (w N))
    {F : ℕ → ℝ} (hF : ∀ m, 0 ≤ F m) :
    -referenceMass K Y η E F ≤ signedMass K Y η E w F ∧
      signedMass K Y η E w F ≤ (C-1) * referenceMass K Y η E F := by
  unfold referenceMass signedMass
  constructor
  · simp only [← sum_neg_distrib]
    refine sum_le_sum fun N hN => sum_le_sum fun p hp => ?_
    obtain ⟨h, hpr, _⟩ := mem_filter.mp hp
    have hlo := (hw N hN p (mem_range.mp h) hpr).1
    simpa only [neg_one_mul] using
      mul_le_mul_of_nonneg_right (show -1 ≤ w N p-1 by linarith) (hF (N-p))
  · simp only [mul_sum]
    refine sum_le_sum fun N hN => sum_le_sum fun p hp => ?_
    obtain ⟨h, hpr, _⟩ := mem_filter.mp hp
    have hhi := (hw N hN p (mem_range.mp h) hpr).2.1
    exact mul_le_mul_of_nonneg_right (sub_le_sub hhi le_rfl) (hF _)

theorem signed_prime (hw : ∀ N ∈ targets Y \ E, Admissible K N C (w N))
    {F : ℕ → ℝ} (hF : ∀ m, ¬m.Prime → F m = 0) :
    signedMass K Y η E w F = -referenceMass K Y η E F := by
  unfold referenceMass signedMass
  simp only [← sum_neg_distrib]
  refine sum_congr rfl fun N hN => sum_congr rfl fun p hp => ?_
  obtain ⟨h, hpr, _⟩ := mem_filter.mp hp
  by_cases ht : (N-p).Prime
  · simp [(hw N hN p (mem_range.mp h) hpr).2.2.1 ht]
  · simp [hF _ ht]

theorem empirical_eq_atTarget (order : Ordering) (N K : ℕ) (w : ℕ → ℝ)
    (Y η : ℝ) (f : Vec r → ℝ) :
    empirical order K N w (doubleWindow Y N) η f =
      ∑ p ∈ atTarget K Y η N,
        (w p-1) * projects f (orderedCoord (N-p) (order (N-p))) := by
  rw [atTarget, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> simp [changeAt, hp]

theorem signed_projects_eq (order : Ordering) (K : ℕ) (Y η : ℝ) (E : Finset ℕ)
    (w : ℕ → ℕ → ℝ) (f : Vec r → ℝ) :
    signedMass K Y η E w (fun m => projects f (orderedCoord m (order m))) =
      ∑ N ∈ targets Y \ E, empirical order K N (w N) (doubleWindow Y N) η f := by
  simp only [signedMass, empirical_eq_atTarget]

theorem tendsto_signed_boxes {θ β C c b : ℝ} {E : ℝ → Finset ℕ}
    {w : ℝ → ℕ → ℕ → ℝ} (hη : 0 < η) (hθ : 0 ≤ θ) (hgap : β + K*η ≤ θ)
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hf : ∀ᶠ Y in atTop, FamilyAt K θ C c b Y (E Y) (w Y))
    (order : Ordering) {W : Fin r → Set ℝ} (hW : ∀ i, (W i).OrdConnected) :
    Tendsto (fun Y => (Real.log Y ^ 2 / Y^2) *
      signedMass K Y η (E Y) (w Y) (fun m =>
        projects (boxIndicator W β) (orderedCoord m (order m)))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _
    (tendsto_batch hη hθ hgap hC hc hf order hW)
  filter_upwards with Y
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log Y ^ 2 / Y^2), signed_projects_eq]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem eventually_pair_size (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop, ∀ m, inWindow Y m → 2 < (m : ℝ)^η := by
  filter_upwards [eventually_cutoff hη, Real.tendsto_log_atTop.eventually_ge_atTop 2]
    with Y hs hl
  intro m hm
  have hh : m ∈ doubleWindow Y (m+m) := by
    simp only [doubleWindow, Set.mem_ofPred_eq, Nat.add_sub_cancel_left]
    exact ⟨hm.1, hm.2, hm.1, hm.2⟩
  have he : (2 : ℝ)^4 ≤ Real.log Y ^ 4 := pow_le_pow_left₀ (by norm_num) hl _
  exact ((show (2 : ℝ) ≤ 2^4 by norm_num).trans (he.trans (Nat.le_ceil _))).trans_lt
    (hs _ _ hh)

theorem tendsto_reference_loss {b A : ℝ} {E : ℝ → Finset ℕ}
    (hη : 0 < η) (hA : 0 ≤ A)
    (he : ∀ᶠ Y in atTop, ((E Y).card : ℝ) ≤ b*Y/Real.log Y^4)
    (F : ℝ → ℕ → ℝ) (hF : ∀ Y m, |F Y m| ≤ A) :
    Tendsto (fun Y => (Real.log Y ^ 2 / Y^2) *
      (((sources Y).card : ℝ) * (∑ m ∈ complements K Y η, F Y m) -
        referenceMass K Y η (E Y) (F Y))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun Y : ℝ => (2*b*A) / Real.log Y^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
      Real.tendsto_log_atTop)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_pair_size hη, he] with Y hY hl hs hE
  have hy : 0 < Y := by linarith
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log Y ^ 2 / Y^2)]
  have hb := (reference_loss (K := K) hY hs (E Y) (F Y) hA (hF Y)).trans
    (mul_le_mul_of_nonneg_right hE (by positivity))
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ Real.log Y^2 / Y^2)).trans_eq
  field_simp

end FixedLayers.Exclusion
