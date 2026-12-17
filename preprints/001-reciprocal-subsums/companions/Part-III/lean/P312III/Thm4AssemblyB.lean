import P312III.Thm4WholeBox

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.deprecated false

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- Place a chosen subset first in an ordering of `E`. -/
lemma list_prefix_exists {E S0 : Finset ℕ} (hS0 : S0 ⊆ E) :
    ∃ l : List ℕ, l.Nodup ∧ l.toFinset = E ∧
      (l.take S0.card).toFinset = S0 := by
  classical
  let l : List ℕ := S0.sort (· ≤ ·) ++ (E \ S0).sort (· ≤ ·)
  have hnd1 : (S0.sort (· ≤ ·)).Nodup := Finset.sort_nodup S0 (· ≤ ·)
  have hnd2 : ((E \ S0).sort (· ≤ ·)).Nodup := Finset.sort_nodup (E \ S0) (· ≤ ·)
  have hdisj : List.Disjoint (S0.sort (· ≤ ·)) ((E \ S0).sort (· ≤ ·)) := by
    rw [List.disjoint_iff_ne]
    intro a ha b hb hab
    rw [Finset.mem_sort] at ha hb
    rw [Finset.mem_sdiff] at hb
    apply hb.2
    rw [← hab]
    exact ha
  have hnd : l.Nodup := hnd1.append hnd2 hdisj
  have htof : l.toFinset = E := by
    dsimp [l]
    rw [List.toFinset_append, Finset.sort_toFinset, Finset.sort_toFinset]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hx | ⟨hx, hxnot⟩)
      · exact hS0 hx
      · exact hx
    · intro hx
      by_cases hxS : x ∈ S0
      · exact Or.inl hxS
      · exact Or.inr ⟨hx, hxS⟩
  have htake : l.take S0.card = S0.sort (· ≤ ·) := by
    dsimp [l]
    have hlen : (S0.sort (· ≤ ·)).length = S0.card :=
      Finset.length_sort (s := S0) (r := (· ≤ ·))
    rw [← hlen]
    simp [List.take_append]
  refine ⟨l, hnd, htof, ?_⟩
  rw [htake, Finset.sort_toFinset]

lemma noShortDiff_subset {x : ℝ} {S0 S : Finset ℕ} (hS : S ⊆ S0)
    (hcard : S.card ≤ S0.card) (hno : NoShortDiff x S0) (hx : 0 < x) :
    NoShortDiff x S := by
  classical
  intro d hsupp hbound hsum
  let e : ℕ → ℤ := fun p => if p ∈ S then d p else 0
  have hsupp_eq : suppIn S0 e = suppIn S d := by
    ext p
    simp only [suppIn, Finset.mem_filter]
    constructor
    · rintro ⟨hpS0, hne⟩
      have hpS : p ∈ S := by
        by_contra hnot
        apply hne
        simp [e, hnot]
      exact ⟨hpS, by simpa [e, hpS] using hne⟩
    · rintro ⟨hpS, hne⟩
      exact ⟨hS hpS, by simpa [e, hpS] using hne⟩
  have hsupp0 : (suppIn S0 e).card ≤ beta * (S0.card : ℝ) := by
    rw [hsupp_eq]
    have hβnn : 0 ≤ beta := by unfold beta; norm_num
    have hcardR : (S.card : ℝ) ≤ (S0.card : ℝ) := by exact_mod_cast hcard
    calc (suppIn S d).card ≤ beta * (S.card : ℝ) := hsupp
      _ ≤ beta * (S0.card : ℝ) := mul_le_mul_of_nonneg_left hcardR hβnn
  have hDnonneg : (0 : ℝ) ≤ Dstar x := by
    unfold Dstar
    exact Real.rpow_nonneg (le_of_lt hx) _
  have hbound0 : ∀ p ∈ S0, |(e p : ℝ)| ≤ Dstar x * (H x p : ℝ) := by
    intro p hpS0
    by_cases hpS : p ∈ S
    · have he : (e p : ℝ) = (d p : ℝ) := by simp [e, hpS]
      rw [he]
      exact hbound p hpS
    · have he : e p = 0 := by simp [e, hpS]
      rw [he]
      simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg hDnonneg (Nat.cast_nonneg _)
  have hsum0 : |recipSumInt S0 e| ≤ Dstar x * eta x := by
    have heq : recipSumInt S0 e = recipSumInt S d := by
      unfold recipSumInt
      let f : ℕ → ℝ := fun p => if p ∈ S then (d p : ℝ) / (p : ℝ) else 0
      have h1 : (∑ p ∈ S0, (e p : ℝ) / (p : ℝ)) = ∑ p ∈ S0, f p := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hpS : p ∈ S <;> simp [e, f, hpS]
      have h2 : (∑ p ∈ S0, f p) = ∑ p ∈ S, f p := by
        symm
        exact Finset.sum_subset hS (fun p hpS0 hpnot => by simp [f, hpnot])
      have h3 : (∑ p ∈ S, f p) = ∑ p ∈ S, (d p : ℝ) / (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hpS
        simp [f, hpS]
      calc (∑ p ∈ S0, (e p : ℝ) / (p : ℝ)) = ∑ p ∈ S0, f p := h1
        _ = ∑ p ∈ S, f p := h2
        _ = ∑ p ∈ S, (d p : ℝ) / (p : ℝ) := h3
    rw [heq]
    exact hsum
  have hzero := hno e hsupp0 hbound0 hsum0
  intro p hpS
  have hzp := hzero p (hS hpS)
  simpa [e, hpS] using hzp

lemma logV_sub_mul_le {x : ℝ} {T I : Finset ℕ} {A0 C : ℝ} (hI : I ⊆ T)
    (hspread : ∀ p ∈ T, |Real.log ((H x p + 1 : ℕ) : ℝ) - A0| ≤ C) :
    |Real.log (V x I : ℝ) - (I.card : ℝ) * A0| ≤ (I.card : ℝ) * C := by
  classical
  rw [log_V_eq_sum]
  have hcard : (I.card : ℝ) * A0 = ∑ p ∈ I, A0 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcard, ← Finset.sum_sub_distrib]
  have htri := Finset.abs_sum_le_sum_abs (s := I)
    (f := fun p => Real.log ((H x p + 1 : ℕ) : ℝ) - A0)
  have hsumle : (∑ p ∈ I, |Real.log ((H x p + 1 : ℕ) : ℝ) - A0|) ≤
      ∑ p ∈ I, C := by
    apply Finset.sum_le_sum
    intro p hpI
    exact hspread p (hI hpI)
  have hconst : (∑ p ∈ I, C) = (I.card : ℝ) * C := by
    rw [Finset.sum_const, nsmul_eq_mul]
  linarith

lemma firstStop_logV_bounds {x : ℝ} {l : List ℕ} {k : ℕ} {C : ℝ}
    (hk : FirstStop x l k) (hNodup : l.Nodup) (hx : 0 < x)
    (hmax : ∀ p ∈ (l.take k).toFinset,
      Real.log ((H x p + 1 : ℕ) : ℝ) ≤ C) :
    x ≤ Real.log (V x (l.take k).toFinset : ℝ) ∧
      Real.log (V x (l.take k).toFinset : ℝ) ≤ x + C := by
  classical
  have hVpos : (0 : ℝ) < (V x (l.take k).toFinset : ℝ) := by exact_mod_cast V_pos x _
  have hexp_pos : (0 : ℝ) < Real.exp x := Real.exp_pos x
  have hlog_ge : x ≤ Real.log (V x (l.take k).toFinset : ℝ) := by
    have h := Real.log_le_log hexp_pos hk.2.2
    rw [Real.log_exp] at h
    exact h
  have hk1 : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    have hVempty : (l.take k).toFinset = ∅ := by simp [hk0]
    have h1 : V x (l.take k).toFinset = 1 := by simp [hVempty, V]
    have h1R : (V x (l.take k).toFinset : ℝ) = 1 := by rw [h1]; norm_num
    have h2 : Real.exp x ≤ (1 : ℝ) := by
      have hh := hk.2.2
      rw [h1R] at hh
      exact hh
    have h3 : (1 : ℝ) < Real.exp x := by
      have h := Real.exp_lt_exp.mpr hx
      simpa using h
    linarith
  have hklt : k - 1 < l.length := by
    have hle := hk.1
    omega
  have htake_eq : l.take k = l.take (k - 1) ++ [l[k - 1]] := by
    have h := List.take_concat_get' l (i := k - 1) hklt
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at h
    exact h.symm
  have hprev_log_lt : Real.log (V x (l.take (k - 1)).toFinset : ℝ) < x := by
    have hprevV : V x (l.take (k - 1)).toFinset < Real.exp x := by
      simpa using hk.2.1 (k - 1) (by omega)
    have hlog := Real.log_lt_log (by exact_mod_cast V_pos x _) hprevV
    rwa [Real.log_exp] at hlog
  have hp_not_prev : l[k - 1] ∉ (l.take (k - 1)).toFinset := by
    intro hmem
    rw [List.mem_toFinset] at hmem
    obtain ⟨j, hjlt, hjeq⟩ := List.mem_iff_getElem.mp hmem
    have hj_lt_k1 : j < k - 1 := by
      have h := hjlt
      rw [List.length_take] at h
      omega
    have hj_lt_l : j < l.length := by omega
    have hget : (l.take (k - 1))[j] = l[j] := by simp
    rw [hget] at hjeq
    have heq : j = k - 1 := (List.Nodup.getElem_inj_iff hNodup).mp hjeq
    omega
  have hS_eq : (l.take k).toFinset = insert (l[k - 1]) (l.take (k - 1)).toFinset := by
    rw [htake_eq, List.toFinset_append]
    ext q
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
      Finset.notMem_empty, or_false]
    constructor
    · rintro (hq | rfl)
      · exact Or.inr hq
      · exact Or.inl rfl
    · rintro (rfl | hq)
      · exact Or.inr rfl
      · exact Or.inl hq
  have hV_decomp : V x (l.take k).toFinset =
      (H x (l[k - 1]) + 1) * V x (l.take (k - 1)).toFinset := by
    rw [hS_eq]
    unfold V
    rw [Finset.prod_insert hp_not_prev]
  have hp_mem : l[k - 1] ∈ (l.take k).toFinset := by
    rw [hS_eq]
    simp
  have hlogH_le : Real.log ((H x (l[k - 1]) + 1 : ℕ) : ℝ) ≤ C := hmax _ hp_mem
  have hHpos : (0 : ℝ) < ((H x (l[k - 1]) + 1 : ℕ) : ℝ) := by positivity
  have hlog_decomp :
      Real.log (V x (l.take k).toFinset : ℝ) =
        Real.log ((H x (l[k - 1]) + 1 : ℕ) : ℝ) +
          Real.log (V x (l.take (k - 1)).toFinset : ℝ) := by
    rw [hV_decomp]
    rw [Nat.cast_mul]
    have hVpos_prev : (0 : ℝ) < (V x (l.take (k - 1)).toFinset : ℝ) := by
      exact_mod_cast V_pos x _
    rw [Real.log_mul (ne_of_gt hHpos) (ne_of_gt hVpos_prev)]
  constructor
  · exact hlog_ge
  · rw [hlog_decomp]
    linarith

lemma subset_logV_error {x : ℝ} {S I : Finset ℕ} {A0 Csp U B : ℝ}
    (hI : I ⊆ S)
    (hspread : ∀ p ∈ S, |Real.log ((H x p + 1 : ℕ) : ℝ) - A0| ≤ Csp)
    (hVlow : x ≤ Real.log (V x S : ℝ))
    (hVhigh : Real.log (V x S : ℝ) ≤ x + U)
    (hm : (I.card : ℝ) = ((⌊beta * (S.card : ℝ)⌋₊ : ℕ) : ℝ))
    (hscard : (S.card : ℝ) ≤ B) (hCsp : 0 ≤ Csp) :
    |Real.log (V x I : ℝ) - beta * x| ≤
      beta * U + (2 * beta * B + 1) * Csp + |A0| := by
  classical
  let s : ℝ := (S.card : ℝ)
  let m : ℝ := (I.card : ℝ)
  let lS : ℝ := Real.log (V x S : ℝ)
  let lI : ℝ := Real.log (V x I : ℝ)
  have hfloor_le : m ≤ beta * s := by
    dsimp [m, s]
    rw [hm]
    exact Nat.floor_le (by unfold beta; positivity)
  have hfloor_lt : beta * s < m + 1 := by
    dsimp [m, s]
    rw [hm]
    exact Nat.lt_floor_add_one (beta * (S.card : ℝ))
  have hm_abs : |m - beta * s| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hIm : |lI - m * A0| ≤ m * Csp := by
    have h := logV_sub_mul_le (x := x) (T := S) (I := I) (A0 := A0) (C := Csp) hI hspread
    simpa [lI, m] using h
  have hS : |lS - s * A0| ≤ s * Csp := by
    have h := logV_sub_mul_le (x := x) (T := S) (I := S) (A0 := A0) (C := Csp)
      (Finset.Subset.refl S) hspread
    simpa [lS, s] using h
  have hS' : |s * A0 - lS| ≤ s * Csp := by
    simpa [abs_sub_comm] using hS
  have hVdiff : |lS - x| ≤ U := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hrewrite : lI - beta * x =
      (lI - m * A0) + (m - beta * s) * A0 + beta * (s * A0 - lS) + beta * (lS - x) := by
    dsimp [lI, lS, m, s]
    ring
  have htri := abs_add_le ((lI - m * A0) + (m - beta * s) * A0 + beta * (s * A0 - lS))
    (beta * (lS - x))
  have htri2 := abs_add_le ((lI - m * A0) + (m - beta * s) * A0) (beta * (s * A0 - lS))
  have htri3 := abs_add_le (lI - m * A0) ((m - beta * s) * A0)
  have hBetaPos : (0 : ℝ) < beta := by unfold beta; norm_num
  have hAabs : |(m - beta * s) * A0| ≤ |A0| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hm_abs (abs_nonneg A0)
    linarith
  have hBabs : |beta * (s * A0 - lS)| ≤ beta * (s * Csp) := by
    rw [abs_mul, abs_of_pos hBetaPos]
    exact mul_le_mul_of_nonneg_left hS' (le_of_lt hBetaPos)
  have hDabs : |beta * (lS - x)| ≤ beta * U := by
    rw [abs_mul, abs_of_pos hBetaPos]
    exact mul_le_mul_of_nonneg_left hVdiff (le_of_lt hBetaPos)
  have hm_le : m ≤ beta * s := hfloor_le
  have hmC : m * Csp ≤ beta * B * Csp := by
    have h1 : m * Csp ≤ (beta * s) * Csp := mul_le_mul_of_nonneg_right hm_le hCsp
    have h2 : (beta * s) * Csp ≤ (beta * B) * Csp := by
      apply mul_le_mul_of_nonneg_right _ hCsp
      have hβnn : 0 ≤ beta := le_of_lt hBetaPos
      exact mul_le_mul_of_nonneg_left hscard hβnn
    linarith
  have hsC : beta * (s * Csp) ≤ beta * B * Csp := by
    have hβnn : 0 ≤ beta := le_of_lt hBetaPos
    have h1 : s * Csp ≤ B * Csp := mul_le_mul_of_nonneg_right hscard hCsp
    calc beta * (s * Csp) ≤ beta * (B * Csp) := mul_le_mul_of_nonneg_left h1 hβnn
      _ = beta * B * Csp := by ring
  have hnorm : |lI - beta * x| ≤ m * Csp + |A0| + beta * (s * Csp) + beta * U := by
    rw [hrewrite]
    have h0 : |(lI - m * A0) + (m - beta * s) * A0 +
        beta * (s * A0 - lS) + beta * (lS - x)| =
        |((lI - m * A0) + (m - beta * s) * A0 + beta * (s * A0 - lS)) +
          beta * (lS - x)| := by ring_nf
    rw [h0]
    have step1 : |((lI - m * A0) + (m - beta * s) * A0 + beta * (s * A0 - lS)) +
          beta * (lS - x)| ≤
        |(lI - m * A0) + (m - beta * s) * A0 + beta * (s * A0 - lS)| +
          |beta * (lS - x)| := htri
    have step2 : |(lI - m * A0) + (m - beta * s) * A0 + beta * (s * A0 - lS)| ≤
        |(lI - m * A0) + (m - beta * s) * A0| + |beta * (s * A0 - lS)| := htri2
    have step3 : |(lI - m * A0) + (m - beta * s) * A0| ≤
        |lI - m * A0| + |(m - beta * s) * A0| := htri3
    linarith [step1, step2, step3, hIm, hAabs, hBabs, hDabs]
  have hCsp_nonneg := hCsp
  linarith [hnorm, hmC, hsC, hCsp_nonneg]

lemma wholeBox_prod_log_bound {x : ℝ} {S J : Finset ℕ} {A0 Csp U B AA : ℝ}
    (hJ : J ⊆ S)
    (hspread : ∀ p ∈ S, |Real.log ((H x p + 1 : ℕ) : ℝ) - A0| ≤ Csp)
    (hVhigh : Real.log (V x S : ℝ) ≤ x + U)
    (hscard : (S.card : ℝ) ≤ B)
    (hJlo : (1 - beta) * (S.card : ℝ) ≤ (J.card : ℝ))
    (hJhi : (J.card : ℝ) ≤ (1 - beta) * (S.card : ℝ) + 1)
    (hCsp : 0 ≤ Csp) (hAabs : |A0| ≤ AA) (hbeta1 : beta ≤ 1) :
    Real.log ((∏ p ∈ J, ((H x p + 1 : ℕ) : ℝ))) ≤
      (1 - beta) * x + ((1 - beta) * U + (2 * (1 - beta) * B + 1) * Csp + AA) := by
  classical
  let s : ℝ := (S.card : ℝ)
  let j : ℝ := (J.card : ℝ)
  let lS : ℝ := Real.log (V x S : ℝ)
  let lJ : ℝ := Real.log (V x J : ℝ)
  have hJprod : (∏ p ∈ J, ((H x p + 1 : ℕ) : ℝ)) = (V x J : ℝ) := by
    unfold V
    push_cast
    rfl
  rw [hJprod]
  have hJlog := logV_sub_mul_le (x := x) (T := S) (I := J) (A0 := A0) (C := Csp)
    hJ hspread
  have hSlog := logV_sub_mul_le (x := x) (T := S) (I := S) (A0 := A0) (C := Csp)
    (Finset.Subset.refl S) hspread
  have hJlog' : |lJ - j * A0| ≤ j * Csp := by simpa [lJ, j] using hJlog
  have hSlog' : |lS - s * A0| ≤ s * Csp := by simpa [lS, s] using hSlog
  have hJupper : lJ ≤ j * A0 + j * Csp := by
    have h := (abs_le.mp hJlog').2
    linarith
  have hS_upper : s * A0 ≤ lS + s * Csp := by
    have h := (abs_le.mp hSlog').1
    linarith
  have hbase_le : (1 - beta) * (s * A0) ≤ (1 - beta) * (x + U + s * Csp) := by
    have h1 : s * A0 ≤ x + U + s * Csp := by linarith [hS_upper, hVhigh]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hd_nonneg : 0 ≤ j - (1 - beta) * s := by linarith [hJlo]
  have hd_le1 : j - (1 - beta) * s ≤ 1 := by linarith [hJhi]
  have hdA : (j - (1 - beta) * s) * A0 ≤ AA := by
    have h1 : (j - (1 - beta) * s) * A0 ≤ (j - (1 - beta) * s) * |A0| := by
      have := le_abs_self A0
      exact mul_le_mul_of_nonneg_left this hd_nonneg
    have h2 : (j - (1 - beta) * s) * |A0| ≤ 1 * |A0| :=
      mul_le_mul_of_nonneg_right hd_le1 (abs_nonneg A0)
    linarith [hAabs]
  have hjA_split : j * A0 = (1 - beta) * (s * A0) + (j - (1 - beta) * s) * A0 := by ring
  have hbeta_nn : 0 ≤ 1 - beta := by linarith
  have hjCsp : j * Csp ≤ ((1 - beta) * B + 1) * Csp := by
    have h1 : j ≤ (1 - beta) * B + 1 := by
      have hsB : (1 - beta) * s ≤ (1 - beta) * B :=
        mul_le_mul_of_nonneg_left hscard hbeta_nn
      linarith [hJhi, hsB]
    have := mul_le_mul_of_nonneg_right h1 hCsp
    nlinarith [hCsp]
  have hbaseCsp : (1 - beta) * (s * Csp) ≤ (1 - beta) * B * Csp := by
    have h1 : s * Csp ≤ B * Csp := mul_le_mul_of_nonneg_right hscard hCsp
    have h2 := mul_le_mul_of_nonneg_left h1 hbeta_nn
    nlinarith [hbeta_nn, hCsp, hscard]
  have hjA_le : j * A0 ≤ (1 - beta) * (x + U + s * Csp) + AA := by
    rw [hjA_split]
    linarith [hbase_le, hdA]
  have htotal : lJ ≤ (1 - beta) * x +
      ((1 - beta) * U + (2 * (1 - beta) * B + 1) * Csp + AA) := by
    have h1 : (1 - beta) * (x + U + s * Csp) =
        (1 - beta) * x + (1 - beta) * U + (1 - beta) * (s * Csp) := by ring
    linarith [hJupper, hjA_le, hjCsp, hbaseCsp, h1]
  exact htotal

end

end P312III
