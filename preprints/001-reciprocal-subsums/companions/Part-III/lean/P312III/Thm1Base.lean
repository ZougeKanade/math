import P312III.Thm3Aux

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

@[expose] public section

namespace P312III

open Finset

noncomputable section

/-- Elementary lower bound `2|y| ≤ |sin(πy)|` on `|y| ≤ 1/2`. -/
lemma sin_pi_abs_ge_two_abs {y : ℝ} (hy : |y| ≤ 1 / 2) :
    2 * |y| ≤ |Real.sin (Real.pi * y)| := by
  let u : ℝ := |y|
  have hu0 : 0 ≤ u := abs_nonneg y
  have hupos : 0 ≤ Real.pi * u := by positivity
  have huhalf : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hmul := Real.mul_le_sin hupos huhalf
  have hleft : (2 / Real.pi) * (Real.pi * u) = 2 * u := by
    field_simp [Real.pi_pos.ne']
  rw [hleft] at hmul
  have hargabs : |Real.pi * y| = Real.pi * u := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hlepi : |Real.pi * y| ≤ Real.pi := by
    rw [hargabs]
    nlinarith [Real.pi_pos, hu0]
  have hsinabs : |Real.sin (Real.pi * y)| = Real.sin |Real.pi * y| :=
    Real.abs_sin_eq_sin_abs_of_abs_le_pi hlepi
  rw [hsinabs, hargabs]
  exact hmul

/-- Upper bound for the normalized Fejér kernel away from zero. -/
lemma fejerK_le_inv_four_sq {K : ℕ} (hK : 0 < K) {y : ℝ}
    (hy1 : |y| ≤ 1 / 2) (hy0 : y ≠ 0) :
    fejerK K y ≤ 1 / (4 * (K : ℝ) * y ^ 2) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let z : ℂ := cphase y
  have hz : ‖z‖ = 1 := cphase_norm y
  have hzpow : ‖z ^ K‖ = 1 := by rw [norm_pow, hz, one_pow]
  have hsinpos : 0 < |Real.sin (Real.pi * y)| := by
    have h := sin_pi_abs_ge_two_abs hy1
    have hypos : 0 < |y| := abs_pos.mpr hy0
    linarith
  have hnormz1 : 2 * |Real.sin (Real.pi * y)| = ‖z - 1‖ := by
    rw [norm_cphase_sub_one]
  have hnormzpos : 0 < ‖z - 1‖ := by linarith
  have hzne : z - 1 ≠ 0 := norm_pos_iff.mp hnormzpos
  have hmul := congrArg norm (geomSum_mul_sub_one z K)
  have hnorm_mul : ‖(z - 1) * geomSum z K‖ =
      ‖z - 1‖ * ‖geomSum z K‖ := norm_mul _ _
  have hnum : ‖z ^ K - 1‖ ≤ 2 := by
    have h := norm_sub_le (z ^ K) 1
    rw [hzpow] at h
    have h1 : ‖(1 : ℂ)‖ = 1 := by simp
    rw [h1] at h
    norm_num at h ⊢
    exact h
  have hgeom : ‖geomSum z K‖ ≤ 1 / |Real.sin (Real.pi * y)| := by
    have hprod : ‖z - 1‖ * ‖geomSum z K‖ ≤ 2 := by
      rw [hnorm_mul] at hmul
      rw [hmul]
      exact hnum
    have hdiv : ‖geomSum z K‖ ≤ 2 / ‖z - 1‖ := by
      rw [le_div_iff₀ hnormzpos]
      linarith
    calc
      ‖geomSum z K‖ ≤ 2 / ‖z - 1‖ := hdiv
      _ = 1 / |Real.sin (Real.pi * y)| := by
            rw [← hnormz1]
            field_simp [hsinpos.ne']
  have hsin_lower := sin_pi_abs_ge_two_abs hy1
  have hyabs_pos : 0 < |y| := abs_pos.mpr hy0
  have hgeom2 : ‖geomSum z K‖ ≤ 1 / (2 * |y|) := by
    have hsinpos2 : 0 < 2 * |y| := by positivity
    calc
      ‖geomSum z K‖ ≤ 1 / |Real.sin (Real.pi * y)| := hgeom
      _ ≤ 1 / (2 * |y|) := one_div_le_one_div_of_le hsinpos2 hsin_lower
  have hsq : ‖geomSum z K‖ ^ 2 ≤ 1 / (4 * y ^ 2) := by
    have hnonneg : 0 ≤ ‖geomSum z K‖ := norm_nonneg _
    have hdenpos : 0 < 2 * |y| := by positivity
    have hstep : ‖geomSum z K‖ ^ 2 ≤ (1 / (2 * |y|)) ^ 2 :=
      pow_le_pow_left₀ hnonneg hgeom2 2
    have hsqy : |y| ^ 2 = y ^ 2 := sq_abs y
    have hEq : (1 / (2 * |y|)) ^ 2 = 1 / (4 * y ^ 2) := by
      rw [← hsqy]
      field_simp [abs_pos.mpr hy0 |>.ne']
      ring
    rw [hEq] at hstep
    exact hstep
  unfold fejerK
  calc
    (1 / (K : ℝ)) * ‖geomSum (cphase y) K‖ ^ 2
        ≤ (1 / (K : ℝ)) * (1 / (4 * y ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (4 * (K : ℝ) * y ^ 2) := by
          field_simp [hKpos.ne', hy0]

/-- Perturbation cap `⌊p/(8m)⌋`. -/
def pertCap (m p : ℕ) : ℕ := ⌊(p : ℝ) / (8 * (m : ℝ))⌋₊

/-- Squared modulus of the perturbation characteristic factor on `S` at frequency `d`. -/
def psi (m : ℕ) (S : Finset ℕ) (d : ℤ) : ℝ :=
  ∏ p ∈ S, ‖factorSum p (pertCap m p + 1) d‖ ^ 2

lemma psi_nonneg (m : ℕ) (S : Finset ℕ) (d : ℤ) : 0 ≤ psi m S d := by
  unfold psi
  exact Finset.prod_nonneg (fun p hp => sq_nonneg _)

lemma psi_le_one (m : ℕ) {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (d : ℤ) :
    psi m S d ≤ 1 := by
  unfold psi
  calc
    (∏ p ∈ S, ‖factorSum p (pertCap m p + 1) d‖ ^ 2)
        ≤ ∏ _p ∈ S, (1 : ℝ) := by
          apply Finset.prod_le_prod₀
          · intro p hp
            exact sq_nonneg _
          · intro p hp
            have hp0 : 0 < p := (hprime p hp).pos
            have hnorm := factorSum_norm_le_one p (pertCap m p + 1) d hp0
            have hsq : ‖factorSum p (pertCap m p + 1) d‖ ^ 2 ≤ 1 := by
              nlinarith [norm_nonneg (factorSum p (pertCap m p + 1) d)]
            simpa using hsq
    _ = 1 := by simp

lemma factorSum_pert_sq_le {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (d : ℤ)
    (hd : cres p d ≠ 0) :
    ‖factorSum p (pertCap m p + 1) d‖ ^ 2 ≤
      (4 * (m : ℝ) / |((cres p d : ℤ) : ℝ)|) ^ 2 := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  let M : ℕ := pertCap m p + 1
  have hMpos : 0 < M := by dsimp [M]; omega
  have hx_nonneg : 0 ≤ (p : ℝ) / (8 * (m : ℝ)) := by positivity
  have hx_lt : (p : ℝ) / (8 * (m : ℝ)) < (M : ℝ) := by
    dsimp [M, pertCap]
    push_cast
    exact Nat.lt_floor_add_one ((p : ℝ) / (8 * (m : ℝ)))
  have hMge : (p : ℝ) / (8 * (m : ℝ)) ≤ (M : ℝ) := hx_lt.le
  have hrpos : 0 < |((cres p d : ℤ) : ℝ)| := by
    exact abs_pos.mpr (by exact_mod_cast hd)
  have hnorm := factorSum_norm_le_inv p M d hp hMpos hd
  have hbound : (p : ℝ) / (2 * (M : ℝ) * |((cres p d : ℤ) : ℝ)|) ≤
      4 * (m : ℝ) / |((cres p d : ℤ) : ℝ)| := by
    rw [div_le_div_iff₀ (by positivity) hrpos]
    have hmul : (p : ℝ) ≤ 8 * (m : ℝ) * (M : ℝ) := by
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ))).mp hMge
      linarith
    nlinarith [hmul, hrpos]
  have hnorm_le : ‖factorSum p M d‖ ≤ 4 * (m : ℝ) / |((cres p d : ℤ) : ℝ)| :=
    hnorm.trans hbound
  have hnonneg : 0 ≤ ‖factorSum p M d‖ := norm_nonneg _
  have hrhs_nonneg : 0 ≤ 4 * (m : ℝ) / |((cres p d : ℤ) : ℝ)| := by positivity
  have hsq := pow_le_pow_left₀ hnonneg hnorm_le 2
  simpa [M] using hsq

lemma factorSum_pert_sq_le_one (m p : ℕ) (hp : 0 < p) (d : ℤ) :
    ‖factorSum p (pertCap m p + 1) d‖ ^ 2 ≤ 1 := by
  have hnorm := factorSum_norm_le_one p (pertCap m p + 1) d hp
  have hnonneg := norm_nonneg (factorSum p (pertCap m p + 1) d)
  nlinarith

lemma psi_le_of_near_count {m H k : ℕ} (hm : 0 < m) (hH : 4 * m ≤ H)
    (hHpos : 0 < H) {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) (d : ℤ)
    (hk : k ≤ S.card)
    (hcard : (S.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)).card ≤ k) :
    psi m S d ≤ ((4 * (m : ℝ) / (H : ℝ)) ^ 2) ^ (S.card - k) := by
  classical
  let c : ℝ := (4 * (m : ℝ) / (H : ℝ)) ^ 2
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by
    have hratio : 4 * (m : ℝ) / (H : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hHpos)]
      exact_mod_cast hH
    have hnonneg : 0 ≤ 4 * (m : ℝ) / (H : ℝ) := by positivity
    have hsq := pow_le_pow_left₀ hnonneg hratio 2
    have hone : (1 : ℝ) ^ 2 = 1 := by norm_num
    rw [hone] at hsq
    exact hsq
  let near := S.filter fun p => |(cres p d : ℝ)| ≤ (H : ℝ)
  let far := S.filter fun p => ¬ |(cres p d : ℝ)| ≤ (H : ℝ)
  have hsplit : S = near ∪ far := by
    ext p
    by_cases hp : p ∈ S <;> by_cases hle : |(cres p d : ℝ)| ≤ (H : ℝ)
    · simp [near, far, hp, hle]
    · have hlt : (H : ℝ) < |(cres p d : ℝ)| := lt_of_not_ge hle
      simp [near, far, hp, hle, hlt]
    · simp [near, far, hp]
    · simp [near, far, hp]
  have hdisj : Disjoint near far := by
    rw [Finset.disjoint_left]
    intro p hpn hpf
    exact (Finset.mem_filter.mp hpf).2 (Finset.mem_filter.mp hpn).2
  have hprod_split : psi m S d = psi m near d * psi m far d := by
    dsimp [psi, near, far]
    conv_lhs => rw [hsplit]
    rw [Finset.prod_union hdisj]
  have hnear_le : psi m near d ≤ 1 := by
    apply psi_le_one
    intro p hp
    exact hprime p (Finset.mem_filter.mp hp).1
  have hfar_le : psi m far d ≤ c ^ far.card := by
    dsimp [psi]
    have hterm : ∀ p ∈ far,
        ‖factorSum p (pertCap m p + 1) d‖ ^ 2 ≤ c := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hpfar : ¬ |(cres p d : ℝ)| ≤ (H : ℝ) := (Finset.mem_filter.mp hp).2
      have hp0 : 0 < p := (hprime p hpS).pos
      have hdec : (H : ℝ) < |(cres p d : ℝ)| := lt_of_not_ge hpfar
      have hHposR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hHpos
      have hrpos : 0 < |(cres p d : ℝ)| := lt_trans hHposR hdec
      have hdne : cres p d ≠ 0 := by
        intro h0
        rw [h0] at hrpos
        simp at hrpos
      have hsq := factorSum_pert_sq_le hm hp0 d hdne
      have hdec' : (H : ℝ) ≤ |((cres p d : ℤ) : ℝ)| := hdec.le
      have hratio : 4 * (m : ℝ) / |((cres p d : ℤ) : ℝ)| ≤
          4 * (m : ℝ) / (H : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) hHposR hdec'
      have hratio_nonneg : 0 ≤ 4 * (m : ℝ) / |((cres p d : ℤ) : ℝ)| := by positivity
      have hsq2 := pow_le_pow_left₀ hratio_nonneg hratio 2
      have hsq' : ‖factorSum p (pertCap m p + 1) d‖ ^ 2 ≤
          (4 * (m : ℝ) / |((cres p d : ℤ) : ℝ)|) ^ 2 := by
        simpa using hsq
      exact hsq'.trans hsq2
    calc
      (∏ p ∈ far, ‖factorSum p (pertCap m p + 1) d‖ ^ 2)
          ≤ ∏ _p ∈ far, c := by
            apply Finset.prod_le_prod₀
            · intro p hp
              exact sq_nonneg _
            · intro p hp
              exact hterm p hp
      _ = c ^ far.card := by simp
  have hcardfar : far.card = S.card - near.card := by
    have hsub : near ⊆ S := Finset.filter_subset _ _
    have hfar_eq : far = S \ near := by
      ext p
      by_cases hp : p ∈ S <;> by_cases hle : |(cres p d : ℝ)| ≤ (H : ℝ)
      · simp [near, far, hp, hle]
      · have hlt : (H : ℝ) < |(cres p d : ℝ)| := lt_of_not_ge hle
        simp [near, far, hp, hle, hlt]
      · simp [near, far, hp]
      · simp [near, far, hp]
    rw [hfar_eq, Finset.card_sdiff_of_subset hsub]
  have hnearcard : near.card ≤ k := hcard
  have hfar_ge : S.card - k ≤ far.card := by
    rw [hcardfar]
    omega
  have hpow_le : c ^ far.card ≤ c ^ (S.card - k) := by
    exact pow_le_pow_of_le_one hc0 hc1 hfar_ge
  calc
    psi m S d = psi m near d * psi m far d := hprod_split
    _ ≤ 1 * c ^ far.card := by
          exact mul_le_mul hnear_le hfar_le (psi_nonneg m far d) zero_le_one
    _ ≤ c ^ (S.card - k) := by
          rw [one_mul]
          exact hpow_le

/-- Greedy directed rounding: for any finite set of positive denominators,
there are integer centers within `1` of `t₀ p/m'` whose reciprocal sum has
total error at most `1/P`. -/
lemma exists_directed_centers (S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p)
    (P : ℝ) (hP : 0 < P) (hPge : ∀ p ∈ S, P ≤ (p : ℝ))
    (t0 : ℝ) (ht0 : 0 ≤ t0) (m' : ℕ) (hm' : 0 < m') :
    ∃ c : ℕ → ℕ,
      (∀ p ∈ S, |(c p : ℝ) - t0 * (p : ℝ) / (m' : ℝ)| ≤ 1) ∧
      |(∑ p ∈ S, (c p : ℝ) / (p : ℝ)) -
        (∑ p ∈ S, (t0 * (p : ℝ) / (m' : ℝ)) / (p : ℝ))| ≤ 1 / P := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro p hp
        simp at hp
      · simp only [Finset.sum_empty, sub_self, abs_zero]
        have : 0 < 1 / P := by positivity
        exact this.le
  | @insert p S hp ih =>
      have hposS : ∀ q ∈ S, 0 < q :=
        fun q hq => hpos q (Finset.mem_insert_of_mem hq)
      have hPgeS : ∀ q ∈ S, P ≤ (q : ℝ) :=
        fun q hq => hPge q (Finset.mem_insert_of_mem hq)
      obtain ⟨c, hcb, hsum⟩ := ih hposS hPgeS
      let xq : ℕ → ℝ := fun q => t0 * (q : ℝ) / (m' : ℝ)
      let E : ℝ := (∑ q ∈ S, (c q : ℝ) / (q : ℝ)) -
        (∑ q ∈ S, (xq q) / (q : ℝ))
      have hE : |E| ≤ 1 / P := by simpa [E, xq] using hsum
      have hpS : 0 < p := hpos p (Finset.mem_insert_self p S)
      have hPp : P ≤ (p : ℝ) := hPge p (Finset.mem_insert_self p S)
      let x : ℝ := xq p
      have hx_nonneg : 0 ≤ x := by
        dsimp [x, xq]
        have hm'R : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'
        positivity
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hpS
      let cnew : ℕ := if 0 ≤ E then ⌊x⌋₊ else ⌈x⌉₊
      let c' : ℕ → ℕ := Function.update c p cnew
      have hcenter : ∀ q ∈ insert p S, |(c' q : ℝ) - xq q| ≤ 1 := by
        intro q hq
        rcases Finset.mem_insert.mp hq with hqp_eq | hqS
        · subst q
          have hc'p : c' p = cnew := by simp [c']
          rw [hc'p]
          by_cases hE0 : 0 ≤ E
          · have hcnew : cnew = ⌊x⌋₊ := by simp [cnew, hE0]
            rw [hcnew]
            have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nonneg
            have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
            rw [abs_le]
            constructor <;> linarith
          · have hcnew : cnew = ⌈x⌉₊ := by simp [cnew, hE0]
            rw [hcnew]
            have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
            have hlt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
            rw [abs_le]
            constructor <;> linarith
        · have hqp : q ≠ p := fun h => hp (h ▸ hqS)
          have hc'q : c' q = c q := by
            dsimp [c']
            rw [Function.update_of_ne hqp]
          rw [hc'q]
          exact hcb q hqS
      have hsum_new : (∑ q ∈ insert p S, (c' q : ℝ) / (q : ℝ)) -
            (∑ q ∈ insert p S, (xq q) / (q : ℝ)) =
          E + ((cnew : ℝ) - x) / (p : ℝ) := by
        have hsum_c : (∑ q ∈ insert p S, (c' q : ℝ) / (q : ℝ)) =
            (cnew : ℝ) / (p : ℝ) + ∑ q ∈ S, (c q : ℝ) / (q : ℝ) := by
          rw [Finset.sum_insert hp]
          have hc'p : c' p = cnew := by simp [c']
          rw [hc'p]
          congr 1
          apply Finset.sum_congr rfl
          intro q hqS
          have hqp : q ≠ p := fun h => hp (h ▸ hqS)
          have hc'q : c' q = c q := by
            dsimp [c']
            rw [Function.update_of_ne hqp]
          rw [hc'q]
        have hsum_x : (∑ q ∈ insert p S, (xq q) / (q : ℝ)) =
            x / (p : ℝ) + ∑ q ∈ S, (xq q) / (q : ℝ) := by
          rw [Finset.sum_insert hp]
        rw [hsum_c, hsum_x]
        dsimp [E, x]
        ring
      have hbound : |E + ((cnew : ℝ) - x) / (p : ℝ)| ≤ 1 / P := by
        have hdiv_le : 1 / (p : ℝ) ≤ 1 / P :=
          one_div_le_one_div_of_le hP hPp
        have hEabs := abs_le.mp hE
        have hEupper : E ≤ 1 / P := hEabs.2
        have hElower : -(1 / P) ≤ E := hEabs.1
        by_cases hE0 : 0 ≤ E
        · have hcnew : cnew = ⌊x⌋₊ := by simp [cnew, hE0]
          rw [hcnew]
          have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_nonneg
          have hfloor_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
          have hnum_nonpos : (⌊x⌋₊ : ℝ) - x ≤ 0 := by linarith
          have hnum_gt : -1 < (⌊x⌋₊ : ℝ) - x := by linarith
          have hδ_le : ((⌊x⌋₊ : ℝ) - x) / (p : ℝ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hnum_nonpos hpR.le
          have hδ_gt : -(1 / (p : ℝ)) < ((⌊x⌋₊ : ℝ) - x) / (p : ℝ) := by
            have := div_lt_div_of_pos_right hnum_gt hpR
            simpa [neg_div] using this
          have hδ_ge : -(1 / P) ≤ ((⌊x⌋₊ : ℝ) - x) / (p : ℝ) := by
            have hneg : -(1 / P) ≤ -(1 / (p : ℝ)) := neg_le_neg hdiv_le
            linarith
          rw [abs_le]
          constructor <;> linarith
        · have hEneg : E < 0 := lt_of_not_ge hE0
          have hcnew : cnew = ⌈x⌉₊ := by simp [cnew, hE0]
          rw [hcnew]
          have hceil_le : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
          have hceil_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
          have hnum_nonneg : 0 ≤ (⌈x⌉₊ : ℝ) - x := by linarith
          have hnum_lt : (⌈x⌉₊ : ℝ) - x < 1 := by linarith
          have hδ_ge0 : 0 ≤ ((⌈x⌉₊ : ℝ) - x) / (p : ℝ) :=
            div_nonneg hnum_nonneg hpR.le
          have hδ_lt : ((⌈x⌉₊ : ℝ) - x) / (p : ℝ) < 1 / (p : ℝ) := by
            have := div_lt_div_of_pos_right hnum_lt hpR
            simpa using this
          rw [abs_le]
          constructor <;> linarith
      refine ⟨c', hcenter, ?_⟩
      rw [hsum_new]
      exact hbound

end

end P312III
