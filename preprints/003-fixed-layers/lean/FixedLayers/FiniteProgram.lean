module

public import FixedLayers.GridDual
public import FixedLayers.BernsteinGrid
public import FixedLayers.Posterior

/-! # A finite coordinate presentation with rational matrix entries

Variables are real. The only dependence on the level is in the choice
of visible rows. Coincident projections have integral multiplicities.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace FixedLayers.Program

abbrev Atom (K n : ℕ) := Σ m : ↥(Icc 1 K), ↥(gridPoints m.val n)

instance atomFintype (K n : ℕ) : Fintype (Atom K n) := by
  unfold Atom
  infer_instance

variable {K n r m : ℕ}

def read (v : Atom K n → ℝ) : GridWeights := fun m k =>
  if hm : m ∈ Icc 1 K then
    if hk : k ∈ gridPoints m n then v ⟨⟨m,hm⟩,⟨k,hk⟩⟩ else 0
  else 0

def pack (K n : ℕ) (z : GridWeights) (i : Atom K n) : ℝ := z i.1.val i.2.val

theorem read_pack (z : GridWeights) (hm : m ∈ Icc 1 K) {k : Counts m}
    (hk : k ∈ gridPoints m n) : read (pack K n z) m k = z m k := by
  simp [read,hm,hk,pack]

def coefficient (y : Vec r) (x : Vec m) : ℚ :=
  ∑ e : Fin r ↪ Fin m, if x ∘ e = y then 1 else 0

/-- Every equality, cutoff comparison and matrix entry at a lattice point
can be evaluated in the count coordinates. Only visibility needs a
comparison with the given real level. -/
theorem point_injective (hn : 0 < n) : Function.Injective (point (m := m) n) := by
  intro a b h
  funext i
  have he : (a i : ℝ) / n = (b i : ℝ) / n := congrFun h i
  have hn' : (n : ℝ) ≠ 0 := by positivity
  exact_mod_cast (div_left_inj₀ hn').mp he

theorem coefficient_counts (hn : 0 < n) (y : Counts r) (k : Counts m) :
    coefficient (point n y) (point n k) =
      ∑ e : Fin r ↪ Fin m, if k ∘ e = y then (1 : ℚ) else 0 := by
  apply sum_congr rfl
  intro e _
  change (if point n (k ∘ e) = point n y then (1 : ℚ) else 0) = _
  simp only [(point_injective hn).eq_iff]

theorem support_compare (k : Counts m) (i : Fin m) (η : ℚ) :
    point n k i < (η : ℝ) ↔ (k i : ℚ) / n < η := by
  rw [point_rat]
  norm_cast

theorem visibility_compare (hn : 0 < n) (y : Counts r) (θ : ℝ) :
    (∑ i, point n y i) < θ ↔ ((∑ i, y i : ℕ) : ℝ) < θ * n := by
  simp only [point, ← sum_div, Nat.cast_sum, div_lt_iff₀ (by positivity : (0:ℝ) < n)]

/-- At a fixed denominator even an irrational level needs just one integer.
The open visibility condition fixes the rounding direction at a grid line. -/
def rounded (n : ℕ) (θ : ℝ) : ℚ := (⌈θ * n⌉₊ : ℚ) / n

theorem visible_round (hn : 0 < n) (θ : ℝ) :
    visiblePoints r n θ = visiblePoints r n (rounded n θ) := by
  ext x
  simp only [visiblePoints,mem_filter]
  by_cases hx : x ∈ projectedPoints r n
  · obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    simp only [hx,true_and,visibility_compare hn,rounded,Rat.cast_div,Rat.cast_natCast,
      div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
    rw [← Nat.lt_ceil, Nat.cast_lt]
  · simp [hx]

theorem gridData_round (hn : 0 < n) (η C θ δ : ℝ) (z : GridWeights) :
    GridData K n η C θ δ z ↔ GridData K n η C (rounded n θ) δ z := by
  simp only [GridData,gridRow_dual_iff,visible_round hn θ]

def form (z : GridWeights) (n K : ℕ) (y : Vec r) : ℝ :=
  ∑ j ∈ range K, ∑ k ∈ gridPoints (j+1) n,
    z (j+1) k * (coefficient y (point n k) : ℝ)

theorem form_eq (z : GridWeights) (y : Vec r) :
    form z n K y = projectedMass K n z y := by
  simp [form, coefficient, projectedMass, gridRow, projects, atomTest, Rat.cast_sum, apply_ite (fun a : ℚ => (a : ℝ))]

def budget (K n r : ℕ) (θ : ℝ) (z : GridWeights) : Prop :=
  ∃ u : ↥(visiblePoints r n θ) → ℝ,
    (∑ y, u y) ≤ ((1 / (n : ℚ) : ℚ) : ℝ) ∧
    ∀ y, -u y ≤ form z n K y.val ∧ form z n K y.val ≤ u y

theorem budget_iff (θ : ℝ) (z : GridWeights) :
    budget K n r θ z ↔ LinearBudget K n r θ (1/(n : ℝ)) z := by
  simp only [budget, LinearBudget, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, form_eq]
  constructor
  · rintro ⟨u,hu,h⟩
    let v : Vec r → ℝ := fun y => if hy : y ∈ visiblePoints r n θ then u ⟨y,hy⟩ else 0
    refine ⟨v, ?_, fun y hy => by simpa [v,hy] using h ⟨y,hy⟩⟩
    rw [← sum_attach]
    simpa [v] using hu
  · rintro ⟨u,hu,h⟩
    refine ⟨fun y => u y.val, ?_, fun y => h y y.property⟩
    rw [← sum_attach] at hu
    exact hu

def mass (n : ℕ) (k : Counts m) : ℚ :=
  n / ((m.factorial : ℚ) * ∏ i, (k i : ℚ))

/-- All uses of read are coordinate lookups. The program has one signed
variable per atom and one auxiliary variable per visible point and row. -/
def feasible (K n : ℕ) (η C : ℚ) (θ : ℝ) : Prop :=
  ∃ v : Atom K n → ℝ,
    read v 1 (fun _ => n) = -1 ∧
    (∀ m, 1 ≤ m → m ≤ K → ∀ k ∈ gridPoints m n,
      (-(mass n k : ℝ) ≤ read v m k ∧ read v m k ≤ ((C * mass n k : ℚ) : ℝ)) ∧
      ((∃ i, point n k i < η) → read v m k = 0) ∧
      (∀ σ : Equiv.Perm (Fin m), read v m (k ∘ σ) = read v m k)) ∧
    ∀ r < K, budget K n r θ (read v)

theorem read_data_iff (η C : ℚ) (θ : ℝ) :
    feasible K n η C θ ↔
      ∃ v : Atom K n → ℝ, GridData K n η C θ (1/(n : ℝ)) (read v) := by
  simp only [feasible, GridData, budget_iff, linearBudget_iff, Rat.cast_mul, mass, gridMass_rat]

theorem feasible_round (hn : 0 < n) (η C : ℚ) (θ : ℝ) :
    feasible K n η C θ ↔ feasible K n η C (rounded n θ) := by
  rw [read_data_iff,read_data_iff]
  exact exists_congr fun z => gridData_round hn _ _ θ _ (read z)

theorem feasible_iff (hK : 0 < K) (hn : 0 < n) (η C : ℚ) (θ : ℝ) :
    feasible K n η C θ ↔ ∃ z, GridData K n η C θ (1/(n : ℝ)) z := by
  rw [read_data_iff]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨_,hv⟩
  rintro ⟨z,h₁,h₂,h₃⟩
  refine ⟨pack K n z, ?_, ?_, ?_⟩
  · have hk : (fun _ : Fin 1 => n) ∈ gridPoints 1 n := by rw [Reconstruction.grid_one hn]; simp
    rw [read_pack z (mem_Icc.mpr ⟨le_rfl,hK⟩) hk]
    exact h₁
  · intro m hm hmK k hk
    have ha := mem_Icc.mpr ⟨hm,hmK⟩
    rw [read_pack _ ha hk]
    obtain ⟨hb,hc,hs⟩ := h₂ m hm hmK k hk
    exact ⟨hb,hc,fun σ => (read_pack z ha (Sampling.perm_mem_grid σ hk)).trans (hs σ)⟩
  · intro r hr f hf
    have he : gridRow K n (read (pack K n z)) f = gridRow K n z f := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro k hk
      have hm : j+1 ∈ Icc 1 K := mem_Icc.mpr ⟨by omega,mem_range.mp hj⟩
      rw [read_pack z hm hk]
    rw [he]
    exact h₃ r hr f hf

/-- The same rational support and bound must work on an unbounded sequence
of denominators. The level itself may be irrational. -/
theorem grid_iff_programs (hK : 0 < K) (θ : ℝ) :
    Grid K θ ↔ θ ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ η C : ℚ, 0 < η ∧ 0 < C ∧
      ∃ᶠ n : ℕ in Filter.atTop, 0 < n ∧ feasible K n η C θ := by
  constructor
  · rintro ⟨ht,η,C,hη,hC,h⟩
    exact ⟨ht,η,C,hη,hC,h.mono fun _ hn =>
      ⟨hn.1,(feasible_iff hK hn.1 η C θ).mpr hn.2⟩⟩
  · rintro ⟨ht,η,C,hη,hC,h⟩
    exact ⟨ht,η,C,hη,hC,h.mono fun _ hn =>
      ⟨hn.1,(feasible_iff hK hn.1 η C θ).mp hn.2⟩⟩

end FixedLayers.Program
