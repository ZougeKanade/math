module

public import P312II.Oscillatory
public import P312II.SubsetAverage

@[expose] public section

open scoped BigOperators Classical

namespace P312II

noncomputable section

def sampleJ (x : ℝ) : ℕ := ⌈100 * x⌉₊

def sampleD (x : ℝ) (T : ℕ) : ℕ := 8 * sampleJ x * T

def sampleM (T : ℕ) (g : ℝ) : ℕ := ⌈(T : ℝ) / (128 * g)⌉₊

def sampleB (T m : ℕ) (S : Finset ℕ) (p : ℕ) : ℕ :=
  ⌊(p : ℝ) * (1 / (2 * (T : ℝ)) + (if p ∈ S then 1 / (2 * (m : ℝ)) else 0))⌋₊

def sampleH0 (x : ℝ) (T : ℕ) (p : ℕ) : ℕ := p / sampleD x T

def sampleH1 (m : ℕ) (p : ℕ) : ℕ := p / (8 * m)

lemma sampleB_div_le {T m : ℕ} {S : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    (sampleB T m S p : ℝ) / p ≤
      1 / (2 * (T : ℝ)) + (if p ∈ S then 1 / (2 * (m : ℝ)) else 0) := by
  rw [sampleB, div_le_iff₀ (by exact_mod_cast hp)]
  have h := Nat.floor_le (show 0 ≤ (p : ℝ) * (1 / (2 * (T : ℝ)) +
      (if p ∈ S then 1 / (2 * (m : ℝ)) else 0)) by positivity)
  simpa [mul_comm] using h

lemma sampleB_lt_div_add {T m : ℕ} {S : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    1 / (2 * (T : ℝ)) + (if p ∈ S then 1 / (2 * (m : ℝ)) else 0) <
      (sampleB T m S p : ℝ) / p + 1 / p := by
  let a : ℝ := 1 / (2 * (T : ℝ)) + (if p ∈ S then 1 / (2 * (m : ℝ)) else 0)
  have h := Nat.lt_floor_add_one ((p : ℝ) * a)
  have hdiv : (p : ℝ) * a / (p : ℝ) <
      (((sampleB T m S p : ℕ) : ℝ) + 1) / (p : ℝ) := by
    apply div_lt_div_of_pos_right _ (by exact_mod_cast hp)
    simpa [sampleB, a] using h
  have ha : (p : ℝ) * a / (p : ℝ) = a := by field_simp
  have hr : (((sampleB T m S p : ℕ) : ℝ) + 1) / (p : ℝ) =
      (sampleB T m S p : ℝ) / p + 1 / p := by ring
  rw [ha, hr] at hdiv
  exact hdiv

end

end P312II