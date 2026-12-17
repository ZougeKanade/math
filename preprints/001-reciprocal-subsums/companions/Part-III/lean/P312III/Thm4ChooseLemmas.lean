import P312III.Defs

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

lemma choose_mul_choose_le_choose {Q j s : ℕ} (hs : s ≤ j) :
    Nat.choose Q s * Nat.choose j s ≤ Nat.choose (Q + j) j := by
  have hsum := Nat.add_choose_eq Q j j
  have hmem : (s, j - s) ∈ Finset.antidiagonal j := by
    rw [Finset.mem_antidiagonal]; omega
  have hsingle : Nat.choose Q s * Nat.choose j (j - s) ≤
      ∑ ij ∈ Finset.antidiagonal j, Nat.choose Q ij.1 * Nat.choose j ij.2 :=
    Finset.single_le_sum
      (f := fun ij : ℕ × ℕ => Nat.choose Q ij.1 * Nat.choose j ij.2)
      (fun _ _ => Nat.zero_le _) hmem
  have hsym : Nat.choose j (j - s) = Nat.choose j s := by
    have h := Nat.choose_symm (show s ≤ j by omega)
    exact h
  rw [hsym] at hsingle
  simpa [hsum] using hsingle

lemma weight_mul_choose_le {N l j s : ℕ} (hs : s ≤ j) (hjl : j ≤ l) (hlN : l + j ≤ N) :
    Nat.choose (l + s) l * Nat.choose l s * Nat.choose (l - s) (l - j) *
      Nat.choose N (l + s) ≤
    Nat.choose N (l - j) * (Nat.choose (N - l + j) j) ^ 2 := by
  -- abbreviations
  set Q : ℕ := N - l
  set A : ℕ := Nat.choose N l
  set B : ℕ := Nat.choose l j
  set J : ℕ := Nat.choose (N - l + j) j
  have hQj : N - l + j = Q + j := by omega
  have hJeq : J = Nat.choose (Q + j) j := by dsimp [J]
  -- identity 1
  have h1 : Nat.choose N (l + s) * Nat.choose (l + s) l = A * Nat.choose Q s := by
    have h := Nat.choose_mul (n := N) (k := l + s) (s := l) (by omega : l ≤ l + s)
    have hsub : l + s - l = s := by omega
    have hsubN : N - l = Q := by omega
    rw [hsub, hsubN] at h
    simpa [A] using h
  -- identity 2
  have h2 : Nat.choose l s * Nat.choose (l - s) (l - j) = B * Nat.choose j s := by
    have h := Nat.choose_mul (n := l) (k := l - s) (s := l - j)
      (by omega : l - j ≤ l - s)
    have h1a : l - (l - j) = j := by omega
    have h1b : (l - s) - (l - j) = j - s := by omega
    have hsym_ls : Nat.choose l (l - s) = Nat.choose l s := by
      exact Nat.choose_symm (show s ≤ l by omega)
    have hsym_lj : Nat.choose l (l - j) = Nat.choose l j := by
      exact Nat.choose_symm hjl
    have hsym_js : Nat.choose j (j - s) = Nat.choose j s := by
      exact Nat.choose_symm (show s ≤ j by omega)
    rw [h1a, h1b, hsym_ls, hsym_lj, hsym_js] at h
    simpa [B] using h
  -- identity 3
  have h3 : Nat.choose N (l - j) * J = A * B := by
    have ha := Nat.choose_mul (n := N) (k := l) (s := j) hjl
    -- ha : N.choose l * l.choose j = N.choose j * (N-j).choose(l-j)
    have hb := Nat.choose_mul (n := N) (k := N - (l - j)) (s := j)
      (by omega : j ≤ N - (l - j))
    have hkN : N - (l - j) = Q + j := by omega
    have hsub : Q + j - j = Q := by omega
    have hsymN : Nat.choose N (N - (l - j)) = Nat.choose N (l - j) :=
      Nat.choose_symm (show l - j ≤ N by omega)
    have hsymN' : Nat.choose N (Q + j) = Nat.choose N (l - j) := by
      rw [← hkN]
      exact hsymN
    have hsymQ : Nat.choose (N - j) Q = Nat.choose (N - j) (l - j) := by
      have hh := Nat.choose_symm (show Q ≤ N - j by omega)
      have hsub2 : N - j - Q = l - j := by omega
      rw [hsub2] at hh
      exact hh.symm
    rw [hkN, hsub, hsymN', hsymQ] at hb
    -- hb : N.choose(l-j) * (Q+j).choose j = N.choose j * (N-j).choose(l-j)
    rw [hJeq]
    calc Nat.choose N (l - j) * Nat.choose (Q + j) j
        = Nat.choose N j * Nat.choose (N - j) (l - j) := hb
      _ = A * B := ha.symm
  -- lower Vandermonde bound
  have hv := choose_mul_choose_le_choose (Q := Q) (j := j) (s := s) hs
  have hABnn : 0 ≤ A * B := Nat.zero_le _
  have hmul := Nat.mul_le_mul_left (A * B) hv
  -- rewrite left and right
  have hL : Nat.choose (l + s) l * Nat.choose l s * Nat.choose (l - s) (l - j) *
      Nat.choose N (l + s) = A * B * (Nat.choose Q s * Nat.choose j s) := by
    calc Nat.choose (l + s) l * Nat.choose l s * Nat.choose (l - s) (l - j) *
          Nat.choose N (l + s)
        = (Nat.choose N (l + s) * Nat.choose (l + s) l) *
            (Nat.choose l s * Nat.choose (l - s) (l - j)) := by ring
      _ = (A * Nat.choose Q s) * (B * Nat.choose j s) := by rw [h1, h2]
      _ = A * B * (Nat.choose Q s * Nat.choose j s) := by ring
  have hR : Nat.choose N (l - j) * J ^ 2 = A * B * J := by
    calc Nat.choose N (l - j) * J ^ 2
        = (Nat.choose N (l - j) * J) * J := by ring
      _ = (A * B) * J := by rw [h3]
      _ = A * B * J := by ring
  rw [hL, hR]
  exact hmul

end

end P312III
