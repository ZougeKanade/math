module

public import P312II.ShrinkAux
public import Mathlib.Data.ZMod.Basic

@[expose] public section
open scoped BigOperators Classical
namespace P312II
noncomputable section

lemma two_dvd_sub_of_zmod_eq {a b : ℕ} (hb : b ≤ a)
    (h : (a : ZMod 2) = (b : ZMod 2)) : (2 : ℕ) ∣ a - b := by
  have hm : a % 2 = b % 2 := (ZMod.natCast_eq_natCast_iff' a b 2).mp h
  omega

end
end P312II
