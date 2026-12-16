/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromicSubseqNoTriple
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Sanity theorems for the Challenge statements

Named theorems only, every proof complete and kernel-checked:
* `NoThreeConsec`: ground truth on short words (affirmative) and planted mutants with a
  run of three equal letters (negative);
* `w36`: its first letters and its length, checked by evaluation;
* `Conjecture`: the threshold `(3/4)(36 - 2) = 51/2` exceeds the attained maximum `25`,
  no palindromic subsequence of `w36` has length `26`, and the weaker constant `2/3` is
  met on `w36`, so the refutation depends on the constant `3/4`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace PalindromicSubseqNoTriple

theorem noThreeConsec_nil : NoThreeConsec [] := trivial

theorem noThreeConsec_110100 : NoThreeConsec [true, true, false, true, false, false] :=
  nt_sound _ (by decide)

theorem not_noThreeConsec_000 : ¬ NoThreeConsec [false, false, false] :=
  fun h => h.1 ⟨rfl, rfl⟩

theorem not_noThreeConsec_0111 : ¬ NoThreeConsec [false, true, true, true] :=
  fun h => h.2.1 ⟨rfl, rfl⟩

theorem w36_prefix : w36.take 6 = [true, true, false, true, true, false] := by decide

theorem w36_length : w36.length = 36 := by decide

theorem noThreeConsec_w36 : NoThreeConsec w36 := w36_counterexample.2.1

theorem conjecture_threshold_w36 : (3 / 4 : ℚ) * ((w36.length : ℚ) - 2) = 51 / 2 := by
  rw [w36_length]; norm_num

theorem not_exists_palindromic_sublist_w36_26 :
    ¬ ∃ s : List Bool, List.Sublist s w36 ∧ s.reverse = s ∧ s.length = 26 := by
  rintro ⟨s, hs, hpal, hlen⟩
  have := w36_counterexample.2.2 s hs hpal
  omega

theorem two_thirds_bound_w36 :
    ∃ s : List Bool, List.Sublist s w36 ∧ s.reverse = s ∧
      (2 / 3 : ℚ) * ((w36.length : ℚ) - 2) ≤ (s.length : ℚ) := by
  obtain ⟨s, hs, hpal, hlen⟩ := exists_palindromic_sublist_w36
  refine ⟨s, hs, hpal, ?_⟩
  rw [w36_length, hlen]; norm_num

end PalindromicSubseqNoTriple
