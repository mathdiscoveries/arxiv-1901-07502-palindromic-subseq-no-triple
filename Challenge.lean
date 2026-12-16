/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.Order.Field.Rat

/-! # Palomar Challenge: Müllner–Ryzhikov Conjecture 15 fails at length 36 -/
@[expose] public section
namespace PalindromicSubseqNoTriple

/-- A binary word (`true` = 1, `false` = 0) has no three consecutive equal letters. -/
def NoThreeConsec : List Bool → Prop
  | a :: b :: c :: rest => ¬ (a = b ∧ b = c) ∧ NoThreeConsec (b :: c :: rest)
  | _ => True

/-- Müllner–Ryzhikov, Conjecture 15 of arXiv:1901.07502v1 (also in LATA 2019): every
binary word `w` of length `n` with no three consecutive equal letters has a palindromic
subsequence `s` (`List.Sublist s w`, `s.reverse = s`) of length at least `(3/4)(n - 2)`. -/
def Conjecture : Prop :=
  ∀ w : List Bool, NoThreeConsec w →
    ∃ s : List Bool, List.Sublist s w ∧ s.reverse = s ∧
      (3 / 4 : ℚ) * ((w.length : ℚ) - 2) ≤ (s.length : ℚ)

/-- The word `w₃₆ = (110)^5 (100) (110) (100)^5`. -/
def w36 : List Bool :=
  (List.replicate 5 [true, true, false]).flatten ++ [true, false, false] ++
    [true, true, false] ++ (List.replicate 5 [true, false, false]).flatten

/-- **Main theorem.** Conjecture 15 is false. -/
theorem not_conjecture : ¬ Conjecture := by
  sorry

/-- The refutation in natural-number form `4 |s| ≥ 3 (n - 2)` for `n ≥ 2`. -/
theorem not_conjecture_nat :
    ¬ ∀ w : List Bool, 2 ≤ w.length → NoThreeConsec w →
      ∃ s : List Bool, List.Sublist s w ∧ s.reverse = s ∧
        3 * (w.length - 2) ≤ 4 * s.length := by
  sorry

/-- The witness: `w₃₆` has length `36`, no three consecutive equal letters, and every
palindromic subsequence of it has length at most `25 < 25.5 = (3/4)(36 - 2)`. -/
theorem w36_counterexample :
    w36.length = 36 ∧ NoThreeConsec w36 ∧
      ∀ s : List Bool, List.Sublist s w36 → s.reverse = s → s.length ≤ 25 := by
  sorry

/-- The bound `25` is attained: the longest palindromic subsequence of `w₃₆` has length
exactly `25`. -/
theorem exists_palindromic_sublist_w36 :
    ∃ s : List Bool, List.Sublist s w36 ∧ s.reverse = s ∧ s.length = 25 := by
  sorry

end PalindromicSubseqNoTriple
