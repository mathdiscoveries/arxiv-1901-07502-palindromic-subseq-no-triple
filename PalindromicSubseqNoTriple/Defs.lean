/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Field.Rat

/-!
# Definitions

Binary words as `List Bool` (`true` = 1, `false` = 0), the no-three-in-a-row condition,
Müllner–Ryzhikov Conjecture 15, and the word `w₃₆ = (110)^5 (100) (110) (100)^5`.
`Challenge.lean` restates these definitions character for character; the kernel-`Expr`
comparator checks that they agree.

Generated and checked by AI systems.
-/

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

end PalindromicSubseqNoTriple
