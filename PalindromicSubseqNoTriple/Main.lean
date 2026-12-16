/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromicSubseqNoTriple.Bound
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Müllner–Ryzhikov Conjecture 15 is false

Conjecture 15 of Müllner and Ryzhikov (arXiv:1901.07502v1; also in LATA 2019)
asks that every binary word of length `n` with no three consecutive equal letters have a
palindromic subsequence of length at least `(3/4)(n - 2)`. The word
`w₃₆ = (110)^5 (100) (110) (100)^5` has length `36` and no three consecutive equal letters,
but its longest palindromic subsequence has length `25 < 25.5 = (3/4)(36 - 2)`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace PalindromicSubseqNoTriple

/-- **Main theorem.** Conjecture 15 is false. -/
theorem not_conjecture : ¬ Conjecture := by
  intro h
  obtain ⟨hlen, hno3, hbound⟩ := w36_counterexample
  obtain ⟨s, hs, hpal, hle⟩ := h w36 hno3
  have h25 : (s.length : ℚ) ≤ 25 := by exact_mod_cast hbound s hs hpal
  rw [hlen] at hle
  norm_num at hle
  linarith

end PalindromicSubseqNoTriple
