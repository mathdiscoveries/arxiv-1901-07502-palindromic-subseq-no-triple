/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromicSubseqNoTriple.Defs
public import PalindromicSubseqNoTriple.LcsCert
public import PalindromicSubseqNoTriple.Bound
public import PalindromicSubseqNoTriple.Main

/-!
# Palindromic subsequences of binary words with no three consecutive equal letters

Root module of the library. The word `w₃₆ = (110)^5 (100) (110) (100)^5` has no three
consecutive equal letters and longest palindromic subsequence of length exactly `25`,
which is below `(3/4)(36 - 2) = 25.5`; so Müllner–Ryzhikov Conjecture 15 is false
(`PalindromicSubseqNoTriple.not_conjecture`).

Generated and checked by AI systems.
-/
