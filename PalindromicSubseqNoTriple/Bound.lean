/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromicSubseqNoTriple.Defs
public import PalindromicSubseqNoTriple.LcsCert

/-!
# The palindromic-subsequence bound for `w₃₆`

Every palindromic subsequence `s` of `w₃₆` is a common subsequence of `w₃₆` and its
reversal (`s = s.reverse <+ w₃₆.reverse`). The longest-common-subsequence table `cxTbl`
below, checked by kernel evaluation (`decide +kernel`) against the Bellman inequalities of
`lcs_table_cert`, bounds every such common subsequence by `cxTbl[0][0] = 25`. An explicit
palindromic subsequence of length `25` shows the bound is attained. Since
`4 * 25 = 100 < 102 = 3 * (36 - 2)`, `w₃₆` refutes the natural-number form of Conjecture 15.

Generated and checked by AI systems.
-/

@[expose] public section

namespace PalindromicSubseqNoTriple

/-- Boolean checker mirroring `NoThreeConsec`. -/
def nt : List Bool → Bool
  | a :: b :: c :: rest => !(a == b && b == c) && nt (b :: c :: rest)
  | _ => true

theorem nt_sound : ∀ w : List Bool, nt w = true → NoThreeConsec w
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], _ => trivial
  | a :: b :: c :: rest, h => by
    simp only [nt, Bool.and_eq_true] at h
    refine ⟨?_, nt_sound (b :: c :: rest) h.2⟩
    have h1 := h.1
    revert h1
    cases a <;> cases b <;> cases c <;> decide

/-- `w₃₆` written out letter by letter. -/
def cxW : List Bool :=
  [true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, false, true, true, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false]

/-- `cxW.reverse`, written out. -/
def cxR : List Bool :=
  [false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, true, true, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true]

theorem cxR_eq : cxW.reverse = cxR := by decide

/-- `cxTbl[i][j] = LCS(cxW.drop i, cxR.drop j)`. -/
def cxTbl : List (List Nat) :=
  [[25, 25, 25, 24, 24, 24, 23, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [25, 25, 25, 24, 24, 24, 23, 23, 23, 22, 22, 22, 21, 21, 21, 20, 19, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [25, 25, 24, 24, 24, 23, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 19, 18, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [24, 24, 24, 23, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 20, 19, 19, 18, 17, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [24, 24, 24, 23, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 20, 19, 18, 18, 17, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [24, 24, 23, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 20, 19, 19, 18, 17, 17, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [23, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 20, 19, 19, 19, 18, 18, 17, 16, 16, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [23, 23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 20, 19, 19, 19, 18, 17, 17, 16, 16, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [23, 23, 22, 22, 22, 21, 21, 21, 20, 20, 20, 19, 19, 19, 18, 18, 17, 16, 16, 16, 15, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [22, 22, 22, 21, 21, 21, 20, 20, 20, 19, 19, 19, 18, 18, 18, 17, 17, 16, 15, 15, 15, 14, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [22, 22, 22, 21, 21, 21, 20, 20, 20, 19, 18, 18, 18, 18, 18, 17, 16, 16, 15, 15, 15, 14, 13, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [22, 22, 21, 21, 21, 20, 20, 20, 19, 19, 18, 17, 17, 17, 17, 17, 16, 15, 15, 15, 14, 14, 13, 12, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [21, 21, 21, 20, 20, 20, 19, 19, 19, 18, 18, 17, 16, 16, 16, 16, 16, 15, 14, 14, 14, 13, 13, 12, 11, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [21, 21, 21, 20, 20, 20, 19, 19, 19, 18, 18, 17, 16, 16, 16, 15, 15, 15, 14, 14, 14, 13, 13, 12, 11, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [21, 21, 20, 20, 20, 19, 19, 19, 18, 18, 18, 17, 16, 16, 15, 15, 14, 14, 14, 14, 13, 13, 12, 12, 11, 10, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [20, 20, 20, 19, 19, 19, 18, 18, 18, 17, 17, 17, 16, 15, 15, 14, 14, 14, 13, 13, 13, 12, 12, 12, 11, 10, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [20, 19, 19, 19, 18, 18, 18, 17, 17, 17, 16, 16, 16, 15, 14, 14, 13, 13, 13, 13, 12, 12, 11, 11, 11, 10, 9, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [19, 19, 18, 18, 18, 17, 17, 17, 16, 16, 16, 15, 15, 15, 14, 14, 13, 12, 12, 12, 12, 12, 11, 11, 11, 10, 9, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [18, 18, 18, 17, 17, 17, 16, 16, 16, 15, 15, 15, 14, 14, 14, 13, 13, 12, 11, 11, 11, 11, 11, 10, 10, 10, 9, 8, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [17, 17, 17, 17, 17, 17, 16, 16, 16, 15, 15, 15, 14, 14, 14, 13, 13, 12, 11, 11, 11, 10, 10, 10, 9, 9, 9, 8, 8, 7, 6, 5, 4, 3, 2, 1, 0],
   [16, 16, 16, 16, 16, 16, 16, 16, 15, 15, 15, 14, 14, 14, 13, 13, 12, 12, 11, 11, 10, 10, 9, 9, 9, 8, 8, 8, 7, 7, 6, 5, 4, 3, 2, 1, 0],
   [15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 13, 13, 13, 12, 12, 12, 11, 10, 10, 9, 9, 9, 8, 8, 8, 7, 7, 7, 6, 5, 4, 3, 2, 1, 0],
   [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 12, 12, 11, 11, 11, 10, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 4, 3, 2, 1, 0],
   [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 12, 12, 12, 12, 11, 11, 10, 10, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 4, 3, 2, 1, 0],
   [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 10, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 4, 3, 2, 1, 0],
   [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 9, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 3, 2, 1, 0],
   [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 9, 9, 9, 9, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 3, 2, 1, 0],
   [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 4, 3, 2, 1, 0],
   [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 1, 0],
   [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 1, 0],
   [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 1, 0],
   [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 0],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 0],
   [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 0],
   [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 0, 0, 0],
   [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def cxT (i j : Nat) : Nat := (cxTbl.getD i []).getD j 0

theorem w36_eq : w36 = cxW := by decide

/-- Every common sublist of `cxW` and `cxR` has length at most `25`. -/
theorem cx_common_sublist_le (u : List Bool) (hx : List.Sublist u cxW)
    (hy : List.Sublist u cxR) : u.length ≤ 25 := by
  have := lcs_table_cert cxW cxR cxT (by decide +kernel) (by decide +kernel)
    (by decide +kernel) u 0 0 (by simp) (by simp) (by simpa using hx) (by simpa using hy)
  have h0 : cxT 0 0 = 25 := by decide
  omega

/-- The witness: `w₃₆` has length `36`, no three consecutive equal letters, and every
palindromic subsequence of it has length at most `25 < 25.5 = (3/4)(36 - 2)`. -/
theorem w36_counterexample :
    w36.length = 36 ∧ NoThreeConsec w36 ∧
      ∀ s : List Bool, List.Sublist s w36 → s.reverse = s → s.length ≤ 25 := by
  rw [w36_eq]
  refine ⟨rfl, nt_sound cxW (by decide), fun s hs hpal => ?_⟩
  have hsR : List.Sublist s cxR := by
    have := hs.reverse
    rwa [hpal, cxR_eq] at this
  exact cx_common_sublist_le s hs hsR

/-- A palindromic subsequence of `w₃₆` of length `25`. -/
def lps25 : List Bool :=
  [false, false, true, false, false, true, false, true, false, false, true, false, false,
    false, true, false, false, true, false, true, false, false, true, false, false]

/-- The bound `25` is attained: the longest palindromic subsequence of `w₃₆` has length
exactly `25`. -/
theorem exists_palindromic_sublist_w36 :
    ∃ s : List Bool, List.Sublist s w36 ∧ s.reverse = s ∧ s.length = 25 := by
  refine ⟨lps25, ?_, by decide, rfl⟩
  rw [w36_eq]
  exact List.isSublist_iff_sublist.mp (by decide)

/-- The refutation in natural-number form `4 |s| ≥ 3 (n - 2)` for `n ≥ 2`. -/
theorem not_conjecture_nat :
    ¬ ∀ w : List Bool, 2 ≤ w.length → NoThreeConsec w →
      ∃ s : List Bool, List.Sublist s w ∧ s.reverse = s ∧
        3 * (w.length - 2) ≤ 4 * s.length := by
  intro h
  obtain ⟨hlen, hno3, hbound⟩ := w36_counterexample
  obtain ⟨s, hs, hpal, hle⟩ := h w36 (by omega) hno3
  have := hbound s hs hpal
  omega

end PalindromicSubseqNoTriple
