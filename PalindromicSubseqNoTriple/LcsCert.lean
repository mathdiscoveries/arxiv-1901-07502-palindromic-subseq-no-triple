/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# A table certificate for longest common subsequences

`lcs_table_cert`: a table `T` satisfying the Bellman inequalities of the longest common
subsequence recursion bounds the length of every common sublist of `x.drop i` and
`y.drop j` by `T i j`. Only Lean core is imported, so the inequalities of a concrete table
can be checked by kernel evaluation.

Generated and checked by AI systems.
-/

@[expose] public section

namespace PalindromicSubseqNoTriple

/-- A sublist `c :: u` of `l` picks some position `k` of `l` holding `c`, and `u` is a
sublist of what follows it. -/
theorem sublist_cons_exists_drop :
    ∀ {c : Bool} {u l : List Bool}, List.Sublist (c :: u) l →
      ∃ k, k < l.length ∧ l[k]? = some c ∧ List.Sublist u (l.drop (k + 1))
  | _, _, [], h => absurd h (by simp)
  | c, u, b :: l, h => by
    cases h with
    | cons _ h' =>
      obtain ⟨k, hk, hkc, hu⟩ := sublist_cons_exists_drop h'
      exact ⟨k + 1, by simp; omega, by simpa using hkc, by simpa using hu⟩
    | cons_cons _ h' => exact ⟨0, by simp, by simp, by simpa using h'⟩

/-- DP-table certificate: a table `T` satisfying the LCS Bellman inequalities bounds the
length of every common sublist of `x.drop i` and `y.drop j` by `T i j`. -/
theorem lcs_table_cert (x y : List Bool) (T : Nat → Nat → Nat)
    (h1 : ∀ i, i < x.length → ∀ j, j ≤ y.length → T (i + 1) j ≤ T i j)
    (h2 : ∀ i, i ≤ x.length → ∀ j, j < y.length → T i (j + 1) ≤ T i j)
    (h3 : ∀ i, i < x.length → ∀ j, j < y.length → x[i]? = y[j]? →
      T (i + 1) (j + 1) + 1 ≤ T i j) :
    ∀ (u : List Bool) (i j : Nat), i ≤ x.length → j ≤ y.length →
      List.Sublist u (x.drop i) → List.Sublist u (y.drop j) → u.length ≤ T i j := by
  have monoI : ∀ k i j, i + k ≤ x.length → j ≤ y.length → T (i + k) j ≤ T i j := by
    intro k
    induction k with
    | zero => intros; simp
    | succ k ih =>
      intro i j hik hj
      have := h1 (i + k) (by omega) j hj
      have := ih i j (by omega) hj
      rw [← Nat.add_assoc]; omega
  have monoJ : ∀ m i j, i ≤ x.length → j + m ≤ y.length → T i (j + m) ≤ T i j := by
    intro m
    induction m with
    | zero => intros; simp
    | succ m ih =>
      intro i j hi hjm
      have := h2 i hi (j + m) (by omega)
      have := ih i j hi (by omega)
      rw [← Nat.add_assoc]; omega
  intro u
  induction u with
  | nil => intros; simp
  | cons c u ih =>
    intro i j hi hj hx hy
    obtain ⟨k, hk, hkc, hu⟩ := sublist_cons_exists_drop hx
    obtain ⟨m, hm, hmc, hv⟩ := sublist_cons_exists_drop hy
    simp only [List.length_drop, List.getElem?_drop, List.drop_drop] at hk hm hkc hmc hu hv
    have hrec := ih (i + k + 1) (j + m + 1) (by omega) (by omega)
      (by rwa [show i + k + 1 = i + (k + 1) by omega])
      (by rwa [show j + m + 1 = j + (m + 1) by omega])
    have hstep := h3 (i + k) (by omega) (j + m) (by omega) (by rw [hkc, hmc])
    have a1 := monoI k i (j + m) (by omega) (by omega)
    have a2 := monoJ m i j hi (by omega)
    simp only [List.length_cons]
    omega

end PalindromicSubseqNoTriple
