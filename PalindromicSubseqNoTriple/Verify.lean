/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PalindromicSubseqNoTriple

/-!
# PalindromicSubseqNoTriple Verification Entrypoint

Reports the axiom footprints of the 4 compared theorems and 6 supporting lemmas
explicitly listed below in `PalindromicSubseqNoTriple`, in module dependency
order (excluding equation lemmas generated for `NoThreeConsec` and the separate
`Sanity` checks). Each footprint must lie within `{propext, Classical.choice,
Quot.sound}`; no `sorryAx`, no `native_decide` and no new axioms are permitted.

Generated and checked by AI systems.
-/

#print axioms PalindromicSubseqNoTriple.sublist_cons_exists_drop
#print axioms PalindromicSubseqNoTriple.lcs_table_cert
#print axioms PalindromicSubseqNoTriple.nt_sound
#print axioms PalindromicSubseqNoTriple.cxR_eq
#print axioms PalindromicSubseqNoTriple.w36_eq
#print axioms PalindromicSubseqNoTriple.cx_common_sublist_le
#print axioms PalindromicSubseqNoTriple.w36_counterexample
#print axioms PalindromicSubseqNoTriple.exists_palindromic_sublist_w36
#print axioms PalindromicSubseqNoTriple.not_conjecture_nat
#print axioms PalindromicSubseqNoTriple.not_conjecture
