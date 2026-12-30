# Disproof of the (3/4)(n - 2) palindromic-subsequence bound for binary words without 000 or 111

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/arxiv-1901-07502-palindromic-subseq-no-triple
- **License:** Apache-2.0

## Statement

Müllner and Ryzhikov (arXiv:1901.07502v1, Conjecture 15; also in LATA 2019) conjectured:

> Every binary word of length $n$ without three consecutive equal letters has a palindromic subsequence of length at least $\frac{3}{4}(n - 2)$.

This package proves the conjecture false. The word

`w36 = (110)^5 (100) (110) (100)^5`

has length 36 and no three consecutive equal letters, and its longest palindromic subsequence has length exactly 25, while `(3/4)(36 - 2) = 25.5`.

Compared theorems (4 of 4 proved, `Challenge.lean` / `Solution.lean` / `comparator.json`):

| Theorem | Content |
| --- | --- |
| `not_conjecture` | `¬ Conjecture`, with the bound compared exactly over `ℚ` |
| `not_conjecture_nat` | the cleared natural-number form `3 (n - 2) ≤ 4 · s.length` for `n ≥ 2` also fails |
| `w36_counterexample` | `w36` has length 36, no three consecutive equal letters, and every palindromic subsequence has length at most 25 |
| `exists_palindromic_sublist_w36` | `w36` has a palindromic subsequence of length exactly 25 |

## Method

A palindromic subsequence `s` of `w` is also a subsequence of `w.reverse`, so its length is at most the longest common subsequence of `w` and `w.reverse`. `PalindromicSubseqNoTriple/LcsCert.lean` proves that any table `T` satisfying the longest-common-subsequence recurrence inequalities bounds every common subsequence of the suffixes; `PalindromicSubseqNoTriple/Bound.lean` supplies the 37 × 37 table for `w36` and checks it by kernel evaluation (`decide +kernel`, no `native_decide`), giving `T 0 0 = 25`. An explicit palindromic subsequence of length 25 shows the bound is attained.

## Build and Check

`lake build` builds the default targets (`PalindromicSubseqNoTriple`, `Challenge`, and `Solution`). To run the test and axiom audit files as well:

```bash
lake build
lake build PalindromicSubseqNoTriple.Sanity PalindromicSubseqNoTriple.Verify
lake env lean PalindromicSubseqNoTriple/Verify.lean
```

Independent Palomar Comparator verification against `comparator.json` (`Challenge` vs `Solution`) runs in the Palomar submission pipeline; the Palomar Registry lists an earlier version of this package. Locally, if the upstream `comparator` binary is installed on `PATH`, run `lake env comparator comparator.json` after the commands above.

## Not Formalized

- The family `W_m = (110)^(4m+1) (100 110)^m (100)^(4m+1)` (length `30m + 6`; `W_1 = w36`) was observed by computer to have longest palindromic subsequence `22m + 3` for the values of `m` checked, all with `m <= 20`. This is a computational observation only; no formula for the longest palindromic subsequence is claimed beyond the checked values, and it is not stated in Lean.
- The lower bound `(2/3)(n - 2)` (Proposition 14 of arXiv:1901.07502v1) is cited, not formalized.

## Prior Work and Antecedents

- **Clemens Müllner and Andrew Ryzhikov**, *Palindromic Subsequences in Finite Words* (`arXiv:1901.07502v1`, 2019; Language and Automata Theory and Applications, LATA 2019, LNCS 11417, pp. 460-468, `doi:10.1007/978-3-030-13435-8_34`, Zbl 1425.68334). Source TeX of v1 read: the refuted statement is Conjecture 15 in Section 4 (Linear Words), and the paper reports a check up to `n = 30`. The paywalled proceedings version was not read, so its numbering of the statement is not recorded here.
- **Wolfgang Mulzer and Pavel Valtr**, *Long alternating paths exist* (`arXiv:2003.13291`). Related follow-up on circular binary words; it does not address the linear statement refuted here.
- **Endre Csóka, Zoltán L. Blázsik, Zoltán Király and Dániel Lenger**, *Upper bounds for the necklace folding problems* (J. Combin. Theory Ser. B 157 (2022), 123-143, `doi:10.1016/j.jctb.2022.05.012`; full text read). Disproves the circular-word conjecture of Müllner and Ryzhikov, stated there as Conjecture 5 (`mu_hom = 2/3`), on palindromic linear subsequences of binary circular words (necklaces), by showing `mu_hom <= 2 - sqrt(2)`. It does not address the linear no-three-consecutive statement (Conjecture 15) refuted here.
- **OEIS Foundation Inc.**, *OEIS A318916: Minimum length of longest palindromic subsequence, where the minimum is taken over all binary circular words of length n* (<https://oeis.org/A318916>). The entry reports that the circular-word conjecture `a(n) >= 3n/4` from a talk by Andrew Ryzhikov fails for `n = 2` and `n = 62`, with a 62-letter counterexample found by Antonio Molina Lovett that contains eight consecutive 1s. It concerns circular words and does not address the linear statement refuted here.

This package makes no novelty claim.
- Kalpana Mahalingam, Palak Pandoh, "Counting scattered palindromes in a finite word" ([arXiv:2108.02729](https://arxiv.org/abs/2108.02729)).
- Jan Petr, Jan Soukup, "On longest palindromic subwords of finite binary words" ([doi:10.1016/j.disc.2021.112493](https://doi.org/10.1016/j.disc.2021.112493)).
- Dániel Antal Lenger, "Combinatorial search problems" ([doi:10.15476/elte.2023.217](https://doi.org/10.15476/elte.2023.217)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. The Palomar Registry lists an earlier version of this package.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
