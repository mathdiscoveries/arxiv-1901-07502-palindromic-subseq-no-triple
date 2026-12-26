"""Hermetic exact computation script for the w36 counterexample manuscript."""

# Standard Library
from fractions import Fraction

# First Party
from ouropen_emit import Emitter


def has_three_consecutive(word: str) -> bool:
    """Return True if word contains three consecutive equal letters."""
    return any(
        word[i] == word[i + 1] == word[i + 2]
        for i in range(len(word) - 2)
    )


def lcs_table(a: str, b: str) -> list[list[int]]:
    """Compute the full suffix LCS table T[i][j] = LCS(a[i:], b[j:])."""
    m, n = len(a), len(b)
    tbl = [[0] * (n + 1) for _ in range(m + 1)]
    for i in range(m - 1, -1, -1):
        row = tbl[i]
        nxt = tbl[i + 1]
        ai = a[i]
        for j in range(n - 1, -1, -1):
            if ai == b[j]:
                row[j] = nxt[j + 1] + 1
            else:
                v1 = nxt[j]
                v2 = row[j + 1]
                row[j] = v1 if v1 >= v2 else v2
    return tbl


def lps_length_fast(word: str) -> int:
    """Compute exact LPS length using O(n) space interval DP."""
    n = len(word)
    if n <= 1:
        return n
    prev = [0] * n
    curr = [0] * n
    for i in range(n - 1, -1, -1):
        curr[i] = 1
        wi = word[i]
        for j in range(i + 1, n):
            if wi == word[j]:
                curr[j] = prev[j - 1] + 2
            else:
                a = prev[j]
                b = curr[j - 1]
                curr[j] = a if a >= b else b
        prev, curr = curr, prev
    return prev[n - 1]


def is_subsequence(sub: str, word: str) -> bool:
    """Return True if sub is a subsequence of word."""
    it = iter(word)
    return all(ch in it for ch in sub)


def greedy_match_positions(sub: str, word: str) -> list[int]:
    """Return 1-based positions matched greedily from left to right."""
    pos = 0
    matched: list[int] = []
    for ch in sub:
        idx = word.find(ch, pos)
        if idx == -1:
            break
        matched.append(idx + 1)
        pos = idx + 1
    return matched


def build_wm(m: int) -> str:
    """Construct W_m = (110)^(4m+1) (100 110)^m (100)^(4m+1)."""
    wing = 4 * m + 1
    return ('110' * wing) + ('100110' * m) + ('100' * wing)


def verify_w36_box() -> int:
    """Self-contained witness check matching Box 1 verbatim."""
    w = '110' * 5 + '100' + '110' + '100' * 5
    assert '000' not in w and '111' not in w
    n = len(w)
    dp = [[0] * n for _ in range(n)]
    for i in range(n - 1, -1, -1):
        dp[i][i] = 1
        for j in range(i + 1, n):
            dp[i][j] = (dp[i + 1][j - 1] + 2
                if w[i] == w[j] else
                max(dp[i + 1][j], dp[i][j - 1]))
    assert 4 * dp[0][n - 1] < 3 * (n - 2)
    return dp[0][n - 1]


def main() -> None:
    e = Emitter()

    # Core witness w36 = W_1 = (110)^5 (100) (110) (100)^5
    w36 = build_wm(1)
    r36 = w36[::-1]
    comp36 = ''.join('0' if ch == '1' else '1' for ch in w36)
    n36 = len(w36)

    e.check('w36_no_triple', not has_three_consecutive(w36))
    e.check('w36_antipalindromic', r36 == comp36)

    ones36 = w36.count('1')
    zeros36 = w36.count('0')
    e.check('w36_balanced', ones36 == zeros36)

    # Exact LPS via interval DP and via full suffix LCS table against reversal
    lps36 = lps_length_fast(w36)
    e.check('w36_box_matches_lps', verify_w36_box() == lps36)
    tbl = lcs_table(w36, r36)
    lcs36 = tbl[0][0]
    e.check('w36_lps_equals_lcs', lps36 == lcs36)

    # Verify Bellman certificate inequalities on the 37 x 37 table
    h1_checks = 0
    for i in range(n36):
        for j in range(n36 + 1):
            assert tbl[i + 1][j] <= tbl[i][j]
            h1_checks += 1
    h2_checks = 0
    for i in range(n36 + 1):
        for j in range(n36):
            assert tbl[i][j + 1] <= tbl[i][j]
            h2_checks += 1
    h3_checks = 0
    for i in range(n36):
        for j in range(n36):
            if w36[i] == r36[j]:
                assert tbl[i + 1][j + 1] + 1 <= tbl[i][j]
                h3_checks += 1
    bellman_total = h1_checks + h2_checks + h3_checks
    # Expected counts from the word alone, independent of the loops above:
    # n(n+1) row and column cells; matching cells pair equal letters.
    exp_grid = n36 * (n36 + 1)
    exp_match = (w36.count('1') * r36.count('1') +
                 w36.count('0') * r36.count('0'))
    e.check('bellman_row_count_expected', h1_checks == exp_grid)
    e.check('bellman_col_count_expected', h2_checks == exp_grid)
    e.check('bellman_match_count_expected', h3_checks == exp_match)
    e.check('bellman_total_expected',
            bellman_total == 2 * exp_grid + exp_match)

    # Explicit length-25 palindromic subsequence matching Lean's lps25
    lps25 = '0010010100100010010100100'
    e.check('lps25_is_pal', lps25 == lps25[::-1])
    e.check('lps25_is_subseq', is_subsequence(lps25, w36))
    e.check('lps25_len_matches_lps', len(lps25) == lps36)
    lps25_positions = greedy_match_positions(lps25, w36)
    e.check('lps25_greedy_complete', len(lps25_positions) == lps36)
    deleted_positions = [i for i in range(1, n36 + 1) if i not in set(lps25_positions)]
    deleted_count = len(deleted_positions)
    e.check('deleted_count_matches', deleted_count == n36 - lps36)

    # Threshold and cleared integer comparison
    thresh_frac = Fraction(3, 4) * (n36 - 2)
    cleared_lhs = 4 * lps36
    cleared_rhs = 3 * (n36 - 2)
    cleared_gap = cleared_rhs - cleared_lhs
    gap_frac = thresh_frac - lps36
    two_thirds_frac = Fraction(2, 3) * (n36 - 2)
    e.check('w36_refutes_bound', cleared_lhs < cleared_rhs)
    e.check('w36_meets_two_thirds', Fraction(lps36, 1) >= two_thirds_frac)

    # Structural cut analysis for t = 0..18
    half_n = n36 // 2
    cut_rows: list[str] = []
    max_cut_lcs = 0
    max_even_pal = 0
    max_odd_pal = 0
    cut_lcs_map: dict[int, int] = {}
    for t in range(n36 + 1):
        lt = w36[:t]
        rt_rev = w36[t:][::-1]
        c_lcs = lcs_table(lt, rt_rev)[0][0]
        cut_lcs_map[t] = c_lcs
        if t <= half_n and c_lcs > max_cut_lcs:
            max_cut_lcs = c_lcs
        if 2 * c_lcs > max_even_pal:
            max_even_pal = 2 * c_lcs
        if t < n36:
            c_odd = 2 * lcs_table(lt, w36[t + 1:][::-1])[0][0] + 1
            if c_odd > max_odd_pal:
                max_odd_pal = c_odd

    e.check('max_cut_lcs_eq_12', max_cut_lcs == 12)
    e.check('max_even_pal_eq_24', max_even_pal == 24)
    e.check('max_odd_pal_eq_25', max_odd_pal == lps36)

    # Key cuts t = 13..18 for the human-checkable structural proof
    t13 = 13
    t13_matched = greedy_match_positions(w36[:t13], w36[t13:][::-1])
    t13_matched_count = len(t13_matched)
    t13_right_len = n36 - t13
    e.check('t13_greedy_stops_at_11', t13_matched_count == 11)
    e.check('t13_last_pos_exhausts', t13_matched[-1] == t13_right_len)

    t14_min_bound = min(w36[:14].count('1'), w36[14:].count('1')) + min(w36[:14].count('0'), w36[14:].count('0'))
    t16_min_bound = min(w36[:16].count('1'), w36[16:].count('1')) + min(w36[:16].count('0'), w36[16:].count('0'))
    mid_count_ceil = 2 * (
        min(w36[:half_n].count('1'), w36[half_n:].count('1'))
        + min(w36[:half_n].count('0'), w36[half_n:].count('0'))
    )
    block_count = n36 // 3
    e.check('t14_count_bound_12', t14_min_bound == 12)
    e.check('t16_count_bound_12', t16_min_bound == 12)
    e.check('mid_count_ceil_28', mid_count_ceil == 28)
    e.check('block_count_12', block_count == 12)

    reasons = {
        13: 'Greedy scan of $L_{13}$ exhausts $R_{13}^R$',
        14: f'Letter counts: $\\min({w36[:14].count("1")},{w36[14:].count("1")})+\\min({w36[:14].count("0")},{w36[14:].count("0")})={t14_min_bound}$',
        15: 'Last-letter clash ($0$ vs.\\ $1$)',
        16: f'Letter counts: $\\min({w36[:16].count("1")},{w36[16:].count("1")})+\\min({w36[:16].count("0")},{w36[16:].count("0")})={t16_min_bound}$',
        17: 'Adjacent $11$ vs.\\ single $1$ before final $0$',
        18: f'Ending-letter prefix bound ($5+7={max_cut_lcs}$)',
    }
    for t in range(13, 19):
        lt = w36[:t]
        rt = w36[t:]
        l1, l0 = lt.count('1'), lt.count('0')
        r1, r0 = rt.count('1'), rt.count('0')
        c_lcs = cut_lcs_map[t]
        cut_rows.append(
            f'${t}$ & $({l1},{l0})$ & $({r1},{r0})$ & ${c_lcs}$ & {reasons[t]} \\\\'
        )

    # Computer observation only: W_m for m = 1..20 (not formalized)
    m_limit = 4 * 5
    wm_verified: list[int] = []
    wm_rows: list[str] = []
    wm_display_ms = (1, 2, 3, 4, 5, 10, 15, 20)
    w20_len = 0
    w20_lps = 0
    w20_thresh = Fraction(0, 1)
    w20_gap = Fraction(0, 1)
    for m in range(1, m_limit + 1):
        wm = build_wm(m)
        assert not has_three_consecutive(wm)
        nm = len(wm)
        assert nm == 30 * m + 6
        lpsm = lps_length_fast(wm)
        assert lpsm == 22 * m + 3
        wm_verified.append(m)
        tm = Fraction(3, 4) * (nm - 2)
        gm = tm - lpsm
        if m == m_limit:
            w20_len = nm
            w20_lps = lpsm
            w20_thresh = tm
            w20_gap = gm
        if m in wm_display_ms:
            tm_str = f'{tm.numerator / tm.denominator:.1f}'
            gm_str = f'{gm.numerator / gm.denominator:.1f}'
            wm_rows.append(
                f'${m}$ & ${nm}$ & ${lpsm}$ & ${tm_str}$ & ${gm_str}$ \\\\'
            )
    wm_checked_max = len(wm_verified)
    e.check('wm_all_20_match_formula', w20_len == 606 and w20_lps == 443 and wm_checked_max == 20)

    # Emit verified quantities
    e.emit('w36_len', n36, note='Length of counterexample word w36')
    e.emit('w36_ones', ones36, note='Number of 1s in w36')
    e.emit('w36_zeros', zeros36, note='Number of 0s in w36')
    e.emit('w36_lps', lps36, note='Exact longest palindromic subsequence length of w36')
    e.emit('w36_lcs_rev', lcs36, note='Exact LCS(w36, w36^R)')
    e.emit('w36_deleted_count', deleted_count, note='Letters deleted from w36 to form lps25')
    e.emit('w36_threshold_dec', float(thresh_frac), fmt='.1f', note='Conjecture threshold (3/4)(36-2)')
    e.emit('w36_threshold_num', thresh_frac.numerator, note='Numerator of 51/2')
    e.emit('w36_cleared_lhs', cleared_lhs, note='4 * LPS(w36) = 100')
    e.emit('w36_cleared_rhs', cleared_rhs, note='3 * (36 - 2) = 102')
    e.emit('w36_gap_dec', float(gap_frac), fmt='.1f', note='Deficit (3/4)(36-2) - 25 = 0.5')
    e.emit('w36_two_thirds_num', two_thirds_frac.numerator, note='Numerator of 68/3')
    e.emit('w36_table_dim', n36 + 1, note='Dimension 37 of suffix LCS table')
    e.emit('w36_table_entries', (n36 + 1) ** 2, note='Total entries 1369 of suffix LCS table')
    e.emit('w36_h1_checks', h1_checks, note='Row monotonicity checks on cxTbl')
    e.emit('w36_h2_checks', h2_checks, note='Column monotonicity checks on cxTbl')
    e.emit('w36_h3_checks', h3_checks, note='Matching-letter Bellman checks on cxTbl')
    e.emit('w36_bellman_total', bellman_total, note='Total Bellman inequalities verified on cxTbl')
    e.emit('w36_mid_cut', half_n, note='Midpoint cut index 18 of w36')
    e.emit('w36_mid_count_ceil', mid_count_ceil, note='Letter-count ceiling 28 at midpoint t=18')
    e.emit('w36_block_count', block_count, note='Number of 3-letter blocks in w36')
    e.emit('w36_max_cut_lcs', max_cut_lcs, note='Maximum half-LCS across cuts t=0..18')
    e.emit('w36_max_even_pal', max_even_pal, note='Longest even palindromic subsequence of w36')
    e.emit('w36_max_odd_pal', max_odd_pal, note='Longest odd palindromic subsequence of w36')
    e.emit('w36_t13_matched', t13_matched_count, note='Letters matched greedily before exhausting R_13^R')
    e.emit('w36_t13_right_len', t13_right_len, note='Length of R_13^R')
    e.emit(
        't13_greedy_pos',
        ', '.join(str(p) for p in t13_matched),
        note='1-based greedy match positions of L_13 in R_13^R',
    )
    e.emit(
        'lps25_deleted_pos',
        ', '.join(str(p) for p in deleted_positions),
        note='1-based positions deleted from w36 to obtain lps25',
    )
    e.emit(
        'lps25_kept_pos',
        ', '.join(str(p) for p in lps25_positions),
        note='1-based positions retained in w36 to form lps25',
    )
    e.emit('wm_checked_max', wm_checked_max, note='Maximum m checked by computer for W_m')
    e.emit('w20_len', w20_len, note='Length of W_20')
    e.emit('w20_lps', w20_lps, note='Observed LPS of W_20')
    e.emit('w20_threshold', float(w20_thresh), fmt='.1f', note='Conjecture threshold (3/4)(|W_20|-2)')
    e.emit('w20_gap', float(w20_gap), fmt='.1f', note='Deficit at m=20')

    # Emit generated tables
    e.emit_table('cut_profile_table', '\n'.join(cut_rows))
    e.emit_table('wm_obs_table', '\n'.join(wm_rows))

    e.save()


if __name__ == '__main__':
    main()
