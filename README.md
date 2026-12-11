# Hexagonal Islands on the Triangular Grid (Horváth 2013, Problem 5.1) in Lean 4

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4808](https://img.shields.io/badge/unsolved--science-PR_%234808-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/4808)
[![Verify Lean 4](https://github.com/sntntHb/hexagonal-islands-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/hexagonal-islands-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076093.svg)](https://doi.org/10.5281/zenodo.25076093)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) resolution of the hexagonal-shape branch of **Problem 5.1** from Eszter K. Horváth, *Islands: from coding theory to enumerative combinatorics and to lattice theory – overview and open problems*, *Miskolc Mathematical Notes*, Vol. 14, No. 3, 2013, pp. 927–939 (`FORM-21194`).

## Main Results

For regular hexagonal islands on the hexagonal triangular-grid board $H(n) = B((0,0), n)$ of side length $n \ge 1$ (with $v(n) = 3n^2 + 3n + 1$ vertices and $6n^2$ unit triangles):

1. **Soundness & Height-Function Realization (`island_compat`, `laminar_realization`, `maximal_exact_islands`):** Two hexagonal islands of any height function are nested or vertex-disjoint, and every (maximal) laminar vertex-disjoint family is realized (precisely) by its nesting-depth height function.
2. **Hexagonal Uncovered Vertex Lemma & Sharp Upper Bound (`disj_proper_sum_le`, `hex_island_upper_bound`, `hex_island_sharp_one`):** Every pairwise vertex-disjoint family of proper sub-hexagons of $H(n)$ ($n \ge 2$) leaves at least $7$ vertices uncovered, yielding for all $n \ge 1$:

$$
f_{\mathrm{hex}}(n) \le \left\lfloor \frac{3n^2 + 3n + 1}{7} \right\rfloor.
$$

3. **Eisenstein Lattice Lower Bound & Exact Asymptotic Density $3/7$ (`hex_island_lower_bound`, `hex_island_asymptotic_density`):** Using the Eisenstein lattice $\{(x,y) \in \mathbb{Z}^2 : (3x + y) \bmod 7 = 0\}$ gives $3n^2 - 9n + 14 \le 7 f_{\mathrm{hex}}(n)$ for all $n \ge 2$, establishing

$$
\lim_{n \to \infty} \frac{f_{\mathrm{hex}}(n)}{n^2} = \frac{3}{7}.
$$

4. **Exact Minimum Size of Maximal Hexagonal Island Systems (`g_hex_upper_bound`, `g_hex_lower_bound`, `g_hex_exact`):** Proves $g_{\mathrm{hex}}(n) = n$ for all $n \ge 1$.

*Scope note:* Completely disjoint from open PR `#3747` on `Okidoki9903/unsolved-science` (which addresses Problems 9.1 and 10.1 on distributive-lattice CD-bases and finite-range height functions).

## Files

- [`HexagonalIslands.lean`](HexagonalIslands.lean) — 2,946-line standalone pure Lean 4 (`Init`-only) formalization (all 10 main theorems audited to `[propext, Classical.choice, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier checking exact small $n$ values $f_{\mathrm{hex}}(1..5) = [1, 2, 5, 8, 11]$, Eisenstein lattice realizations ($n = 2..10$), and exhaustive $g_{\mathrm{hex}}(n) = n$ ($n = 1..5$).
- [`REPORT.md`](REPORT.md) — full literature audit (through Dec 2026), proof overview, and axiom audit.

## Verification

```bash
lean HexagonalIslands.lean
python3 verify_all.py
```
