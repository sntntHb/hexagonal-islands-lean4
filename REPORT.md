# FORM-21194: Hexagonal Islands on the Triangular Grid (Horváth 2013, Problem 5.1)

**Status:** `SOLVED_PART` — Complete resolution of the hexagonal-shape branch of Horváth (2013), Problem 5.1, establishing both the sharp upper bound & exact quadratic asymptotic density $\lim_{n\to\infty} f_{\mathrm{hex}}(n)/n^2 = 3/7$ and the exact minimum cardinality of maximal systems $g_{\mathrm{hex}}(n) = n$ for all $n \ge 1$.

---

## 1. Paper Specification & Literature Audit (through December 2026)

Source paper: Eszter K. Horváth, *"Islands: from coding theory to enumerative combinatorics and to lattice theory – overview and open problems"*, *Miskolc Mathematical Notes*, Vol. 14, No. 3, 2013, pp. 927–939 (DOI: `10.18514/MMN.2013.798`).

### Exhaustive List of Open Problems in Horváth (2013)

1. **Problem 5.1 (p. 931, explicitly numbered):** *"On triangular grid, not only triangular islands could be considered, but also other shapes, e.g. diamonds, parallelograms, trapezoids, hexagons."*
   - **Audit through Dec 2026:** Remains open. Subsequent literature on combinatorial islands (e.g., Földes–Horváth–Radeleczki–Waldhauser 2015 on abstract island domains, Czédli 2014+ on meet-distributive lattices, Lengvárszky's post-2013 work) did not establish extremal island bounds or maximal-system cardinalities for hexagonal islands on the triangular grid.
   - **Disjointness from PR #3747:** Strictly disjoint from open PR `#3747` (*"Distributive-lattice CD-bases and finite-range height functions for combinatorial islands"*, which targets Problems 9.1 and 10.1).
2. **Problem 9.1 (p. 934):** Proving Czédli's formula via CD-bases / CDW-bases in distributive lattices. *(Excluded: targeted by PR `#3747`.)*
3. **Problem 10.1 (p. 935):** Height functions with finite range on $m \times n$ boards ($m \ge 4$). *(Excluded: targeted by PR `#3747`.)*
4. **Unnumbered open questions:** Exact closed-form formulas for higher-dimensional brick islands (Sec. 4), triangular islands $\mathrm{tr}(n)$ for all $n$ (Sec. 5), square islands $\mathrm{sq}(m,n)$ for all $(m,n)$ (Sec. 6), and minimal maximal triangular systems on diamond/trapezoid/parallelogram boards (Sec. 8).

---

## 2. First-Principles Mathematical Model

On the triangular grid in axial coordinates $\mathbb{Z}^2$, the hexagonal grid distance is

$$
d((x_1, y_1), (x_2, y_2)) = \max\big(|x_1 - x_2|,\; |y_1 - y_2|,\; |(x_1 + y_1) - (x_2 + y_2)|\big).
$$

- **Unit triangles** (`UnitTri`): upward triangles $\{(x,y), (x+1,y), (x,y+1)\}$ and downward triangles $\{(x+1,y), (x,y+1), (x+1,y+1)\}$. Two unit triangles are **neighbors** if they share at least one grid vertex (matching Horváth–Németh–Pluhár 2009 and Horváth 2013, Fig. 1).
- **Regular hexagons** (`Hex`): closed metric balls $B(c, r) = \{p \in \mathbb{Z}^2 : d(c, p) \le r\}$ of side length $r \ge 1$, containing $v(r) = 3r^2 + 3r + 1$ grid vertices and $6r^2$ unit triangles. The hexagonal board of side length $n \ge 1$ is $H(n) = B((0,0), n)$.
- **Hexagonal islands** (`isHexIsland`): given a height function $h : \mathrm{UnitTri} \to \mathbb{Z}$, a sub-hexagon $H \subseteq H(n)$ is a *hexagonal island* of $h$ if for every unit triangle $t_1 \subseteq H$ and every unit triangle $t_2 \subseteq H(n) \setminus H$ sharing a vertex with some $t' \subseteq H$, we have $h(t_2) < h(t_1)$.

---

## 3. Main Theorems Proved & Formalized

All results are proved from first principles in standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports) in `HexagonalIslands.lean`.

### Theorem A: Soundness & Height-Function Realization

- **`island_compat`**: Any two hexagonal islands $H_1, H_2$ of any height function $h$ on $H(n)$ are compatible (`compatHex`), i.e., either $H_1 \subseteq H_2$, $H_2 \subseteq H_1$, or $V(H_1) \cap V(H_2) = \emptyset$ ($d(c_1, c_2) > r_1 + r_2$).
- **`laminar_realization`**: Every member of a laminar vertex-disjoint family $L$ of sub-hexagons of $H(n)$ is a hexagonal island of the explicit nesting-depth height function `depthHeight L`.
- **`maximal_exact_islands`**: For any maximal laminar family $L$, the hexagonal islands of `depthHeight L` are *precisely* the members of $L$.

### Theorem B: Hexagonal Uncovered Vertex Lemma & Sharp Upper Bound

- **`disj_proper_sum_le`**: For every $n \ge 2$ and every pairwise vertex-disjoint collection $S$ of proper sub-hexagons of $H(n)$ ($1 \le r_i < n$), at least $7$ vertices of $H(n)$ remain uncovered:

$$
\sum_{H \in S} (3r_H^2 + 3r_H + 1) + 7 \le 3n^2 + 3n + 1.
$$

*Proof outline:* For $|S| \le 1$, at least $v(n) - v(n-1) = 6n \ge 12$ vertices are uncovered. For $|S| \ge 2$, every $H \in S$ has radius $r_H \le n - 2$ (hence $n \ge 3$). Using 6-fold rotational symmetry $\rho(x,y) = (-y, x+y)$, two disjoint sub-hexagons cannot cover adjacent vertices on any side (both would contain their common interior neighbor), and no single sub-hexagon can cover $n$ vertices of a side. Letting $k \in \{0, \dots, 6\}$ be the number of uncovered corners:
  - $k = 6$: the Corner Lemma forces an uncovered non-corner boundary neighbor of corner $(n, 0)$, giving $\ge 7$ uncovered boundary vertices.
  - $1 \le k \le 5$: on a 6-cycle, $k$ uncovered corners plus the sides having at least one covered endpoint yield $\ge k + (7 - k) = 7$ uncovered boundary vertices.
  - $k = 0$: if every side has only 1 uncovered vertex, the 6 corner sub-hexagons have alternating radii $a, b$ with $a + b = n - 2$ and $\min(a,b) = 1$, which is impossible for $n \ge 6$ (opposite large corner hexagons intersect), leaves interior vertex $(1,1)$ uncovered at $n = 4$, and leaves $(0,0)$ uncovered at $n = 5$.

- **`hex_island_upper_bound`**: By strong induction over maximal proper sub-islands, for every $n \ge 1$, every height function $h$, and every nodup list $L$ of hexagonal islands of $h$ on $H(n)$:

$$
7 \cdot |L| \le 3n^2 + 3n + 1 \quad \Longleftrightarrow \quad |L| \le \left\lfloor \frac{3n^2 + 3n + 1}{7} \right\rfloor.
$$

- **`hex_island_sharp_one`**: Sharp at $n = 1$ ($f_{\mathrm{hex}}(1) = 1 = \lfloor 7/7 \rfloor$).

### Theorem C: Eisenstein Lattice Lower Bound & Exact Asymptotic Density $3/7$

- **`hex_island_lower_bound`**: Using the Eisenstein lattice $L_7 = \{(x, y) \in \mathbb{Z}^2 : (3x + y) \bmod 7 = 0\}$, whose unit balls $B(c, 1)$ partition $\mathbb{Z}^2$ into pairwise vertex-disjoint 7-vertex hexagons, every vertex of $B(0, n-2)$ is covered by a unit hexagon with center in $L_7 \cap B(0, n-1)$. Adding the root board $H(n)$ and realizing via `depthHeight` gives, for every $n \ge 2$:

$$
3n^2 - 9n + 14 \le 7 \cdot |L| \qquad (\text{formalized as } 3n^2 + 14 \le 7 \cdot |L| + 9n).
$$

- **`hex_island_asymptotic_density`**: Combining Theorems B and C, for every precision $M \ge 1$ and every $n \ge 12M$, there exists a hexagonal island system $L$ on $H(n)$ satisfying $|7|L| - 3n^2| \cdot M \le n^2$, establishing the exact quadratic asymptotic density

$$
\lim_{n \to \infty} \frac{f_{\mathrm{hex}}(n)}{n^2} = \frac{3}{7}.
$$

### Theorem D: Exact Minimum Size of Maximal Hexagonal Island Systems $g_{\mathrm{hex}}(n) = n$

- **`g_hex_upper_bound`**: For every $n \ge 1$, the concentric chain $\{B(0, 1), \dots, B(0, n)\}$ is a maximal hexagonal island system of size $n$ (realized exactly by `depthHeight`).
- **`g_hex_lower_bound`**: For every $n \ge 1$ and every maximal hexagonal island system $L$ on $H(n)$, $|L| \ge n$.
  *Proof outline:* Strong induction on $n$ over the maximal proper sub-islands $M = \{H_1, \dots, H_k\}$ of $H(n)$:
  - $k = 0$: impossible ($B(0, 1)$ can be added).
  - $k = 1$: if $r_1 \le n - 2$, an intermediate hexagon of radius $r_1 + 1$ can be inserted; hence $r_1 = n - 1$ and $|L| \ge 1 + (n-1) = n$.
  - $k \ge 2$: if $\sum_{i=1}^k r_i \le n - 2$, then $n \ge 4$. For $n \ge 5$, the quadratic packing bound $\sum_{i=1}^k v(r_i + 1) \le \max(3s^2 + 3s + 20, 19s) < v(n-1)$ guarantees a free center $c \in B(0, n-1)$ whose unit hexagon $B(c, 1)$ is disjoint from all $H_i$. For $n = 4$ ($k = 2, r_1 = r_2 = 1$), at least one center has distance $\ge 2$ from the origin, so $|B(c_i, 2) \cap B(0, 3)| \le 16$, giving $|(B(c_1,2) \cup B(c_2,2)) \cap B(0, 3)| \le 35 < 37 = |B(0, 3)|$, again yielding a free unit hexagon.
- **`g_hex_exact`**: Combines `g_hex_upper_bound`, `maximal_exact_islands`, and `g_hex_lower_bound` to prove $g_{\mathrm{hex}}(n) = n$ for all $n \ge 1$.

---

## 4. Verification & Axiom Audit

### Lean 4 (`v4.36.0`, `Init`-only)

- File: `HexagonalIslands.lean` (2,946 lines, zero external imports, zero warnings, exit code 0).
- `#print axioms` output for all 10 main theorems:
  - `HexagonalIslands.island_compat`: `[propext, Classical.choice, Quot.sound]`
  - `HexagonalIslands.laminar_realization`: `[propext, Classical.choice, Quot.sound]`
  - `HexagonalIslands.disj_proper_sum_le`: `[propext, Classical.choice, Quot.sound]`
  - `HexagonalIslands.hex_island_upper_bound`: `[propext, Classical.choice, Quot.sound]`
  - `HexagonalIslands.hex_island_sharp_one`: `[propext, Classical.choice, Quot.sound]`
  - `HexagonalIslands.hex_island_lower_bound`: `[propext, Classical.choice, Quot.sound]`
  - `HexagonalIslands.hex_island_asymptotic_density`: `[propext, Classical.choice, Quot.sound]`
  - `HexagonalIslands.g_hex_upper_bound`: `[propext, Classical.choice, Quot.sound]`
  - `HexagonalIslands.g_hex_lower_bound`: `[propext, Classical.choice, Quot.sound]`
  - `HexagonalIslands.g_hex_exact`: `[propext, Classical.choice, Quot.sound]`

### Independent Python Verification

- File: `verify_all.py` (portable stdlib-only Python 3).
- Independently verifies metric characterizations, exact $f_{\mathrm{hex}}(1..5) = [1, 2, 5, 8, 11]$ against both proved bounds, Eisenstein lattice lower bound with explicit unit-triangle height-function island verification ($n = 2..10$), and exhaustive verification of $g_{\mathrm{hex}}(n) = n$ for $n = 1..5$ plus concentric chain realization for $n = 1..6$.
