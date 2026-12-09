/-
  Hexagonal Islands on the Triangular Grid
  Resolving Horváth (2013), Problem 5.1 (hexagonal shapes on the triangular grid):
  1. Soundness & Realization: height-function hexagonal island systems <-> laminar vertex-disjoint families.
  2. Sharp Upper Bound: f_hex(n) ≤ ⌊(3n² + 3n + 1) / 7⌋ for all n ≥ 1 (sharp at n = 1).
  3. Eisenstein Lattice Lower Bound: 7 * f_hex(n) ≥ 3n² - 9n + 14 for all n ≥ 2,
     establishing the exact quadratic asymptotic density lim_{n→∞} f_hex(n) / n² = 3 / 7.
  4. Exact Minimum Size of Maximal Systems: g_hex(n) = n for all n ≥ 1.

  100% standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace HexagonalIslands

/-! ## Section 1: Triangular Grid, Hexagonal Metric, and Unit Triangles -/

abbrev Pt := Int × Int

def hexDist (p q : Pt) : Nat :=
  max (p.1 - q.1).natAbs (max (p.2 - q.2).natAbs ((p.1 + p.2) - (q.1 + q.2)).natAbs)

theorem hexDist_self (p : Pt) : hexDist p p = 0 := by
  simp [hexDist]

theorem hexDist_symm (p q : Pt) : hexDist p q = hexDist q p := by
  simp only [hexDist]
  have h1 : (p.1 - q.1).natAbs = (q.1 - p.1).natAbs := by omega
  have h2 : (p.2 - q.2).natAbs = (q.2 - p.2).natAbs := by omega
  have h3 : ((p.1 + p.2) - (q.1 + q.2)).natAbs = ((q.1 + q.2) - (p.1 + p.2)).natAbs := by omega
  rw [h1, h2, h3]

theorem hexDist_eq_zero (p q : Pt) : hexDist p q = 0 ↔ p = q := by
  constructor
  · intro h
    simp only [hexDist] at h
    rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
    simp only at h
    have h1 : (px - qx).natAbs = 0 := by omega
    have h2 : (py - qy).natAbs = 0 := by omega
    have hx : px = qx := by omega
    have hy : py = qy := by omega
    subst hx; subst hy; rfl
  · intro h; subst h; exact hexDist_self p

theorem natAbs_add_le (a b : Int) : (a + b).natAbs ≤ a.natAbs + b.natAbs := by omega

theorem hexDist_triangle (p q r : Pt) : hexDist p r ≤ hexDist p q + hexDist q r := by
  unfold hexDist
  have h1 : (p.1 - r.1).natAbs ≤ (p.1 - q.1).natAbs + (q.1 - r.1).natAbs := by omega
  have h2 : (p.2 - r.2).natAbs ≤ (p.2 - q.2).natAbs + (q.2 - r.2).natAbs := by omega
  have h3 : ((p.1 + p.2) - (r.1 + r.2)).natAbs ≤
      ((p.1 + p.2) - (q.1 + q.2)).natAbs + ((q.1 + q.2) - (r.1 + r.2)).natAbs := by omega
  apply Nat.max_le.mpr
  constructor
  · exact Nat.le_trans h1 (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  · apply Nat.max_le.mpr
    constructor
    · exact Nat.le_trans h2 (Nat.add_le_add
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
    · exact Nat.le_trans h3 (Nat.add_le_add
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

theorem hexDist_le_iff (p q : Pt) (k : Nat) :
    hexDist p q ≤ k ↔
      -(k : Int) ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ k ∧
      -(k : Int) ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ k ∧
      -(k : Int) ≤ (p.1 + p.2) - (q.1 + q.2) ∧ (p.1 + p.2) - (q.1 + q.2) ≤ k := by
  unfold hexDist
  omega

def ptAdd (p q : Pt) : Pt := (p.1 + q.1, p.2 + q.2)
def ptSub (p q : Pt) : Pt := (p.1 - q.1, p.2 - q.2)

theorem hexDist_translate (p q t : Pt) : hexDist (ptAdd p t) (ptAdd q t) = hexDist p q := by
  simp only [hexDist, ptAdd]
  have h1 : p.1 + t.1 - (q.1 + t.1) = p.1 - q.1 := by omega
  have h2 : p.2 + t.2 - (q.2 + t.2) = p.2 - q.2 := by omega
  have h3 : p.1 + t.1 + (p.2 + t.2) - (q.1 + t.1 + (q.2 + t.2)) = (p.1 + p.2) - (q.1 + q.2) := by omega
  rw [h1, h2, h3]

def rot (p : Pt) : Pt := (-p.2, p.1 + p.2)

theorem hexDist_rot (p q : Pt) : hexDist (rot p) (rot q) = hexDist p q := by
  unfold hexDist rot
  simp only
  have h1 : (-p.2 - -q.2).natAbs = (p.2 - q.2).natAbs := by omega
  have h2 : (p.1 + p.2 - (q.1 + q.2)).natAbs = ((p.1 + p.2) - (q.1 + q.2)).natAbs := rfl
  have h3 : (-p.2 + (p.1 + p.2) - (-q.2 + (q.1 + q.2))).natAbs = (p.1 - q.1).natAbs := by omega
  rw [h1, h3]
  omega

theorem rot_origin : rot (0, 0) = (0, 0) := rfl

def rotPow : Nat → Pt → Pt
  | 0, p => p
  | k + 1, p => rot (rotPow k p)

theorem hexDist_rotPow (k : Nat) (p q : Pt) : hexDist (rotPow k p) (rotPow k q) = hexDist p q := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rotPow, hexDist_rot, ih]

theorem rotPow_origin (k : Nat) : rotPow k (0, 0) = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rotPow, ih, rot_origin]

/-! ### Regular Hexagons on the Triangular Grid -/

structure Hex where
  center : Pt
  radius : Nat
  radius_pos : 1 ≤ radius
  deriving DecidableEq

def inHex (H : Hex) (p : Pt) : Prop :=
  hexDist H.center p ≤ H.radius

def inHexBool (H : Hex) (p : Pt) : Bool :=
  decide (hexDist H.center p ≤ H.radius)

theorem inHexBool_eq_true (H : Hex) (p : Pt) : inHexBool H p = true ↔ inHex H p := by
  simp [inHexBool, inHex]

def subHex (H1 H2 : Hex) : Prop :=
  hexDist H1.center H2.center + H1.radius ≤ H2.radius

instance (H1 H2 : Hex) : Decidable (subHex H1 H2) :=
  inferInstanceAs (Decidable (hexDist H1.center H2.center + H1.radius ≤ H2.radius))

def disjHex (H1 H2 : Hex) : Prop :=
  H1.radius + H2.radius < hexDist H1.center H2.center

instance (H1 H2 : Hex) : Decidable (disjHex H1 H2) :=
  inferInstanceAs (Decidable (H1.radius + H2.radius < hexDist H1.center H2.center))

def compatHex (H1 H2 : Hex) : Prop :=
  subHex H1 H2 ∨ subHex H2 H1 ∨ disjHex H1 H2

def boardHex (n : Nat) (hn : 1 ≤ n) : Hex :=
  ⟨(0, 0), n, hn⟩

theorem subHex_refl (H : Hex) : subHex H H := by
  simp [subHex, hexDist_self]

theorem subHex_trans {H1 H2 H3 : Hex} (h12 : subHex H1 H2) (h23 : subHex H2 H3) :
    subHex H1 H3 := by
  unfold subHex at *
  have ht := hexDist_triangle H1.center H2.center H3.center
  omega

theorem subHex_antisymm {H1 H2 : Hex} (h12 : subHex H1 H2) (h21 : subHex H2 H1) : H1 = H2 := by
  rcases H1 with ⟨c1, r1, hp1⟩
  rcases H2 with ⟨c2, r2, hp2⟩
  unfold subHex at h12 h21
  simp only at h12 h21
  have hr : r1 = r2 := by omega
  have hd : hexDist c1 c2 = 0 := by omega
  have hc : c1 = c2 := (hexDist_eq_zero c1 c2).mp hd
  subst hc; subst hr; rfl

theorem disjHex_symm {H1 H2 : Hex} (h : disjHex H1 H2) : disjHex H2 H1 := by
  unfold disjHex at *
  rw [hexDist_symm]
  omega

theorem compatHex_symm {H1 H2 : Hex} (h : compatHex H1 H2) : compatHex H2 H1 := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (disjHex_symm h))

/-- Explicit unit step from `a` toward `b` reducing `hexDist` by 1. -/
theorem hex_step_toward (a b : Pt) (h : 0 < hexDist a b) :
    ∃ p : Pt, hexDist a p = 1 ∧ hexDist p b + 1 = hexDist a b := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by_⟩
  by_cases h1 : bx > ax ∧ by_ ≥ ay
  · refine ⟨(ax + 1, ay), by unfold hexDist; omega, ?_⟩; unfold hexDist; omega
  by_cases h2 : bx < ax ∧ by_ ≤ ay
  · refine ⟨(ax - 1, ay), by unfold hexDist; omega, ?_⟩; unfold hexDist; omega
  by_cases h3 : bx ≥ ax ∧ by_ > ay
  · refine ⟨(ax, ay + 1), by unfold hexDist; omega, ?_⟩; unfold hexDist; omega
  by_cases h4 : bx ≤ ax ∧ by_ < ay
  · refine ⟨(ax, ay - 1), by unfold hexDist; omega, ?_⟩; unfold hexDist; omega
  by_cases h5 : bx > ax ∧ by_ < ay
  · refine ⟨(ax + 1, ay - 1), by unfold hexDist; omega, ?_⟩; unfold hexDist; omega
  by_cases h6 : bx < ax ∧ by_ > ay
  · refine ⟨(ax - 1, ay + 1), by unfold hexDist; omega, ?_⟩; unfold hexDist; omega
  exfalso; unfold hexDist at h; omega

theorem hex_interp (a b : Pt) (k : Nat) (hk : k ≤ hexDist a b) :
    ∃ p : Pt, hexDist a p = k ∧ hexDist p b = hexDist a b - k := by
  induction k generalizing a with
  | zero => exact ⟨a, hexDist_self a, by omega⟩
  | succ k ih =>
    have hpos : 0 < hexDist a b := by omega
    obtain ⟨q, hq1, hq2⟩ := hex_step_toward a b hpos
    have hk' : k ≤ hexDist q b := by omega
    obtain ⟨p, hp1, hp2⟩ := ih q hk'
    refine ⟨p, ?_, ?_⟩
    · have ht1 := hexDist_triangle a q p
      have ht2 := hexDist_triangle a p b
      omega
    · omega

/-- Explicit unit step from `a` away from `b` increasing `hexDist b ·` by 1. -/
theorem hex_step_away (a b : Pt) :
    ∃ q : Pt, hexDist a q = 1 ∧ hexDist b q = hexDist a b + 1 := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by_⟩
  by_cases h1 : ax ≥ bx ∧ ay ≥ by_
  · refine ⟨(ax + 1, ay), by unfold hexDist; omega, ?_⟩; unfold hexDist; omega
  by_cases h2 : ax ≤ bx ∧ ay ≤ by_
  · refine ⟨(ax - 1, ay), by unfold hexDist; omega, ?_⟩; unfold hexDist; omega
  by_cases h3 : ax > bx ∧ ay < by_
  · refine ⟨(ax + 1, ay - 1), by unfold hexDist; omega, ?_⟩; unfold hexDist; omega
  · refine ⟨(ax - 1, ay + 1), by unfold hexDist; omega, ?_⟩; unfold hexDist; omega

theorem hex_extrap (a b : Pt) (k : Nat) :
    ∃ p : Pt, hexDist a p = k ∧ hexDist b p = hexDist a b + k := by
  induction k generalizing a with
  | zero => exact ⟨a, hexDist_self a, by rw [hexDist_symm]; omega⟩
  | succ k ih =>
    obtain ⟨q, hq1, hq2⟩ := hex_step_away a b
    obtain ⟨p, hp1, hp2⟩ := ih q
    refine ⟨p, ?_, ?_⟩
    · have ht1 := hexDist_triangle a q p
      have ht2 := hexDist_triangle b a p
      rw [hexDist_symm q b] at hp2
      rw [hexDist_symm a b] at hq2
      omega
    · rw [hexDist_symm q b] at hp2
      omega

theorem subHex_iff_subset (H1 H2 : Hex) :
    subHex H1 H2 ↔ ∀ p, inHex H1 p → inHex H2 p := by
  constructor
  · intro h p hp
    unfold subHex at h; unfold inHex at *
    have ht := hexDist_triangle H2.center H1.center p
    rw [hexDist_symm H2.center H1.center] at ht
    omega
  · intro h
    obtain ⟨p, hp1, hp2⟩ := hex_extrap H1.center H2.center H1.radius
    have hin1 : inHex H1 p := by unfold inHex; omega
    have hin2 : inHex H2 p := h p hin1
    unfold inHex at hin2; unfold subHex
    omega

theorem disjHex_iff_disjoint (H1 H2 : Hex) :
    disjHex H1 H2 ↔ ∀ p, ¬(inHex H1 p ∧ inHex H2 p) := by
  constructor
  · intro h p ⟨hp1, hp2⟩
    unfold disjHex at h; unfold inHex at *
    have ht := hexDist_triangle H1.center p H2.center
    rw [hexDist_symm p H2.center] at ht
    omega
  · intro h
    unfold disjHex
    exact Classical.byContradiction fun hle => by
      have hle' : hexDist H1.center H2.center ≤ H1.radius + H2.radius := by omega
      let k := min H1.radius (hexDist H1.center H2.center)
      have hk : k ≤ hexDist H1.center H2.center := Nat.min_le_right _ _
      obtain ⟨p, hp1, hp2⟩ := hex_interp H1.center H2.center k hk
      apply h p
      constructor
      · unfold inHex; omega
      · unfold inHex; rw [hexDist_symm]; omega

/-! ### Unit Triangles, Adjacency, and Height Functions -/

inductive TriOrient where
  | up
  | down
  deriving DecidableEq

structure UnitTri where
  base : Pt
  orient : TriOrient
  deriving DecidableEq

def UnitTri.verts (t : UnitTri) : List Pt :=
  let (x, y) := t.base
  match t.orient with
  | .up => [(x, y), (x + 1, y), (x, y + 1)]
  | .down => [(x + 1, y), (x, y + 1), (x + 1, y + 1)]

def triInHex (H : Hex) (t : UnitTri) : Prop :=
  ∀ v ∈ t.verts, inHex H v

def triInHexBool (H : Hex) (t : UnitTri) : Bool :=
  t.verts.all (inHexBool H)

theorem triInHexBool_eq_true (H : Hex) (t : UnitTri) :
    triInHexBool H t = true ↔ triInHex H t := by
  simp [triInHexBool, triInHex, inHexBool_eq_true]

def triNeighbors (t1 t2 : UnitTri) : Prop :=
  ∃ v, v ∈ t1.verts ∧ v ∈ t2.verts

/-- Horváth's exact definition of a hexagonal island for a height function `h` on `H(n)`. -/
def isHexIsland (n : Nat) (hn : 1 ≤ n) (h : UnitTri → Int) (H : Hex) : Prop :=
  subHex H (boardHex n hn) ∧
  ∀ t1 t2, triInHex H t1 → triInHex (boardHex n hn) t2 → ¬triInHex H t2 →
    (∃ t', triInHex H t' ∧ triNeighbors t' t2) → h t2 < h t1

/-! ## Section 2: Soundness & Realization -/

/-- Helper for `exists_tri_of_edge_in_hex`: the 3 positive-direction unit edges. -/
theorem exists_tri_of_pos_edge (H : Hex) (ux uy vx vy : Int)
    (hu : inHex H (ux, uy)) (hv : inHex H (vx, vy))
    (hdir : (vx = ux + 1 ∧ vy = uy) ∨ (vx = ux ∧ vy = uy + 1) ∨ (vx = ux + 1 ∧ vy = uy - 1)) :
    ∃ t : UnitTri, triInHex H t ∧ (ux, uy) ∈ t.verts ∧ (vx, vy) ∈ t.verts := by
  have hu' := (hexDist_le_iff H.center (ux, uy) H.radius).mp hu
  have hv' := (hexDist_le_iff H.center (vx, vy) H.radius).mp hv
  rcases hdir with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
  · rw [hvx, hvy] at hv hv' ⊢
    by_cases hc : inHex H (ux, uy + 1)
    · refine ⟨⟨(ux, uy), .up⟩, ?_, by simp [UnitTri.verts], by simp [UnitTri.verts]⟩
      intro w hw; simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    · have hc' : ¬(hexDist H.center (ux, uy + 1) ≤ H.radius) := hc
      rw [hexDist_le_iff] at hc'
      have hd : inHex H (ux + 1, uy - 1) := by
        unfold inHex; rw [hexDist_le_iff]; simp only at hu' hv' hc' ⊢; omega
      refine ⟨⟨(ux, uy - 1), .down⟩, ?_, ?_, ?_⟩
      · intro w hw; simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact hd
        · have : (ux, uy - 1 + 1) = (ux, uy) := by congr 1; omega
          rw [this]; exact hu
        · have : (ux + 1, uy - 1 + 1) = (ux + 1, uy) := by congr 1; omega
          rw [this]; exact hv
      · simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false]
        right; left; congr 1; omega
      · simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false]
        right; right; congr 1; omega
  · rw [hvx, hvy] at hv hv' ⊢
    by_cases hc : inHex H (ux + 1, uy)
    · refine ⟨⟨(ux, uy), .up⟩, ?_, by simp [UnitTri.verts], by simp [UnitTri.verts]⟩
      intro w hw; simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    · have hc' : ¬(hexDist H.center (ux + 1, uy) ≤ H.radius) := hc
      rw [hexDist_le_iff] at hc'
      have hd : inHex H (ux - 1, uy + 1) := by
        unfold inHex; rw [hexDist_le_iff]; simp only at hu' hv' hc' ⊢; omega
      refine ⟨⟨(ux - 1, uy), .down⟩, ?_, ?_, ?_⟩
      · intro w hw; simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · have : (ux - 1 + 1, uy) = (ux, uy) := by congr 1; omega
          rw [this]; exact hu
        · exact hd
        · have : (ux - 1 + 1, uy + 1) = (ux, uy + 1) := by congr 1; omega
          rw [this]; exact hv
      · simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false]
        left; congr 1; omega
      · simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false]
        right; right; congr 1; omega
  · rw [hvx, hvy] at hv hv' ⊢
    by_cases hc : inHex H (ux, uy - 1)
    · refine ⟨⟨(ux, uy - 1), .up⟩, ?_, ?_, ?_⟩
      · intro w hw; simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact hc
        · exact hv
        · have : (ux, uy - 1 + 1) = (ux, uy) := by congr 1; omega
          rw [this]; exact hu
      · simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false]
        right; right; congr 1; omega
      · simp [UnitTri.verts]
    · have hc' : ¬(hexDist H.center (ux, uy - 1) ≤ H.radius) := hc
      rw [hexDist_le_iff] at hc'
      have hd : inHex H (ux + 1, uy) := by
        unfold inHex; rw [hexDist_le_iff]; simp only at hu' hv' hc' ⊢; omega
      refine ⟨⟨(ux, uy - 1), .down⟩, ?_, ?_, ?_⟩
      · intro w hw; simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact hv
        · have : (ux, uy - 1 + 1) = (ux, uy) := by congr 1; omega
          rw [this]; exact hu
        · have : (ux + 1, uy - 1 + 1) = (ux + 1, uy) := by congr 1; omega
          rw [this]; exact hd
      · simp only [UnitTri.verts, List.mem_cons, List.not_mem_nil, or_false]
        right; left; congr 1; omega
      · simp [UnitTri.verts]

/-- Every edge (u, v) of length 1 inside a hexagon H (radius ≥ 1) belongs to a unit triangle in H. -/
theorem exists_tri_of_edge_in_hex (H : Hex) (u v : Pt)
    (hu : inHex H u) (hv : inHex H v) (hd : hexDist u v = 1) :
    ∃ t : UnitTri, triInHex H t ∧ u ∈ t.verts ∧ v ∈ t.verts := by
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  have hcases :
      ((vx = ux + 1 ∧ vy = uy) ∨ (vx = ux ∧ vy = uy + 1) ∨ (vx = ux + 1 ∧ vy = uy - 1)) ∨
      ((ux = vx + 1 ∧ uy = vy) ∨ (ux = vx ∧ uy = vy + 1) ∨ (ux = vx + 1 ∧ uy = vy - 1)) := by
    unfold hexDist at hd; omega
  rcases hcases with h1 | h2
  · exact exists_tri_of_pos_edge H ux uy vx vy hu hv h1
  · obtain ⟨t, ht, hv_t, hu_t⟩ := exists_tri_of_pos_edge H vx vy ux uy hv hu h2
    exact ⟨t, ht, hu_t, hv_t⟩

/-- Every vertex u in a hexagon H (radius ≥ 1) belongs to some unit triangle in H. -/
theorem exists_tri_of_vert_in_hex (H : Hex) (u : Pt) (hu : inHex H u) :
    ∃ t : UnitTri, triInHex H t ∧ u ∈ t.verts := by
  by_cases h0 : hexDist H.center u = 0
  · have heq := (hexDist_eq_zero H.center u).mp h0
    subst heq
    have hv : inHex H (H.center.1 + 1, H.center.2) := by
      unfold inHex; have := H.radius_pos; unfold hexDist; omega
    obtain ⟨t, ht, hmem, _⟩ := exists_tri_of_edge_in_hex H H.center (H.center.1 + 1, H.center.2)
      hu hv (by unfold hexDist; omega)
    exact ⟨t, ht, hmem⟩
  · have hpos : 0 < hexDist u H.center := by rw [hexDist_symm]; omega
    obtain ⟨v, hv1, hv2⟩ := hex_step_toward u H.center hpos
    have hvin : inHex H v := by
      unfold inHex at hu ⊢
      rw [hexDist_symm H.center v]
      rw [hexDist_symm H.center u] at hu
      omega
    obtain ⟨t, ht, hmem, _⟩ := exists_tri_of_edge_in_hex H u v hu hvin hv1
    exact ⟨t, ht, hmem⟩

/-- Discrete path crossing: if u ∈ H1 ∩ H2 and w ∈ H1 \ H2, there is an edge (a, b) in H1
    with a ∈ H2 and b ∉ H2. -/
theorem exists_crossing_edge (H1 H2 : Hex) (u w : Pt)
    (hu1 : inHex H1 u) (hu2 : inHex H2 u) (hw1 : inHex H1 w) (hw2 : ¬inHex H2 w) :
    ∃ a b : Pt, inHex H1 a ∧ inHex H1 b ∧ inHex H2 a ∧ ¬inHex H2 b ∧ hexDist a b = 1 := by
  have path_to_center : ∀ (k : Nat) (x : Pt), hexDist x H1.center = k → inHex H1 x →
      (inHex H2 x ∧ ¬inHex H2 H1.center ∨ ¬inHex H2 x ∧ inHex H2 H1.center) →
      ∃ a b : Pt, inHex H1 a ∧ inHex H1 b ∧ inHex H2 a ∧ ¬inHex H2 b ∧ hexDist a b = 1 := by
    intro k
    induction k with
    | zero =>
      intro x hx _ hdiff
      have heq := (hexDist_eq_zero x H1.center).mp hx
      subst heq
      rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 h2
      · exact absurd h2 h1
    | succ k ih =>
      intro x hx hxin hdiff
      obtain ⟨y, hy1, hy2⟩ := hex_step_toward x H1.center (by omega)
      have hyin : inHex H1 y := by
        unfold inHex at hxin ⊢
        rw [hexDist_symm H1.center y]
        rw [hexDist_symm H1.center x] at hxin
        omega
      by_cases hy2in : inHex H2 y
      · rcases hdiff with ⟨hx2, hc2⟩ | ⟨hx2, hc2⟩
        · exact ih y (by omega) hyin (Or.inl ⟨hy2in, hc2⟩)
        · exact ⟨y, x, hyin, hxin, hy2in, hx2, by rw [hexDist_symm]; exact hy1⟩
      · rcases hdiff with ⟨hx2, hc2⟩ | ⟨hx2, hc2⟩
        · exact ⟨x, y, hxin, hyin, hx2, hy2in, hy1⟩
        · exact ih y (by omega) hyin (Or.inr ⟨hy2in, hc2⟩)
  by_cases hc2 : inHex H2 H1.center
  · exact path_to_center (hexDist w H1.center) w rfl hw1 (Or.inr ⟨hw2, hc2⟩)
  · exact path_to_center (hexDist u H1.center) u rfl hu1 (Or.inl ⟨hu2, hc2⟩)

/-- Key geometric soundness lemma: if H1 is not contained in H2 and not disjoint from H2,
    there is a unit triangle in H1 \ H2 sharing a vertex with a unit triangle in H2. -/
theorem exists_boundary_tri_of_not_sub_and_inter (H1 H2 : Hex)
    (hnsub : ¬subHex H1 H2) (hndisj : ¬disjHex H1 H2) :
    ∃ t1 t2 : UnitTri, triInHex H1 t1 ∧ ¬triInHex H2 t1 ∧ triInHex H2 t2 ∧ triNeighbors t1 t2 := by
  have h1 : ∃ w, inHex H1 w ∧ ¬inHex H2 w :=
    Classical.byContradiction fun hall => hnsub ((subHex_iff_subset H1 H2).mpr fun p hp =>
      Classical.byContradiction fun hp2 => hall ⟨p, hp, hp2⟩)
  have h2 : ∃ u, inHex H1 u ∧ inHex H2 u :=
    Classical.byContradiction fun hall => hndisj ((disjHex_iff_disjoint H1 H2).mpr fun p hp =>
      hall ⟨p, hp⟩)
  obtain ⟨w, hw1, hw2⟩ := h1
  obtain ⟨u, hu1, hu2⟩ := h2
  obtain ⟨a, b, ha1, hb1, ha2, hb2, hab⟩ := exists_crossing_edge H1 H2 u w hu1 hu2 hw1 hw2
  obtain ⟨t1, ht1, ha_t1, hb_t1⟩ := exists_tri_of_edge_in_hex H1 a b ha1 hb1 hab
  obtain ⟨t2, ht2, ha_t2⟩ := exists_tri_of_vert_in_hex H2 a ha2
  refine ⟨t1, t2, ht1, ?_, ht2, ⟨a, ha_t1, ha_t2⟩⟩
  intro h12
  exact hb2 (h12 b hb_t1)

/-- Theorem A1 (Soundness): Any two hexagonal islands of any height function are compatible
    (nested or vertex-disjoint). -/
theorem island_compat (n : Nat) (hn : 1 ≤ n) (h : UnitTri → Int) (H1 H2 : Hex)
    (hi1 : isHexIsland n hn h H1) (hi2 : isHexIsland n hn h H2) :
    compatHex H1 H2 := by
  exact Classical.byContradiction fun hnc => by
    have hnsub12 : ¬subHex H1 H2 := fun x => hnc (Or.inl x)
    have hnsub21 : ¬subHex H2 H1 := fun x => hnc (Or.inr (Or.inl x))
    have hndisj12 : ¬disjHex H1 H2 := fun x => hnc (Or.inr (Or.inr x))
    have hndisj21 : ¬disjHex H2 H1 := fun x => hndisj12 (disjHex_symm x)
    obtain ⟨t1, s2, ht1_H1, ht1_nH2, hs2_H2, hnb1⟩ :=
      exists_boundary_tri_of_not_sub_and_inter H1 H2 hnsub12 hndisj12
    obtain ⟨t2, s1, ht2_H2, ht2_nH1, hs1_H1, hnb2⟩ :=
      exists_boundary_tri_of_not_sub_and_inter H2 H1 hnsub21 hndisj21
    have ht1_board : triInHex (boardHex n hn) t1 := fun v hv =>
      (subHex_iff_subset H1 (boardHex n hn)).mp hi1.1 v (ht1_H1 v hv)
    have ht2_board : triInHex (boardHex n hn) t2 := fun v hv =>
      (subHex_iff_subset H2 (boardHex n hn)).mp hi2.1 v (ht2_H2 v hv)
    have hlt1 : h t1 < h t2 := hi2.2 t2 t1 ht2_H2 ht1_board ht1_nH2
      ⟨s2, hs2_H2, let ⟨v, hv1, hv2⟩ := hnb1; ⟨v, hv2, hv1⟩⟩
    have hlt2 : h t2 < h t1 := hi1.2 t1 t2 ht1_H1 ht2_board ht2_nH1
      ⟨s1, hs1_H1, let ⟨v, hv1, hv2⟩ := hnb2; ⟨v, hv2, hv1⟩⟩
    omega

/-- Nesting-depth height function associated to a finite family of hexagons. -/
def depthHeight (L : List Hex) (t : UnitTri) : Int :=
  ((L.filter (fun H => triInHexBool H t)).length : Int)

/-- A laminar system of hexagons on H(n). -/
def isLaminarSystem (n : Nat) (hn : 1 ≤ n) (L : List Hex) : Prop :=
  L.Nodup ∧
  (∀ H ∈ L, subHex H (boardHex n hn)) ∧
  (∀ H1 ∈ L, ∀ H2 ∈ L, compatHex H1 H2)

theorem filter_length_lt_of_subset {α : Type} (L : List α) (p q : α → Bool)
    (hsub : ∀ x ∈ L, p x = true → q x = true)
    (hex : ∃ x ∈ L, p x = false ∧ q x = true) :
    (L.filter p).length < (L.filter q).length := by
  induction L with
  | nil => obtain ⟨x, hx, _⟩ := hex; simp at hx
  | cons a rest ih =>
    simp only [List.filter_cons]
    have hsub' : ∀ x ∈ rest, p x = true → q x = true :=
      fun x hx => hsub x (List.mem_cons_of_mem a hx)
    have hle_rest : ∀ (r : List α), (∀ x ∈ r, p x = true → q x = true) →
        (r.filter p).length ≤ (r.filter q).length := by
      intro r hr
      induction r with
      | nil => simp
      | cons b bs ihr =>
        simp only [List.filter_cons]
        have hr' : ∀ x ∈ bs, p x = true → q x = true := fun x hx => hr x (List.mem_cons_of_mem b hx)
        have hle := ihr hr'
        cases hp : p b with
        | false =>
          cases hq : q b with
          | false => exact hle
          | true => simp; omega
        | true =>
          have hq : q b = true := hr b (List.mem_cons_self ..) hp
          rw [hq]; simp; omega
    obtain ⟨x, hx, hpx, hqx⟩ := hex
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx_rest
    · rw [hpx, hqx]; simp
      have := hle_rest rest hsub'
      omega
    · have hlt := ih hsub' ⟨x, hx_rest, hpx, hqx⟩
      cases hp : p a with
      | false =>
        cases hq : q a with
        | false => exact hlt
        | true => simp; omega
      | true =>
        have hq : q a = true := hsub a (List.mem_cons_self ..) hp
        rw [hq]; simp; omega

/-- Theorem A2 (Realization): Every member of a laminar system L on H(n) is a hexagonal island
    of the explicit nesting-depth height function `depthHeight L`. -/
theorem laminar_realization (n : Nat) (hn : 1 ≤ n) (L : List Hex) (hL : isLaminarSystem n hn L) :
    ∀ H ∈ L, isHexIsland n hn (depthHeight L) H := by
  intro H hHL
  refine ⟨hL.2.1 H hHL, ?_⟩
  intro t1 t2 ht1 _ ht2_nH ⟨t', ht'_H, ⟨v, hv_t', hv_t2⟩⟩
  unfold depthHeight
  have hlt : (L.filter (fun K => triInHexBool K t2)).length <
             (L.filter (fun K => triInHexBool K t1)).length := by
    apply filter_length_lt_of_subset
    · intro K hKL hKt2
      rw [triInHexBool_eq_true] at hKt2 ⊢
      have hcomp := hL.2.2 K hKL H hHL
      rcases hcomp with hKH | hHK | hdisj
      · exfalso
        apply ht2_nH
        intro w hw
        exact (subHex_iff_subset K H).mp hKH w (hKt2 w hw)
      · intro w hw
        exact (subHex_iff_subset H K).mp hHK w (ht1 w hw)
      · exfalso
        exact (disjHex_iff_disjoint K H).mp hdisj v ⟨hKt2 v hv_t2, ht'_H v hv_t'⟩
    · refine ⟨H, hHL, ?_, (triInHexBool_eq_true H t1).mpr ht1⟩
      cases hb : triInHexBool H t2 with
      | false => rfl
      | true => exact absurd ((triInHexBool_eq_true H t2).mp hb) ht2_nH
  omega

/-! ## Section 3: Exact Vertex Enumeration & Counting v(r) = 3r² + 3r + 1 -/

def hexSize (r : Nat) : Nat := 3 * r * r + 3 * r + 1

theorem nodup_map {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ a b, f a = f b → a = b) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    have : b = a := hinj b a hfb
    subst this
    exact hl.1 hb

def intRange (a b : Int) : List Int :=
  if a ≤ b then
    (List.range (b - a + 1).toNat).map (fun (i : Nat) => a + (i : Int))
  else []

theorem mem_intRange (a b x : Int) : x ∈ intRange a b ↔ a ≤ x ∧ x ≤ b := by
  unfold intRange
  split
  · rename_i hab
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro ⟨hax, hxb⟩
      refine ⟨(x - a).toNat, ?_, ?_⟩ <;> omega
  · rename_i hnab
    simp; omega

theorem intRange_nodup (a b : Int) : (intRange a b).Nodup := by
  unfold intRange
  split
  · apply nodup_map
    · intro i j hij; omega
    · exact List.nodup_range
  · exact List.nodup_nil

theorem intRange_length (a b : Int) (h : a ≤ b) :
    (intRange a b).length = (b - a + 1).toNat := by
  unfold intRange
  rw [ite_eq_left h, List.length_map, List.length_range]

/-- Explicit enumeration of all vertices in the regular hexagon B(c, r). -/
def hexVerts (c : Pt) (r : Nat) : List Pt :=
  (intRange (-(r : Int)) (r : Int)).flatMap fun dx =>
    let yLo : Int := max (-(r : Int)) (-(r : Int) - dx)
    let yHi : Int := min (r : Int) ((r : Int) - dx)
    (intRange yLo yHi).map fun dy => (c.1 + dx, c.2 + dy)

theorem mem_hexVerts (c : Pt) (r : Nat) (p : Pt) :
    p ∈ hexVerts c r ↔ hexDist c p ≤ r := by
  unfold hexVerts
  simp only [List.mem_flatMap, List.mem_map, mem_intRange]
  constructor
  · rintro ⟨dx, ⟨hdx1, hdx2⟩, dy, ⟨hdy1, hdy2⟩, rfl⟩
    rw [hexDist_le_iff]
    simp only at *
    omega
  · intro hd
    rw [hexDist_le_iff] at hd
    refine ⟨p.1 - c.1, ⟨by omega, by omega⟩, p.2 - c.2, ⟨by omega, by omega⟩, ?_⟩
    rcases p with ⟨px, py⟩
    have h1 : c.1 + (px - c.1) = px := by omega
    have h2 : c.2 + (py - c.2) = py := by omega
    simp only [h1, h2]

theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    rw [List.nodup_cons] at hl
    rw [List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
    · apply ih hl.2
      · intro b hb; exact hf b (List.mem_cons_of_mem a hb)
      · intro b hb c hc hbc; exact hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc
    · intro x hxa y hyrest hxy
      subst hxy
      rw [List.mem_flatMap] at hyrest
      obtain ⟨b, hb, hxb⟩ := hyrest
      have hab : a ≠ b := fun h => hl.1 (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab x hxa hxb

theorem hexVerts_nodup (c : Pt) (r : Nat) : (hexVerts c r).Nodup := by
  unfold hexVerts
  apply nodup_flatMap (intRange_nodup _ _)
  · intro dx _
    apply nodup_map
    · intro y1 y2 hy
      have h2 : c.2 + y1 = c.2 + y2 := congrArg Prod.snd hy
      omega
    · exact intRange_nodup _ _
  · intro dx1 _ dx2 _ hne p hp1 hp2
    simp only [List.mem_map] at hp1 hp2
    obtain ⟨y1, _, rfl⟩ := hp1
    obtain ⟨y2, _, heq⟩ := hp2
    have h1 : c.1 + dx2 = c.1 + dx1 := congrArg Prod.fst heq
    apply hne; omega

theorem hexVerts_length (c : Pt) (r : Nat) : (hexVerts c r).length = hexSize r := by
  unfold hexVerts hexSize
  rw [List.length_flatMap]
  have hmap : ((intRange (-(r : Int)) (r : Int)).map fun dx =>
      ((intRange (max (-(r : Int)) (-(r : Int) - dx)) (min (r : Int) ((r : Int) - dx))).map
        fun dy => (c.1 + dx, c.2 + dy)).length) =
      (List.range (2 * r + 1)).map (fun (i : Nat) => 2 * r + 1 - ((i : Int) - (r : Int)).natAbs) := by
    unfold intRange
    have hle : -(r : Int) ≤ (r : Int) := by omega
    rw [ite_eq_left hle, List.map_map]
    have hlen : ((r : Int) - -(r : Int) + 1).toNat = 2 * r + 1 := by omega
    rw [hlen]
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply, List.length_map]
    have hhi : i < 2 * r + 1 := List.mem_range.mp hi
    have hdx_le : max (-(r : Int)) (-(r : Int) - (-(r : Int) + (i : Int))) ≤
        min (r : Int) ((r : Int) - (-(r : Int) + (i : Int))) := by omega
    rw [ite_eq_left hdx_le, List.length_map, List.length_range]
    omega
  rw [hmap]
  have hsum : ∀ k : Nat,
      ((List.range (2 * k + 1)).map (fun (i : Nat) => 2 * k + 1 - ((i : Int) - (k : Int)).natAbs)).sum =
      3 * k * k + 3 * k + 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hr : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [hr, List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have hmid : ((List.range (2 * k + 1)).map
          ((fun (i : Nat) => 2 * k + 1 + 1 + 1 - ((i : Int) - ((k + 1 : Nat) : Int)).natAbs) ∘ Nat.succ)) =
          (List.range (2 * k + 1)).map (fun (i : Nat) => (2 * k + 1 - ((i : Int) - (k : Int)).natAbs) + 2) := by
        apply List.map_congr_left
        intro i hi
        have hhi := List.mem_range.mp hi
        simp only [Function.comp_apply]
        omega
      rw [hmid]
      have hsum_add : ∀ (l : List Nat) (f : Nat → Nat),
          (l.map (fun i => f i + 2)).sum = (l.map f).sum + 2 * l.length := by
        intro l f
        induction l with
        | nil => simp
        | cons a rest ihr => simp [ihr]; omega
      rw [hsum_add, List.length_range, ih]
      have h0 : 2 * k + 1 + 1 + 1 - ((0 : Int) - ((k + 1 : Nat) : Int)).natAbs = k + 2 := by omega
      have hlast : 2 * k + 1 + 1 + 1 - ((((2 * k + 2 : Nat) : Int) - ((k + 1 : Nat) : Int)).natAbs) = k + 2 := by omega
      have hnat : 3 * (k + 1) * (k + 1) + 3 * (k + 1) + 1 = 3 * k * k + 9 * k + 7 := by
        have h1 : 3 * (k + 1) = 3 * k + 3 := by omega
        rw [h1, Nat.mul_add, Nat.add_mul]
        omega
      omega
  exact hsum r

/-! ## Section 4: Hexagonal Uncovered Vertex Lemma & Sharp Upper Bound -/

theorem nodup_filter {α : Type} (p : α → Bool) {l : List α} (hl : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filter_cons]
    cases hp : p a with
    | false => exact ih hl.2
    | true =>
      simp only [ite_true, List.nodup_cons]
      refine ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ih hl.2⟩

/-- General counting lemma: a nodup list whose elements all lie in `B` has length ≤ `B.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
  intro A
  induction A with
  | nil => intro B _ _; simp
  | cons a rest ih =>
    intro B hnd hsub
    rw [List.nodup_cons] at hnd
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (B.erase a) hnd.2 hsub'
    have herase : (B.erase a).length + 1 = B.length := by
      rw [List.length_erase_of_mem haB]
      have hpos : 0 < B.length := List.length_pos_of_mem haB
      omega
    simp only [List.length_cons]
    omega

/-- Disjoint sub-hexagons of H(n) plus uncovered vertices in H(n) have total count ≤ hexSize n. -/
theorem disj_hex_and_uncovered_le (n : Nat) (hn : 1 ≤ n) (S : List Hex) (U : List Pt)
    (hSnd : S.Nodup)
    (hSsub : ∀ H ∈ S, subHex H (boardHex n hn))
    (hSdisj : ∀ H1 ∈ S, ∀ H2 ∈ S, H1 ≠ H2 → disjHex H1 H2)
    (hUnd : U.Nodup)
    (hUin : ∀ p ∈ U, inHex (boardHex n hn) p)
    (hUuncov : ∀ p ∈ U, ∀ H ∈ S, ¬inHex H p) :
    (S.map (fun H => hexSize H.radius)).sum + U.length ≤ hexSize n := by
  let coveredPts := S.flatMap (fun H => hexVerts H.center H.radius)
  have hcov_nd : coveredPts.Nodup := by
    apply nodup_flatMap hSnd
    · intro H _; exact hexVerts_nodup H.center H.radius
    · intro H1 h1 H2 h2 hne p hp1 hp2
      rw [mem_hexVerts] at hp1 hp2
      exact (disjHex_iff_disjoint H1 H2).mp (hSdisj H1 h1 H2 h2 hne) p ⟨hp1, hp2⟩
  have hall_nd : (coveredPts ++ U).Nodup := by
    rw [List.nodup_append]
    refine ⟨hcov_nd, hUnd, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rw [List.mem_flatMap] at hx
    obtain ⟨H, hHS, hxH⟩ := hx
    rw [mem_hexVerts] at hxH
    exact hUuncov x hy H hHS hxH
  have hall_sub : ∀ p ∈ coveredPts ++ U, p ∈ hexVerts (0, 0) n := by
    intro p hp
    rw [List.mem_append] at hp
    rw [mem_hexVerts]
    rcases hp with hp | hp
    · rw [List.mem_flatMap] at hp
      obtain ⟨H, hHS, hpH⟩ := hp
      rw [mem_hexVerts] at hpH
      exact (subHex_iff_subset H (boardHex n hn)).mp (hSsub H hHS) p hpH
    · exact hUin p hp
  have hle := nodup_length_le_of_subset (coveredPts ++ U) (hexVerts (0, 0) n) hall_nd hall_sub
  rw [List.length_append, hexVerts_length] at hle
  have hcov_len : coveredPts.length = (S.map (fun H => hexSize H.radius)).sum := by
    unfold coveredPts
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro H _
    exact hexVerts_length H.center H.radius
  omega

/-- Side point `t` (0 ≤ t ≤ n) on side `j` (0 ≤ j < 6) of `H(n)`. -/
def sidePt (n : Nat) (j : Nat) (t : Nat) : Pt :=
  rotPow j ((n : Int) - (t : Int), (t : Int))

def cornerPt (n : Nat) (j : Nat) : Pt :=
  sidePt n j 0

theorem sidePt_in_board (n : Nat) (hn : 1 ≤ n) (j t : Nat) (ht : t ≤ n) :
    inHex (boardHex n hn) (sidePt n j t) := by
  unfold inHex boardHex sidePt
  rw [← rotPow_origin j, hexDist_rotPow]
  rw [hexDist_le_iff]
  simp only
  omega

theorem sidePt_dist_origin (n : Nat) (j t : Nat) (ht : t ≤ n) :
    hexDist (0, 0) (sidePt n j t) = n := by
  unfold sidePt
  rw [← rotPow_origin j, hexDist_rotPow]
  unfold hexDist
  simp only
  omega

theorem sidePt_end (n : Nat) (j : Nat) : sidePt n j n = cornerPt n (j + 1) := by
  unfold sidePt cornerPt
  have h0 : ((n : Int) - (n : Int), (n : Int)) = rot ((n : Int) - (0 : Int), (0 : Int)) := by
    unfold rot; simp
  rw [h0]
  have hcomm : ∀ k p, rotPow k (rot p) = rot (rotPow k p) := by
    intro k
    induction k with
    | zero => intro p; rfl
    | succ k ih => intro p; simp only [rotPow, ih]
  rw [hcomm]
  rfl

theorem rot6 (p : Pt) : rotPow 6 p = p := by
  rcases p with ⟨x, y⟩
  simp only [rotPow, rot]
  ext <;> omega

theorem rotPow_add (a b : Nat) (p : Pt) : rotPow (a + b) p = rotPow a (rotPow b p) := by
  induction a with
  | zero => simp [rotPow]
  | succ a ih => rw [Nat.succ_add, rotPow, rotPow, ih]

theorem rotPow_add6 (k : Nat) (p : Pt) : rotPow (k + 6) p = rotPow k p := by
  rw [rotPow_add, rot6]

theorem rotPow_mod6 (m : Nat) (p : Pt) : rotPow (m % 6) p = rotPow m p := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 6
    · rw [Nat.mod_eq_of_lt hm]
    · have hstep : m = (m - 6) + 6 := by omega
      have hmod : m % 6 = (m - 6) % 6 := by omega
      calc rotPow (m % 6) p = rotPow ((m - 6) % 6) p := by rw [hmod]
        _ = rotPow (m - 6) p := ih (m - 6) (by omega)
        _ = rotPow ((m - 6) + 6) p := (rotPow_add6 (m - 6) p).symm
        _ = rotPow m p := by rw [← hstep]

theorem rotPow_inv_left (j : Nat) (p : Pt) : rotPow ((6 - j % 6) % 6) (rotPow j p) = p := by
  rw [← rotPow_add, ← rotPow_mod6]
  have hmod : ((6 - j % 6) % 6 + j) % 6 = 0 := by omega
  rw [hmod]; rfl

theorem rotPow_inv_right (j : Nat) (p : Pt) : rotPow j (rotPow ((6 - j % 6) % 6) p) = p := by
  rw [← rotPow_add, ← rotPow_mod6]
  have hmod : (j + (6 - j % 6) % 6) % 6 = 0 := by omega
  rw [hmod]; rfl

theorem sidePt_mod6 (n j t : Nat) : sidePt n (j % 6) t = sidePt n j t := by
  unfold sidePt; exact rotPow_mod6 j _

/-- Rotate a hexagon by `k` steps of 60 degrees. -/
def rotHex (k : Nat) (H : Hex) : Hex :=
  ⟨rotPow k H.center, H.radius, H.radius_pos⟩

theorem inHex_rotHex (k : Nat) (H : Hex) (p : Pt) :
    inHex (rotHex k H) (rotPow k p) ↔ inHex H p := by
  unfold inHex rotHex
  simp only [hexDist_rotPow]

theorem subHex_rotHex_board (n : Nat) (hn : 1 ≤ n) (k : Nat) (H : Hex) :
    subHex (rotHex k H) (boardHex n hn) ↔ subHex H (boardHex n hn) := by
  unfold subHex rotHex boardHex
  simp only
  rw [← rotPow_origin k, hexDist_rotPow, rotPow_origin]

theorem disjHex_rotHex (k : Nat) (H1 H2 : Hex) :
    disjHex (rotHex k H1) (rotHex k H2) ↔ disjHex H1 H2 := by
  unfold disjHex rotHex
  simp only [hexDist_rotPow]

/-- Key algebraic lemma on side 0: if `H ⊆ H(n)` covers `sidePt n 0 t` (t < n), then
    `H` also contains the interior point `(n - t - 1, t)`. -/
theorem side0_left_forces_interior (n : Nat) (hn : 1 ≤ n) (H : Hex) (t : Nat)
    (hsub : subHex H (boardHex n hn)) (_ht : t < n) (hin : inHex H (sidePt n 0 t)) :
    inHex H ((n : Int) - (t : Int) - 1, (t : Int)) := by
  unfold subHex boardHex at hsub
  simp only at hsub
  have hc0 : hexDist (0, 0) H.center ≤ n - H.radius := by rw [hexDist_symm]; omega
  rw [hexDist_le_iff] at hc0
  unfold inHex sidePt rotPow at hin
  unfold inHex
  rw [hexDist_le_iff] at hin ⊢
  have hpos := H.radius_pos
  simp only at hc0 hin ⊢
  omega

/-- Symmetric lemma on side 0: if `H ⊆ H(n)` covers `sidePt n 0 (t + 1)` (t < n), then
    `H` also contains the interior point `(n - t - 1, t)`. -/
theorem side0_right_forces_interior (n : Nat) (hn : 1 ≤ n) (H : Hex) (t : Nat)
    (hsub : subHex H (boardHex n hn)) (_ht : t < n) (hin : inHex H (sidePt n 0 (t + 1))) :
    inHex H ((n : Int) - (t : Int) - 1, (t : Int)) := by
  unfold subHex boardHex at hsub
  simp only at hsub
  have hc0 : hexDist (0, 0) H.center ≤ n - H.radius := by rw [hexDist_symm]; omega
  rw [hexDist_le_iff] at hc0
  unfold inHex sidePt rotPow at hin
  unfold inHex
  rw [hexDist_le_iff] at hin ⊢
  have hpos := H.radius_pos
  simp only at hc0 hin ⊢
  omega

/-- Adjacent Boundary Lemma (all 6 sides): two disjoint sub-hexagons of H(n) cannot cover
    adjacent vertices on the same side. -/
theorem adj_side_same (n : Nat) (hn : 1 ≤ n) (H1 H2 : Hex) (j t : Nat)
    (hsub1 : subHex H1 (boardHex n hn)) (hsub2 : subHex H2 (boardHex n hn))
    (ht : t < n)
    (hin1 : inHex H1 (sidePt n j t)) (hin2 : inHex H2 (sidePt n j (t + 1))) :
    ¬disjHex H1 H2 := by
  let k := (6 - j % 6) % 6
  have h1' : inHex (rotHex k H1) (sidePt n 0 t) := by
    have := (inHex_rotHex k H1 (sidePt n j t)).mpr hin1
    unfold sidePt at this ⊢
    rw [rotPow_inv_left] at this
    exact this
  have h2' : inHex (rotHex k H2) (sidePt n 0 (t + 1)) := by
    have := (inHex_rotHex k H2 (sidePt n j (t + 1))).mpr hin2
    unfold sidePt at this ⊢
    rw [rotPow_inv_left] at this
    exact this
  have hs1' : subHex (rotHex k H1) (boardHex n hn) := (subHex_rotHex_board n hn k H1).mpr hsub1
  have hs2' : subHex (rotHex k H2) (boardHex n hn) := (subHex_rotHex_board n hn k H2).mpr hsub2
  have w1 := side0_left_forces_interior n hn (rotHex k H1) t hs1' ht h1'
  have w2 := side0_right_forces_interior n hn (rotHex k H2) t hs2' ht h2'
  intro hdisj
  have hdisj' := (disjHex_rotHex k H1 H2).mpr hdisj
  exact (disjHex_iff_disjoint (rotHex k H1) (rotHex k H2)).mp hdisj' _ ⟨w1, w2⟩

/-- Corner Lemma at corner 0: if `H1, H2 ⊆ H(n)` cover the two boundary neighbors
    `(n-1, 1)` and `(n, -1)` of corner `(n, 0)` and are disjoint or equal, then `(n, 0)` is covered. -/
theorem corner0_neighbors_force_corner (n : Nat) (hn : 2 ≤ n) (H1 H2 : Hex)
    (hsub1 : subHex H1 (boardHex n (by omega))) (hsub2 : subHex H2 (boardHex n (by omega)))
    (hin1 : inHex H1 (sidePt n 0 1)) (hin2 : inHex H2 (sidePt n 5 (n - 1)))
    (hndisj : H1 = H2 ∨ disjHex H1 H2) :
    inHex H1 (cornerPt n 0) := by
  have w1 : inHex H1 ((n : Int) - 1, 0) := by
    have := side0_right_forces_interior n (by omega) H1 0 hsub1 (by omega) hin1
    have heq : ((n : Int) - (0 : Nat) - 1, ((0 : Nat) : Int)) = ((n : Int) - 1, 0) := by
      ext <;> simp
    rw [heq] at this; exact this
  have hs5 : sidePt n 5 (n - 1) = ((n : Int), -1) := by
    unfold sidePt; simp only [rotPow, rot]; ext <;> omega
  rw [hs5] at hin2
  have w2 : inHex H2 ((n : Int) - 1, 0) := by
    unfold subHex boardHex at hsub2; simp only at hsub2
    have hc2 : hexDist (0, 0) H2.center ≤ n - H2.radius := by rw [hexDist_symm]; omega
    rw [hexDist_le_iff] at hc2
    unfold inHex at hin2 ⊢; rw [hexDist_le_iff] at hin2 ⊢
    have hpos := H2.radius_pos
    simp only at hc2 hin2 ⊢; omega
  have heq : H1 = H2 := by
    rcases hndisj with h | hd
    · exact h
    · exact absurd ⟨w1, w2⟩ ((disjHex_iff_disjoint H1 H2).mp hd _)
  subst heq
  unfold subHex boardHex at hsub1; simp only at hsub1
  have hc1 : hexDist (0, 0) H1.center ≤ n - H1.radius := by rw [hexDist_symm]; omega
  rw [hexDist_le_iff] at hc1
  unfold inHex sidePt rotPow at hin1
  unfold inHex at hin2
  unfold inHex cornerPt sidePt rotPow
  rw [hexDist_le_iff] at hin1 hin2 ⊢
  simp only at hc1 hin1 hin2 ⊢
  omega

/-- A single hexagon `H ⊆ H(n)` covering two points `t1, t2` on side `j` has `|t1 - t2| ≤ H.radius`. -/
theorem side_span_le_radius (n : Nat) (hn : 1 ≤ n) (H : Hex) (j t1 t2 : Nat)
    (hsub : subHex H (boardHex n hn)) (_ht1 : t1 ≤ n) (_ht2 : t2 ≤ n)
    (h1 : inHex H (sidePt n j t1)) (h2 : inHex H (sidePt n j t2)) :
    t1 ≤ t2 + H.radius ∧ t2 ≤ t1 + H.radius := by
  let k := (6 - j % 6) % 6
  have h1' : inHex (rotHex k H) (sidePt n 0 t1) := by
    have := (inHex_rotHex k H (sidePt n j t1)).mpr h1
    unfold sidePt at this ⊢; rw [rotPow_inv_left] at this; exact this
  have h2' : inHex (rotHex k H) (sidePt n 0 t2) := by
    have := (inHex_rotHex k H (sidePt n j t2)).mpr h2
    unfold sidePt at this ⊢; rw [rotPow_inv_left] at this; exact this
  have hs' : subHex (rotHex k H) (boardHex n hn) := (subHex_rotHex_board n hn k H).mpr hsub
  unfold subHex boardHex at hs'; simp only at hs'
  have hc0 : hexDist (0, 0) (rotHex k H).center ≤ n - (rotHex k H).radius := by rw [hexDist_symm]; omega
  rw [hexDist_le_iff] at hc0
  unfold inHex sidePt rotPow at h1' h2'
  rw [hexDist_le_iff] at h1' h2'
  simp only [rotHex] at hc0 h1' h2'
  omega

/-- If `S` has ≥ 2 disjoint proper sub-hexagons of `H(n)`, every `H ∈ S` has radius ≤ `n - 2`. -/
theorem proper_disj_radius_le (n : Nat) (hn : 1 ≤ n) (S : List Hex)
    (hSnd : S.Nodup)
    (hSsub : ∀ H ∈ S, subHex H (boardHex n hn))
    (hSprop : ∀ H ∈ S, H.radius < n)
    (hSdisj : ∀ H1 ∈ S, ∀ H2 ∈ S, H1 ≠ H2 → disjHex H1 H2)
    (hlen : 2 ≤ S.length) :
    ∀ H ∈ S, H.radius + 2 ≤ n := by
  intro H hHS
  -- Pick another H2 ∈ S distinct from H
  have hex2 : ∃ H2 ∈ S, H2 ≠ H := by
    cases S with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b bs =>
        rw [List.nodup_cons] at hSnd
        by_cases ha : a = H
        · refine ⟨b, List.mem_cons_of_mem a (List.mem_cons_self ..), ?_⟩
          intro hba; apply hSnd.1; rw [ha, ← hba]; exact List.mem_cons_self ..
        · exact ⟨a, List.mem_cons_self .., ha⟩
  obtain ⟨H2, hH2S, hne⟩ := hex2
  have hd := hSdisj H hHS H2 hH2S (Ne.symm hne)
  have hs1 := hSsub H hHS
  have hs2 := hSsub H2 hH2S
  unfold disjHex at hd; unfold subHex boardHex at hs1 hs2
  simp only at hs1 hs2
  have htri := hexDist_triangle H.center (0, 0) H2.center
  rw [hexDist_symm (0, 0) H2.center] at htri
  have hp2 := H2.radius_pos
  have hlt := hSprop H hHS
  omega

/-- On any side `j` of `H(n)` (n ≥ 3), if all `H ∈ S` have radius ≤ n - 2 and either endpoint
    `cornerPt n j` or `cornerPt n (j+1)` is covered, then some interior vertex `sidePt n j t`
    (1 ≤ t ≤ n - 1) is uncovered. -/
theorem side_has_uncov_interior (n : Nat) (hn : 3 ≤ n) (S : List Hex)
    (hSsub : ∀ H ∈ S, subHex H (boardHex n (by omega)))
    (hSrad : ∀ H ∈ S, H.radius + 2 ≤ n)
    (hSdisj : ∀ H1 ∈ S, ∀ H2 ∈ S, H1 ≠ H2 → disjHex H1 H2)
    (j : Nat)
    (hend : (∃ H ∈ S, inHex H (sidePt n j 0)) ∨ (∃ H ∈ S, inHex H (sidePt n j n))) :
    ∃ t, 1 ≤ t ∧ t ≤ n - 1 ∧ ∀ H ∈ S, ¬inHex H (sidePt n j t) := by
  exact Classical.byContradiction fun hnone => by
    have hall : ∀ t, 1 ≤ t → t ≤ n - 1 → ∃ H ∈ S, inHex H (sidePt n j t) := by
      intro t ht1 ht2
      exact Classical.byContradiction fun h => hnone ⟨t, ht1, ht2, fun H hHS hin => h ⟨H, hHS, hin⟩⟩
    -- Induction: all consecutive covered vertices belong to the SAME hexagon!
    have same_chain : ∀ (a b : Nat) (H : Hex), H ∈ S → a ≤ b → b ≤ n →
        inHex H (sidePt n j a) →
        (∀ t, a ≤ t → t ≤ b → ∃ K ∈ S, inHex K (sidePt n j t)) →
        inHex H (sidePt n j b) := by
      intro a b H hHS hab hbn ha hcov
      induction b with
      | zero => have : a = 0 := by omega
                subst this; exact ha
      | succ b ih =>
        by_cases hab' : a = b + 1
        · subst hab'; exact ha
        · have hprev := ih (by omega) (by omega) (fun t ht1 ht2 => hcov t ht1 (by omega))
          obtain ⟨K, hKS, hKin⟩ := hcov (b + 1) (by omega) (Nat.le_refl _)
          have hnd := adj_side_same n (by omega) H K j b (hSsub H hHS) (hSsub K hKS) (by omega) hprev hKin
          have heq : H = K := Classical.byContradiction fun hne => hnd (hSdisj H hHS K hKS hne)
          subst heq; exact hKin
    rcases hend with ⟨H, hHS, h0⟩ | ⟨H, hHS, hn_cov⟩
    · have hcov : ∀ t, 0 ≤ t → t ≤ n - 1 → ∃ K ∈ S, inHex K (sidePt n j t) := by
        intro t _ ht2
        by_cases ht0 : t = 0
        · subst ht0; exact ⟨H, hHS, h0⟩
        · exact hall t (by omega) ht2
      have hlast := same_chain 0 (n - 1) H hHS (by omega) (by omega) h0 hcov
      have hspan := side_span_le_radius n (by omega) H j 0 (n - 1) (hSsub H hHS) (by omega) (by omega) h0 hlast
      have hrad := hSrad H hHS
      omega
    · obtain ⟨H1, hH1S, h1⟩ := hall 1 (by omega) (by omega)
      have hcov : ∀ t, 1 ≤ t → t ≤ n → ∃ K ∈ S, inHex K (sidePt n j t) := by
        intro t ht1 ht2
        by_cases htn : t = n
        · subst htn; exact ⟨H, hHS, hn_cov⟩
        · exact hall t ht1 (by omega)
      have hlast := same_chain 1 n H1 hH1S (by omega) (Nat.le_refl _) h1 hcov
      have hspan := side_span_le_radius n (by omega) H1 j 1 n (hSsub H1 hH1S) (by omega) (Nat.le_refl _) h1 hlast
      have hrad := hSrad H1 hH1S
      omega

/-- Pure boolean 6-cycle lemma: if a 6-cycle has between 1 and 5 uncovered vertices, then
    (# uncovered vertices) + (# edges with at least one covered endpoint) ≥ 7. -/
theorem cycle6_count_ge_7 (c0 c1 c2 c3 c4 c5 : Bool)
    (h1 : 1 ≤ ([c0, c1, c2, c3, c4, c5].filter (fun b => !b)).length)
    (h5 : ([c0, c1, c2, c3, c4, c5].filter (fun b => !b)).length ≤ 5) :
    7 ≤ ([c0, c1, c2, c3, c4, c5].filter (fun b => !b)).length +
        ([c0 || c1, c1 || c2, c2 || c3, c3 || c4, c4 || c5, c5 || c0].filter (fun b => b)).length := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;> simp at h1 h5 ⊢

/-- Boundary enumeration: all `6 * n` boundary vertices of `H(n)` partitioned into 6 arcs. -/
def bdyPts (n : Nat) : List Pt :=
  (List.range 6).flatMap fun j =>
    (List.range n).map fun t => sidePt n j t

theorem sidePt_inj (n : Nat) (hn : 1 ≤ n) (j1 j2 t1 t2 : Nat)
    (hj1 : j1 < 6) (hj2 : j2 < 6) (ht1 : t1 < n) (ht2 : t2 < n)
    (heq : sidePt n j1 t1 = sidePt n j2 t2) : j1 = j2 ∧ t1 = t2 := by
  -- Check all 36 pairs (j1, j2) using explicit coordinates of rotPow j ((n-t, t))!
  unfold sidePt at heq
  have hcases1 : j1 = 0 ∨ j1 = 1 ∨ j1 = 2 ∨ j1 = 3 ∨ j1 = 4 ∨ j1 = 5 := by omega
  have hcases2 : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3 ∨ j2 = 4 ∨ j2 = 5 := by omega
  rcases hcases1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hcases2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp only [rotPow, rot, Prod.mk.injEq] at heq; omega)

theorem bdyPts_nodup (n : Nat) (hn : 1 ≤ n) : (bdyPts n).Nodup := by
  unfold bdyPts
  apply nodup_flatMap List.nodup_range
  · intro j hj
    apply nodup_map
    · intro t1 t2 heq
      -- Wait: nodup_map needs injectivity on ALL Nat, not just < n!
      -- Use sidePt directly on rotPow j:
      unfold sidePt at heq
      have hdist := congrArg (fun p => hexDist (rotPow j (n, 0)) p) heq
      rw [hexDist_rotPow, hexDist_rotPow] at hdist
      unfold hexDist at hdist
      simp only at hdist
      omega
    · exact List.nodup_range
  · intro j1 hj1 j2 hj2 hne p hp1 hp2
    rw [List.mem_range] at hj1 hj2
    rw [List.mem_map] at hp1 hp2
    obtain ⟨t1, ht1, rfl⟩ := hp1
    obtain ⟨t2, ht2, heq⟩ := hp2
    rw [List.mem_range] at ht1 ht2
    exact hne (sidePt_inj n hn j1 j2 t1 t2 hj1 hj2 ht1 ht2 heq.symm).1

theorem mem_bdyPts (n : Nat) (j t : Nat) (hj : j < 6) (ht : t < n) :
    sidePt n j t ∈ bdyPts n := by
  unfold bdyPts
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  rw [List.mem_map]
  exact ⟨t, List.mem_range.mpr ht, rfl⟩

theorem bdyPts_in_board (n : Nat) (hn : 1 ≤ n) (p : Pt) (hp : p ∈ bdyPts n) :
    inHex (boardHex n hn) p := by
  unfold bdyPts at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨j, _, hp⟩ := hp
  rw [List.mem_map] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rw [List.mem_range] at ht
  exact sidePt_in_board n hn j t (by omega)

/-- Corner hexagon center characterization: if `H ⊆ H(n)` covers `cornerPt n j`, then
    `H.center = rotPow j (n - H.radius, 0)`. -/
theorem corner_hex_center (n : Nat) (hn : 1 ≤ n) (H : Hex) (j : Nat)
    (hsub : subHex H (boardHex n hn)) (hin : inHex H (cornerPt n j)) :
    H.center = rotPow j ((n : Int) - (H.radius : Int), 0) := by
  let k := (6 - j % 6) % 6
  have hin' : inHex (rotHex k H) ((n : Int), 0) := by
    have := (inHex_rotHex k H (cornerPt n j)).mpr hin
    unfold cornerPt sidePt at this
    rw [rotPow_inv_left] at this
    have h0 : ((n : Int) - ((0 : Nat) : Int), ((0 : Nat) : Int)) = ((n : Int), 0) := by simp
    rw [h0] at this; exact this
  have hs' : subHex (rotHex k H) (boardHex n hn) := (subHex_rotHex_board n hn k H).mpr hsub
  unfold subHex boardHex at hs'; simp only [rotHex] at hs'
  have hc0 : hexDist (0, 0) (rotHex k H).center ≤ n - H.radius := by
    rw [hexDist_symm]; simp only [rotHex]; omega
  rw [hexDist_le_iff] at hc0
  unfold inHex at hin'; rw [hexDist_le_iff] at hin'
  simp only [rotHex] at hc0 hin'
  have hck : rotPow k H.center = ((n : Int) - (H.radius : Int), 0) := by
    rcases h : rotPow k H.center with ⟨cx, cy⟩
    rw [h] at hc0 hin'
    simp only at hc0 hin'
    ext <;> omega
  calc H.center = rotPow j (rotPow k H.center) := (rotPow_inv_right j H.center).symm
    _ = rotPow j ((n : Int) - (H.radius : Int), 0) := by rw [hck]

/-- When all 6 corners are covered and side `j` has ONLY 1 uncovered interior vertex,
    the two corner hexagons `H1` (at corner `j`) and `H2` (at corner `j+1`) satisfy
    `H1.radius + H2.radius = n - 2` and `min H1.radius H2.radius = 1`. -/
theorem exact_one_gap_side (n : Nat) (hn : 3 ≤ n) (S : List Hex) (j : Nat)
    (hSsub : ∀ H ∈ S, subHex H (boardHex n (by omega)))
    (hSrad : ∀ H ∈ S, H.radius + 2 ≤ n)
    (hSdisj : ∀ H1 ∈ S, ∀ H2 ∈ S, H1 ≠ H2 → disjHex H1 H2)
    (H1 H2 : Hex) (hH1 : H1 ∈ S) (hH2 : H2 ∈ S)
    (hc1 : inHex H1 (sidePt n j 0)) (hc2 : inHex H2 (sidePt n j n))
    (huniq : ∀ t1 t2, 1 ≤ t1 → t1 ≤ n - 1 → 1 ≤ t2 → t2 ≤ n - 1 →
      (∀ H ∈ S, ¬inHex H (sidePt n j t1)) → (∀ H ∈ S, ¬inHex H (sidePt n j t2)) → t1 = t2) :
    H1.radius + H2.radius + 2 = n ∧ (H1.radius = 1 ∨ H2.radius = 1) := by
  have h1c := corner_hex_center n (by omega) H1 j (hSsub H1 hH1) hc1
  have h2c : H2.center = rotPow (j + 1) ((n : Int) - (H2.radius : Int), 0) := by
    rw [sidePt_end] at hc2
    exact corner_hex_center n (by omega) H2 (j + 1) (hSsub H2 hH2) hc2
  -- First, H1 ≠ H2 because H1.radius + 2 ≤ n so H1 can't cover both 0 and n!
  have hne : H1 ≠ H2 := by
    intro heq; subst heq
    have hsp := side_span_le_radius n (by omega) H1 j 0 n (hSsub H1 hH1) (by omega) (Nat.le_refl _) hc1 hc2
    have hr := hSrad H1 hH1
    omega
  have hdisj12 := hSdisj H1 hH1 H2 hH2 hne
  -- Compute which points of side j are in H1 and H2!
  have hin1_iff : ∀ t ≤ n, inHex H1 (sidePt n j t) ↔ t ≤ H1.radius := by
    intro t ht
    unfold inHex sidePt; rw [h1c, hexDist_rotPow]; unfold hexDist; simp only; omega
  have hin2_iff : ∀ t ≤ n, inHex H2 (sidePt n j t) ↔ n - H2.radius ≤ t := by
    intro t ht
    unfold inHex sidePt; rw [h2c]
    have h2' : rotPow (j + 1) ((n : Int) - (H2.radius : Int), 0) =
        rotPow j (0, (n : Int) - (H2.radius : Int)) := by
      have hcomm : ∀ k p, rotPow k (rot p) = rot (rotPow k p) := by
        intro k; induction k with | zero => intro p; rfl | succ k ih => intro p; simp only [rotPow, ih]
      have hrot0 : rot ((n : Int) - (H2.radius : Int), 0) = (0, (n : Int) - (H2.radius : Int)) := by
        unfold rot; simp
      rw [← hrot0, hcomm]; rfl
    rw [h2', hexDist_rotPow]; unfold hexDist; simp only; omega
  -- So t = H1.radius + 1 is NOT in H1, and t = n - H2.radius - 1 is NOT in H2!
  -- By adj_side_same, t = H1.radius + 1 CANNOT be covered by any K ∈ S (since H1 covers H1.radius,
  -- if K covered H1.radius + 1 then K = H1, contradiction!).
  have hgap1 : ∀ K ∈ S, ¬inHex K (sidePt n j (H1.radius + 1)) := by
    intro K hKS hKin
    have hcov_r := (hin1_iff H1.radius (by have := hSrad H1 hH1; omega)).mpr (Nat.le_refl _)
    have hnd := adj_side_same n (by omega) H1 K j H1.radius (hSsub H1 hH1) (hSsub K hKS)
      (by have := hSrad H1 hH1; omega) hcov_r hKin
    have heq : H1 = K := Classical.byContradiction fun hne' => hnd (hSdisj H1 hH1 K hKS hne')
    subst heq
    have := (hin1_iff (H1.radius + 1) (by have := hSrad H1 hH1; omega)).mp hKin
    omega
  have hgap2 : ∀ K ∈ S, ¬inHex K (sidePt n j (n - H2.radius - 1)) := by
    intro K hKS hKin
    have hcov_r := (hin2_iff (n - H2.radius) (by omega)).mpr (Nat.le_refl _)
    have hstep : n - H2.radius - 1 + 1 = n - H2.radius := by have := hSrad H2 hH2; omega
    have hnd := adj_side_same n (by omega) K H2 j (n - H2.radius - 1) (hSsub K hKS) (hSsub H2 hH2)
      (by have := hSrad H2 hH2; omega) hKin (by rw [hstep]; exact hcov_r)
    have heq : K = H2 := Classical.byContradiction fun hne' => hnd (hSdisj K hKS H2 hH2 hne')
    rw [heq] at hKin
    have := (hin2_iff (n - H2.radius - 1) (by omega)).mp hKin
    have := H2.radius_pos; have := hSrad H2 hH2; omega
  have hr1_pos := H1.radius_pos
  have hr2_pos := H2.radius_pos
  have hr1_ub := hSrad H1 hH1
  have hr2_ub := hSrad H2 hH2
  have heq_gap := huniq (H1.radius + 1) (n - H2.radius - 1) (by omega) (by omega) (by omega) (by omega) hgap1 hgap2
  have hsum : H1.radius + H2.radius + 2 = n := by omega
  -- Now compute hexDist H1.center H2.center!
  have hdist12 : hexDist H1.center H2.center = max (n - H1.radius) (n - H2.radius) := by
    rw [h1c, h2c]
    have h2' : rotPow (j + 1) ((n : Int) - (H2.radius : Int), 0) =
        rotPow j (0, (n : Int) - (H2.radius : Int)) := by
      have hcomm : ∀ k p, rotPow k (rot p) = rot (rotPow k p) := by
        intro k; induction k with | zero => intro p; rfl | succ k ih => intro p; simp only [rotPow, ih]
      have hrot0 : rot ((n : Int) - (H2.radius : Int), 0) = (0, (n : Int) - (H2.radius : Int)) := by
        unfold rot; simp
      rw [← hrot0, hcomm]; rfl
    rw [h2', hexDist_rotPow]
    unfold hexDist; simp only; omega
  unfold disjHex at hdisj12
  rw [hdist12] at hdisj12
  exact ⟨hsum, by omega⟩

/-- Arithmetic conflict lemma for n = 4, k = 0: no sub-hexagon of H(4) covering (1, 1) can be
    disjoint from all four corner 1-hexagons at (3,0), (0,3), (-3,3), (3,-3). -/
theorem n4_center_conflict (c : Pt) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (h0 : hexDist c (0, 0) + r ≤ 4)
    (h11 : hexDist c (1, 1) ≤ r) :
    hexDist c (3, 0) ≤ r + 1 ∨ hexDist c (0, 3) ≤ r + 1 ∨
    hexDist c (-3, 3) ≤ r + 1 ∨ hexDist c (3, -3) ≤ r + 1 := by
  rcases c with ⟨cx, cy⟩
  have h0' : hexDist (cx, cy) (0, 0) ≤ 4 - r := by omega
  rw [hexDist_le_iff] at h0' h11
  simp only at h0' h11
  by_cases ha : hexDist (cx, cy) (3, 0) ≤ r + 1
  · exact Or.inl ha
  by_cases hb : hexDist (cx, cy) (0, 3) ≤ r + 1
  · exact Or.inr (Or.inl hb)
  by_cases hc : hexDist (cx, cy) (-3, 3) ≤ r + 1
  · exact Or.inr (Or.inr (Or.inl hc))
  right; right; right
  rw [hexDist_le_iff] at ha hb hc ⊢
  simp only at ha hb hc ⊢
  omega

/-- Arithmetic conflict lemma for n = 5, k = 0 (odd corners radius 2): no sub-hexagon of H(5)
    covering (0, 0) can be disjoint from all three radius-2 hexagons at (0,3), (-3,0), (3,-3). -/
theorem n5_center_conflict_odd (c : Pt) (r : Nat) (hr1 : 1 ≤ r)
    (h00 : hexDist c (0, 0) ≤ r) :
    hexDist c (0, 3) ≤ r + 2 ∨ hexDist c (-3, 0) ≤ r + 2 ∨
    hexDist c (3, -3) ≤ r + 2 := by
  rcases c with ⟨cx, cy⟩
  rw [hexDist_le_iff] at h00
  simp only at h00
  by_cases ha : hexDist (cx, cy) (0, 3) ≤ r + 2
  · exact Or.inl ha
  by_cases hb : hexDist (cx, cy) (-3, 0) ≤ r + 2
  · exact Or.inr (Or.inl hb)
  right; right
  rw [hexDist_le_iff] at ha hb ⊢
  simp only at ha hb ⊢
  omega

/-- Arithmetic conflict lemma for n = 5, k = 0 (even corners radius 2): no sub-hexagon of H(5)
    covering (0, 0) can be disjoint from all three radius-2 hexagons at (3,0), (-3,3), (0,-3). -/
theorem n5_center_conflict_even (c : Pt) (r : Nat) (hr1 : 1 ≤ r)
    (h00 : hexDist c (0, 0) ≤ r) :
    hexDist c (3, 0) ≤ r + 2 ∨ hexDist c (-3, 3) ≤ r + 2 ∨
    hexDist c (0, -3) ≤ r + 2 := by
  rcases c with ⟨cx, cy⟩
  rw [hexDist_le_iff] at h00
  simp only at h00
  by_cases ha : hexDist (cx, cy) (3, 0) ≤ r + 2
  · exact Or.inl ha
  by_cases hb : hexDist (cx, cy) (-3, 3) ≤ r + 2
  · exact Or.inr (Or.inl hb)
  right; right
  rw [hexDist_le_iff] at ha hb ⊢
  simp only at ha hb ⊢
  omega

/-- Theorem B1 (Hexagonal Uncovered Vertex Lemma): Any pairwise-disjoint family of proper
    sub-hexagons of H(n) (n ≥ 2) leaves at least 7 vertices of H(n) uncovered. -/
theorem disj_proper_sum_le (n : Nat) (hn : 2 ≤ n) (S : List Hex)
    (hSnd : S.Nodup)
    (hSsub : ∀ H ∈ S, subHex H (boardHex n (by omega)))
    (hSprop : ∀ H ∈ S, H.radius < n)
    (hSdisj : ∀ H1 ∈ S, ∀ H2 ∈ S, H1 ≠ H2 → disjHex H1 H2) :
    (S.map (fun H => hexSize H.radius)).sum + 7 ≤ hexSize n := by
  by_cases hlen : S.length < 2
  · cases S with
    | nil => unfold hexSize; simp; have : n * n ≥ 4 := Nat.mul_le_mul hn hn; omega
    | cons H rest =>
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have hr : H.radius ≤ n - 1 := by have := hSprop H (List.mem_cons_self ..); omega
        unfold hexSize
        have hsq : H.radius * H.radius ≤ (n - 1) * (n - 1) := Nat.mul_le_mul hr hr
        have hsq3 : 3 * H.radius * H.radius ≤ 3 * (n - 1) * (n - 1) := by
          rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hsq
        have hn1 : 3 * (n - 1) * (n - 1) + 6 * n = 3 * n * n + 3 := by
          have hsub : n = (n - 1) + 1 := by omega
          have hsq' : n * n = (n - 1) * (n - 1) + 2 * (n - 1) + 1 := by
            calc n * n = ((n - 1) + 1) * ((n - 1) + 1) := by rw [← hsub]
              _ = (n - 1) * (n - 1) + 2 * (n - 1) + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
          rw [Nat.mul_assoc 3 (n - 1), Nat.mul_assoc 3 n, hsq']
          omega
        omega
      | cons _ _ => simp at hlen; omega
  have hlen2 : 2 ≤ S.length := by omega
  have hSrad := proper_disj_radius_le n (by omega) S hSnd hSsub hSprop hSdisj hlen2
  -- If n = 2, then H.radius + 2 ≤ 2 contradicts H.radius ≥ 1!
  by_cases hn2 : n = 2
  · subst hn2
    cases S with
    | nil => simp at hlen2
    | cons H _ =>
      have := hSrad H (List.mem_cons_self ..)
      have := H.radius_pos
      omega
  have hn3 : 3 ≤ n := by omega
  -- Now consider uncovered boundary vertices U0 = (bdyPts n).filter (not covered by S)
  let covB : Pt → Bool := fun p => S.any (fun H => inHexBool H p)
  have covB_iff : ∀ p, covB p = true ↔ ∃ H ∈ S, inHex H p := by
    intro p; simp [covB, List.any_eq_true, inHexBool_eq_true]
  let U0 := (bdyPts n).filter (fun p => !covB p)
  have hU0_nd : U0.Nodup := nodup_filter _ (bdyPts_nodup n (by omega))
  have hU0_in : ∀ p ∈ U0, inHex (boardHex n (by omega)) p := fun p hp =>
    bdyPts_in_board n (by omega) p (List.mem_filter.mp hp).1
  have hU0_uncov : ∀ p ∈ U0, ∀ H ∈ S, ¬inHex H p := by
    intro p hp H hHS hin
    have hf := (List.mem_filter.mp hp).2
    have ht : covB p = true := (covB_iff p).mpr ⟨H, hHS, hin⟩
    rw [ht] at hf; simp at hf
  by_cases hU0_ge : 7 ≤ U0.length
  · have hle := disj_hex_and_uncovered_le n (by omega) S U0 hSnd hSsub hSdisj hU0_nd hU0_in hU0_uncov
    omega
  -- Otherwise U0.length ≤ 6. Count uncovered corners!
  let cB : Nat → Bool := fun j => covB (cornerPt n j)
  let corners := [cB 0, cB 1, cB 2, cB 3, cB 4, cB 5]
  let k := (corners.filter (fun b => !b)).length
  -- Helper: number of uncovered vertices on side j's interior (1 ≤ t ≤ n-1)
  let sideIntUncov (j : Nat) : List Pt :=
    ((List.range (n - 1)).map (fun i => sidePt n j (i + 1))).filter (fun p => !covB p)
  -- Every uncovered corner (j < 6, cB j = false) and every p ∈ sideIntUncov j (j < 6) is in U0,
  -- and they are all distinct!
  have hU0_decomp : U0.length =
      k + ((List.range 6).map (fun j => (sideIntUncov j).length)).sum := by
    -- Unfold U0 = (bdyPts n).filter (!covB), split each arc (range n) into 0 :: (1..n-1)!
    unfold U0 bdyPts
    rw [List.filter_flatMap, List.length_flatMap]
    have harc : ∀ j : Nat,
        (((List.range n).map (fun t => sidePt n j t)).filter (fun p => !covB p)).length =
        (if !cB j then 1 else 0) + (sideIntUncov j).length := by
      intro j
      have hn_eq : n = (n - 1) + 1 := by omega
      have hrange_eq : List.range n = 0 :: (List.range (n - 1)).map Nat.succ := by
        calc List.range n = List.range ((n - 1) + 1) := by rw [← hn_eq]
          _ = 0 :: (List.range (n - 1)).map Nat.succ := List.range_succ_eq_map
      rw [hrange_eq]
      simp only [List.map_cons, List.filter_cons, List.map_map]
      have h0 : sidePt n j 0 = cornerPt n j := rfl
      rw [h0]
      have hmap : ((List.range (n - 1)).map ((fun t => sidePt n j t) ∘ Nat.succ)) =
          (List.range (n - 1)).map (fun i => sidePt n j (i + 1)) := rfl
      rw [hmap]
      unfold cB
      cases hc : covB (cornerPt n j) with
      | false => simp [sideIntUncov]; omega
      | true => simp [sideIntUncov]
    have hsum6 : ((List.range 6).map (fun j =>
        (((List.range n).map (fun t => sidePt n j t)).filter (fun p => !covB p)).length)).sum =
        ((List.range 6).map (fun j => if !cB j then 1 else 0)).sum +
        ((List.range 6).map (fun j => (sideIntUncov j).length)).sum := by
      have hsplit : ∀ (l : List Nat) (f g : Nat → Nat),
          (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
      rw [← hsplit]
      congr 1
      apply List.map_congr_left
      intro j _
      exact harc j
    rw [hsum6]
    congr 1
    -- Show ((List.range 6).map (fun j => if !cB j then 1 else 0)).sum = k
    simp only [k, corners, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.filter_cons, List.filter_nil]
    cases cB 0 <;> cases cB 1 <;> cases cB 2 <;> cases cB 3 <;> cases cB 4 <;> cases cB 5 <;> rfl
  -- Case split on k: k = 6, 1 ≤ k ≤ 5, k = 0!
  have hk_le : k ≤ 6 := by
    simp only [k, corners]
    cases cB 0 <;> cases cB 1 <;> cases cB 2 <;> cases cB 3 <;> cases cB 4 <;> cases cB 5 <;> decide
  by_cases hk6 : k = 6
  · -- All 6 corners uncovered! By Corner Lemma at corner 0, either sidePt n 0 1 or sidePt n 5 (n-1) is uncovered!
    have hc0 : cB 0 = false := by
      cases h0 : cB 0
      · rfl
      · exfalso
        have hk' : ([cB 1, cB 2, cB 3, cB 4, cB 5].filter (fun b => !b)).length = 6 := by
          simpa [k, corners, h0] using hk6
        have hle5 : ([cB 1, cB 2, cB 3, cB 4, cB 5].filter (fun b => !b)).length ≤ 5 :=
          List.length_filter_le _ _
        omega
    have hex_nbr : ¬(covB (sidePt n 0 1) = true ∧ covB (sidePt n 5 (n - 1)) = true) := by
      rintro ⟨h1, h2⟩
      obtain ⟨H1, hH1S, hin1⟩ := (covB_iff _).mp h1
      obtain ⟨H2, hH2S, hin2⟩ := (covB_iff _).mp h2
      have hnd : H1 = H2 ∨ disjHex H1 H2 := by
        by_cases heq : H1 = H2
        · exact Or.inl heq
        · exact Or.inr (hSdisj H1 hH1S H2 hH2S heq)
      have hcov0 := corner0_neighbors_force_corner n (by omega) H1 H2
        (hSsub H1 hH1S) (hSsub H2 hH2S) hin1 hin2 hnd
      have ht : cB 0 = true := (covB_iff _).mpr ⟨H1, hH1S, hcov0⟩
      rw [hc0] at ht; simp at ht
    have hpos_int : 1 ≤ ((List.range 6).map (fun j => (sideIntUncov j).length)).sum := by
      by_cases h1 : covB (sidePt n 0 1) = false
      · have hmem : sidePt n 0 1 ∈ sideIntUncov 0 := by
          unfold sideIntUncov; rw [List.mem_filter]
          refine ⟨?_, by simp [h1]⟩
          rw [List.mem_map]; exact ⟨0, List.mem_range.mpr (by omega), rfl⟩
        have hlen0 : 1 ≤ (sideIntUncov 0).length := List.length_pos_of_mem hmem
        simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · have h1t : covB (sidePt n 0 1) = true := by cases h : covB (sidePt n 0 1) <;> simp_all
        have h2f : covB (sidePt n 5 (n - 1)) = false := by
          cases h : covB (sidePt n 5 (n - 1))
          · rfl
          · exact absurd ⟨h1t, h⟩ hex_nbr
        have hmem : sidePt n 5 (n - 1) ∈ sideIntUncov 5 := by
          unfold sideIntUncov; rw [List.mem_filter]
          refine ⟨?_, by simp [h2f]⟩
          rw [List.mem_map]; exact ⟨n - 2, List.mem_range.mpr (by omega), by congr 1; omega⟩
        have hlen5 : 1 ≤ (sideIntUncov 5).length := List.length_pos_of_mem hmem
        simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
    omega
  by_cases hk0 : k = 0
  · -- Case k = 0: ALL 6 corners are covered!
    have hall_c : ∀ j < 6, cB j = true := by
      simp only [k, corners] at hk0
      intro j hj
      have hcs : cB 0 = true ∧ cB 1 = true ∧ cB 2 = true ∧ cB 3 = true ∧ cB 4 = true ∧ cB 5 = true := by
        cases h0 : cB 0 <;> cases h1 : cB 1 <;> cases h2 : cB 2 <;>
        cases h3 : cB 3 <;> cases h4 : cB 4 <;> cases h5 : cB 5 <;>
        simp_all
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcs.1
      · exact hcs.2.1
      · exact hcs.2.2.1
      · exact hcs.2.2.2.1
      · exact hcs.2.2.2.2.1
      · exact hcs.2.2.2.2.2
    -- Each of the 6 sides has ≥ 1 uncovered interior vertex!
    have hside_ge1 : ∀ j < 6, 1 ≤ (sideIntUncov j).length := by
      intro j hj
      have hc := (covB_iff _).mp (hall_c j hj)
      obtain ⟨t, ht1, ht2, hunc⟩ := side_has_uncov_interior n hn3 S hSsub hSrad hSdisj j (Or.inl hc)
      have hmem : sidePt n j t ∈ sideIntUncov j := by
        unfold sideIntUncov; rw [List.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [List.mem_map]; exact ⟨t - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩
        · cases hb : covB (sidePt n j t) with
          | false => rfl
          | true => obtain ⟨H, hHS, hin⟩ := (covB_iff _).mp hb; exact absurd hin (hunc H hHS)
      exact List.length_pos_of_mem hmem
    -- Since U0.length ≤ 6 and k = 0, EVERY side j < 6 has (sideIntUncov j).length = 1!
    have hside_eq1 : ∀ j < 6, (sideIntUncov j).length = 1 := by
      have hsum_le : ((List.range 6).map (fun j => (sideIntUncov j).length)).sum ≤ 6 := by omega
      simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum_le
      have h0 := hside_ge1 0 (by omega); have h1 := hside_ge1 1 (by omega)
      have h2 := hside_ge1 2 (by omega); have h3 := hside_ge1 3 (by omega)
      have h4 := hside_ge1 4 (by omega); have h5 := hside_ge1 5 (by omega)
      intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    -- Extract the 6 corner hexagons H0..H5!
    obtain ⟨H0, hH0S, hc0⟩ := (covB_iff _).mp (hall_c 0 (by omega))
    obtain ⟨H1, hH1S, hc1⟩ := (covB_iff _).mp (hall_c 1 (by omega))
    obtain ⟨H2, hH2S, hc2⟩ := (covB_iff _).mp (hall_c 2 (by omega))
    obtain ⟨H3, hH3S, hc3⟩ := (covB_iff _).mp (hall_c 3 (by omega))
    obtain ⟨H4, hH4S, hc4⟩ := (covB_iff _).mp (hall_c 4 (by omega))
    obtain ⟨H5, hH5S, hc5⟩ := (covB_iff _).mp (hall_c 5 (by omega))
    -- Helper: unique gap on side j from (sideIntUncov j).length = 1
    have uniq_gap : ∀ j < 6, ∀ t1 t2, 1 ≤ t1 → t1 ≤ n - 1 → 1 ≤ t2 → t2 ≤ n - 1 →
        (∀ H ∈ S, ¬inHex H (sidePt n j t1)) → (∀ H ∈ S, ¬inHex H (sidePt n j t2)) → t1 = t2 := by
      intro j hj t1 t2 ht1a ht1b ht2a ht2b hu1 hu2
      have hm1 : sidePt n j t1 ∈ sideIntUncov j := by
        unfold sideIntUncov; rw [List.mem_filter]
        refine ⟨List.mem_map.mpr ⟨t1 - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩, ?_⟩
        cases hb : covB (sidePt n j t1) with
        | false => rfl
        | true => obtain ⟨H, hHS, hin⟩ := (covB_iff _).mp hb; exact absurd hin (hu1 H hHS)
      have hm2 : sidePt n j t2 ∈ sideIntUncov j := by
        unfold sideIntUncov; rw [List.mem_filter]
        refine ⟨List.mem_map.mpr ⟨t2 - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩, ?_⟩
        cases hb : covB (sidePt n j t2) with
        | false => rfl
        | true => obtain ⟨H, hHS, hin⟩ := (covB_iff _).mp hb; exact absurd hin (hu2 H hHS)
      have hlen1 := hside_eq1 j hj
      cases hl : sideIntUncov j with
      | nil => rw [hl] at hlen1; simp at hlen1
      | cons x rest =>
        rw [hl] at hlen1 hm1 hm2
        cases rest with
        | nil =>
          simp only [List.mem_singleton] at hm1 hm2
          have heq : sidePt n j t1 = sidePt n j t2 := hm1.trans hm2.symm
          exact (sidePt_inj n (by omega) j j t1 t2 hj hj (by omega) (by omega) heq).2
        | cons _ _ => simp at hlen1
    -- Apply exact_one_gap_side to all 6 sides!
    have g0 := exact_one_gap_side n hn3 S 0 hSsub hSrad hSdisj H0 H1 hH0S hH1S hc0 (by rw [sidePt_end]; exact hc1) (uniq_gap 0 (by omega))
    have g1 := exact_one_gap_side n hn3 S 1 hSsub hSrad hSdisj H1 H2 hH1S hH2S hc1 (by rw [sidePt_end]; exact hc2) (uniq_gap 1 (by omega))
    have g2 := exact_one_gap_side n hn3 S 2 hSsub hSrad hSdisj H2 H3 hH2S hH3S hc2 (by rw [sidePt_end]; exact hc3) (uniq_gap 2 (by omega))
    have g3 := exact_one_gap_side n hn3 S 3 hSsub hSrad hSdisj H3 H4 hH3S hH4S hc3 (by rw [sidePt_end]; exact hc4) (uniq_gap 3 (by omega))
    have g4 := exact_one_gap_side n hn3 S 4 hSsub hSrad hSdisj H4 H5 hH4S hH5S hc4 (by rw [sidePt_end]; exact hc5) (uniq_gap 4 (by omega))
    have g5 := exact_one_gap_side n hn3 S 5 hSsub hSrad hSdisj H5 H0 hH5S hH0S hc5 (by rw [sidePt_end]; unfold cornerPt; rw [← sidePt_mod6]; exact hc0) (uniq_gap 5 (by omega))
    -- From g0..g5: H0.radius = H2.radius = H4.radius, H1.radius = H3.radius = H5.radius,
    -- H0.radius + H1.radius + 2 = n, and (H0.radius = 1 ∨ H1.radius = 1)!
    -- So n ≥ 4 (since H0.radius, H1.radius ≥ 1)!
    have hp0 := H0.radius_pos; have hp1 := H1.radius_pos
    have hn4 : 4 ≤ n := by omega
    -- Compute centers of H0..H5
    have h0c := corner_hex_center n (by omega) H0 0 (hSsub H0 hH0S) hc0
    have h1c := corner_hex_center n (by omega) H1 1 (hSsub H1 hH1S) hc1
    have h2c := corner_hex_center n (by omega) H2 2 (hSsub H2 hH2S) hc2
    have h3c := corner_hex_center n (by omega) H3 3 (hSsub H3 hH3S) hc3
    have h4c := corner_hex_center n (by omega) H4 4 (hSsub H4 hH4S) hc4
    have h5c := corner_hex_center n (by omega) H5 5 (hSsub H5 hH5S) hc5
    -- Case n ≥ 6: either H0.radius = n - 3 ≥ 3 (then H0, H2 intersect!) or H1.radius = n - 3 ≥ 3 (then H1, H3 intersect!)
    by_cases hn6 : 6 ≤ n
    · rcases g0.2 with hr0 | hr1
      · -- H1.radius = H3.radius = n - 3 ≥ 3; H1 ≠ H3 since centers differ, yet hexDist c1 c3 = 6 ≤ 2*(n-3)!
        have hne13 : H1 ≠ H3 := by
          intro heq
          have hcc : H1.center = H3.center := congrArg Hex.center heq
          rw [h1c, h3c] at hcc
          simp only [rotPow, rot, Prod.mk.injEq] at hcc
          omega
        have hd13 := hSdisj H1 hH1S H3 hH3S hne13
        unfold disjHex at hd13
        rw [h1c, h3c] at hd13
        simp only [rotPow, rot, hexDist] at hd13
        omega
      · -- H0.radius = H2.radius = n - 3 ≥ 3; H0 ≠ H2 yet hexDist c0 c2 = 6 ≤ 2*(n-3)!
        have hne02 : H0 ≠ H2 := by
          intro heq
          have hcc : H0.center = H2.center := congrArg Hex.center heq
          rw [h0c, h2c] at hcc
          simp only [rotPow, rot, Prod.mk.injEq] at hcc
          omega
        have hd02 := hSdisj H0 hH0S H2 hH2S hne02
        unfold disjHex at hd02
        rw [h0c, h2c] at hd02
        simp only [rotPow, rot, hexDist] at hd02
        omega
    -- Remaining cases: n = 4 or n = 5!
    by_cases hn4_eq : n = 4
    · -- n = 4: all 6 corner hexagons have radius 1! Show (1, 1) is uncovered and not in U0!
      have h11_uncov : ∀ H ∈ S, ¬inHex H (1, 1) := by
        intro H hHS hin
        have hsubH := hSsub H hHS
        have hradH := hSrad H hHS
        have hposH := H.radius_pos
        -- H cannot be any of H0..H5 (all have radius 1 and distance ≥ 2 from (1,1))
        have hne_c : ∀ K ∈ S, K.center = (3, 0) ∨ K.center = (0, 3) ∨ K.center = (-3, 3) ∨
            K.center = (-3, 0) ∨ K.center = (0, -3) ∨ K.center = (3, -3) → K.radius = 1 →
            H ≠ K := by
          intro K _ hkc hkr heq; subst heq
          unfold inHex at hin; rw [hkr] at hin
          rcases hkc with hc | hc | hc | hc | hc | hc <;>
            (rw [hc] at hin; unfold hexDist at hin; simp only at hin; omega)
        have h0_val : H0.center = (3, 0) ∧ H0.radius = 1 := by
          rw [h0c]; simp only [rotPow]; exact ⟨by ext <;> omega, by omega⟩
        have h1_val : H1.center = (0, 3) ∧ H1.radius = 1 := by
          rw [h1c]; simp only [rotPow, rot]; exact ⟨by ext <;> omega, by omega⟩
        have h2_val : H2.center = (-3, 3) ∧ H2.radius = 1 := by
          rw [h2c]; simp only [rotPow, rot]; exact ⟨by ext <;> omega, by omega⟩
        have h5_val : H5.center = (3, -3) ∧ H5.radius = 1 := by
          rw [h5c]; simp only [rotPow, rot]; exact ⟨by ext <;> omega, by omega⟩
        have hd0 := hSdisj H hHS H0 hH0S (hne_c H0 hH0S (Or.inl h0_val.1) h0_val.2)
        have hd1 := hSdisj H hHS H1 hH1S (hne_c H1 hH1S (Or.inr (Or.inl h1_val.1)) h1_val.2)
        have hd2 := hSdisj H hHS H2 hH2S (hne_c H2 hH2S (Or.inr (Or.inr (Or.inl h2_val.1))) h2_val.2)
        have hd5 := hSdisj H hHS H5 hH5S (hne_c H5 hH5S (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5_val.1))))) h5_val.2)
        unfold disjHex at hd0 hd1 hd2 hd5
        rw [h0_val.1, h0_val.2] at hd0
        rw [h1_val.1, h1_val.2] at hd1
        rw [h2_val.1, h2_val.2] at hd2
        rw [h5_val.1, h5_val.2] at hd5
        unfold subHex boardHex at hsubH; simp only at hsubH
        have hconf := n4_center_conflict H.center H.radius hposH (by omega)
          (by omega) hin
        rcases hconf with h | h | h | h <;> omega
      -- (1, 1) ∉ U0 because hexDist (0, 0) (1, 1) = 2 ≠ 4!
      have h11_not_U0 : (1, 1) ∉ U0 := by
        intro hm
        have hm' := (List.mem_filter.mp hm).1
        unfold bdyPts at hm'; rw [List.mem_flatMap] at hm'
        obtain ⟨j, _, hm'⟩ := hm'; rw [List.mem_map] at hm'
        obtain ⟨t, ht, heq⟩ := hm'; rw [List.mem_range] at ht
        have hd := congrArg (hexDist (0, 0)) heq
        rw [sidePt_dist_origin n j t (by omega)] at hd
        unfold hexDist at hd; simp only at hd; omega
      have hU7_nd : ((1, 1) :: U0).Nodup := List.nodup_cons.mpr ⟨h11_not_U0, hU0_nd⟩
      have hU7_in : ∀ p ∈ (1, 1) :: U0, inHex (boardHex n (by omega)) p := by
        intro p hp; rw [List.mem_cons] at hp
        rcases hp with rfl | hp
        · unfold inHex boardHex hexDist; simp only; omega
        · exact hU0_in p hp
      have hU7_uncov : ∀ p ∈ (1, 1) :: U0, ∀ H ∈ S, ¬inHex H p := by
        intro p hp H hHS
        rw [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h11_uncov H hHS
        · exact hU0_uncov p hp H hHS
      have hU0_eq6 : U0.length = 6 := by
        have hsum6 : ((List.range 6).map (fun j => (sideIntUncov j).length)).sum = 6 := by
          have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
          rw [hr6]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [hside_eq1 0 (by omega), hside_eq1 1 (by omega), hside_eq1 2 (by omega),
              hside_eq1 3 (by omega), hside_eq1 4 (by omega), hside_eq1 5 (by omega)]
          rfl
        omega
      have hle := disj_hex_and_uncovered_le n (by omega) S ((1, 1) :: U0) hSnd hSsub hSdisj hU7_nd hU7_in hU7_uncov
      simp only [List.length_cons, hU0_eq6] at hle
      exact hle
    · -- n = 5: (0, 0) is uncovered and not in U0!
      have hn5 : n = 5 := by omega
      have h00_uncov : ∀ H ∈ S, ¬inHex H (0, 0) := by
        intro H hHS hin
        have hposH := H.radius_pos
        have hsubH := hSsub H hHS
        unfold subHex boardHex at hsubH; unfold inHex at hin
        have hd_orig : hexDist H.center (0, 0) ≤ H.radius := hin
        rcases g0.2 with hr0 | hr1
        · -- H1, H3, H5 have radius 2 and centers (0, 3), (-3, 0), (3, -3)!
          have h1v : H1.center = (0, 3) ∧ H1.radius = 2 := by
            rw [h1c]; simp only [rotPow, rot]; exact ⟨by ext <;> omega, by omega⟩
          have h3v : H3.center = (-3, 0) ∧ H3.radius = 2 := by
            rw [h3c]; simp only [rotPow, rot]; exact ⟨by ext <;> omega, by omega⟩
          have h5v : H5.center = (3, -3) ∧ H5.radius = 2 := by
            rw [h5c]; simp only [rotPow, rot]; exact ⟨by ext <;> omega, by omega⟩
          have hne1 : H ≠ H1 := by
            intro heq; subst heq; rw [h1v.1, h1v.2] at hin; unfold hexDist at hin; simp only at hin; omega
          have hne3 : H ≠ H3 := by
            intro heq; subst heq; rw [h3v.1, h3v.2] at hin; unfold hexDist at hin; simp only at hin; omega
          have hne5 : H ≠ H5 := by
            intro heq; subst heq; rw [h5v.1, h5v.2] at hin; unfold hexDist at hin; simp only at hin; omega
          have hd1 := hSdisj H hHS H1 hH1S hne1
          have hd3 := hSdisj H hHS H3 hH3S hne3
          have hd5 := hSdisj H hHS H5 hH5S hne5
          unfold disjHex at hd1 hd3 hd5
          rw [h1v.1, h1v.2] at hd1; rw [h3v.1, h3v.2] at hd3; rw [h5v.1, h5v.2] at hd5
          have hconf := n5_center_conflict_odd H.center H.radius hposH hd_orig
          rcases hconf with h | h | h <;> omega
        · -- H0, H2, H4 have radius 2 and centers (3, 0), (-3, 3), (0, -3)!
          have h0v : H0.center = (3, 0) ∧ H0.radius = 2 := by
            rw [h0c]; simp only [rotPow]; exact ⟨by ext <;> omega, by omega⟩
          have h2v : H2.center = (-3, 3) ∧ H2.radius = 2 := by
            rw [h2c]; simp only [rotPow, rot]; exact ⟨by ext <;> omega, by omega⟩
          have h4v : H4.center = (0, -3) ∧ H4.radius = 2 := by
            rw [h4c]; simp only [rotPow, rot]; exact ⟨by ext <;> omega, by omega⟩
          have hne0 : H ≠ H0 := by
            intro heq; subst heq; rw [h0v.1, h0v.2] at hin; unfold hexDist at hin; simp only at hin; omega
          have hne2 : H ≠ H2 := by
            intro heq; subst heq; rw [h2v.1, h2v.2] at hin; unfold hexDist at hin; simp only at hin; omega
          have hne4 : H ≠ H4 := by
            intro heq; subst heq; rw [h4v.1, h4v.2] at hin; unfold hexDist at hin; simp only at hin; omega
          have hd0 := hSdisj H hHS H0 hH0S hne0
          have hd2 := hSdisj H hHS H2 hH2S hne2
          have hd4 := hSdisj H hHS H4 hH4S hne4
          unfold disjHex at hd0 hd2 hd4
          rw [h0v.1, h0v.2] at hd0; rw [h2v.1, h2v.2] at hd2; rw [h4v.1, h4v.2] at hd4
          have hconf := n5_center_conflict_even H.center H.radius hposH hd_orig
          rcases hconf with h | h | h <;> omega
      have h00_not_U0 : (0, 0) ∉ U0 := by
        intro hm
        have hm' := (List.mem_filter.mp hm).1
        unfold bdyPts at hm'; rw [List.mem_flatMap] at hm'
        obtain ⟨j, _, hm'⟩ := hm'; rw [List.mem_map] at hm'
        obtain ⟨t, ht, heq⟩ := hm'; rw [List.mem_range] at ht
        have hd := congrArg (hexDist (0, 0)) heq
        rw [sidePt_dist_origin n j t (by omega), hexDist_self] at hd; omega
      have hU7_nd : ((0, 0) :: U0).Nodup := List.nodup_cons.mpr ⟨h00_not_U0, hU0_nd⟩
      have hU7_in : ∀ p ∈ (0, 0) :: U0, inHex (boardHex n (by omega)) p := by
        intro p hp; rw [List.mem_cons] at hp
        rcases hp with rfl | hp
        · unfold inHex boardHex; rw [hexDist_self]; omega
        · exact hU0_in p hp
      have hU7_uncov : ∀ p ∈ (0, 0) :: U0, ∀ H ∈ S, ¬inHex H p := by
        intro p hp H hHS; rw [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h00_uncov H hHS
        · exact hU0_uncov p hp H hHS
      have hU0_eq6 : U0.length = 6 := by
        have hsum6 : ((List.range 6).map (fun j => (sideIntUncov j).length)).sum = 6 := by
          have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
          rw [hr6]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [hside_eq1 0 (by omega), hside_eq1 1 (by omega), hside_eq1 2 (by omega),
              hside_eq1 3 (by omega), hside_eq1 4 (by omega), hside_eq1 5 (by omega)]
          rfl
        omega
      have hle := disj_hex_and_uncovered_le n (by omega) S ((0, 0) :: U0) hSnd hSsub hSdisj hU7_nd hU7_in hU7_uncov
      simp only [List.length_cons, hU0_eq6] at hle
      exact hle
  · -- Case 1 ≤ k ≤ 5: apply cycle6_count_ge_7!
    have hk_ge1 : 1 ≤ k := by omega
    have hk_le5 : k ≤ 5 := by omega
    have hcyc := cycle6_count_ge_7 (cB 0) (cB 1) (cB 2) (cB 3) (cB 4) (cB 5) hk_ge1 hk_le5
    -- For each j < 6, if cB j || cB ((j+1) % 6) = true, then 1 ≤ (sideIntUncov j).length!
    have hside_of_or : ∀ j < 6, (cB j || cB ((j + 1) % 6)) = true → 1 ≤ (sideIntUncov j).length := by
      intro j hj hor
      have hend : (∃ H ∈ S, inHex H (sidePt n j 0)) ∨ (∃ H ∈ S, inHex H (sidePt n j n)) := by
        cases h1 : cB j with
        | true => exact Or.inl ((covB_iff _).mp h1)
        | false =>
          rw [h1] at hor; simp at hor
          right
          rw [sidePt_end]
          have hmod : cornerPt n (j + 1) = cornerPt n ((j + 1) % 6) := by
            unfold cornerPt; exact (sidePt_mod6 n (j + 1) 0).symm
          rw [hmod]
          exact (covB_iff _).mp hor
      obtain ⟨t, ht1, ht2, hunc⟩ := side_has_uncov_interior n hn3 S hSsub hSrad hSdisj j hend
      have hmem : sidePt n j t ∈ sideIntUncov j := by
        unfold sideIntUncov; rw [List.mem_filter]
        refine ⟨List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), by congr 1; omega⟩, ?_⟩
        cases hb : covB (sidePt n j t) with
        | false => rfl
        | true => obtain ⟨H, hHS, hin⟩ := (covB_iff _).mp hb; exact absurd hin (hunc H hHS)
      exact List.length_pos_of_mem hmem
    have hge_edge : ([cB 0 || cB 1, cB 1 || cB 2, cB 2 || cB 3, cB 3 || cB 4, cB 4 || cB 5, cB 5 || cB 0].filter (fun b => b)).length ≤
        ((List.range 6).map (fun j => (sideIntUncov j).length)).sum := by
      have hb0 : (if cB 0 || cB 1 then 1 else 0) ≤ (sideIntUncov 0).length := by
        cases h : cB 0 || cB 1
        · simp
        · simp only [ite_true]; exact hside_of_or 0 (by omega) h
      have hb1 : (if cB 1 || cB 2 then 1 else 0) ≤ (sideIntUncov 1).length := by
        cases h : cB 1 || cB 2
        · simp
        · simp only [ite_true]; exact hside_of_or 1 (by omega) h
      have hb2 : (if cB 2 || cB 3 then 1 else 0) ≤ (sideIntUncov 2).length := by
        cases h : cB 2 || cB 3
        · simp
        · simp only [ite_true]; exact hside_of_or 2 (by omega) h
      have hb3 : (if cB 3 || cB 4 then 1 else 0) ≤ (sideIntUncov 3).length := by
        cases h : cB 3 || cB 4
        · simp
        · simp only [ite_true]; exact hside_of_or 3 (by omega) h
      have hb4 : (if cB 4 || cB 5 then 1 else 0) ≤ (sideIntUncov 4).length := by
        cases h : cB 4 || cB 5
        · simp
        · simp only [ite_true]; exact hside_of_or 4 (by omega) h
      have hb5 : (if cB 5 || cB 0 then 1 else 0) ≤ (sideIntUncov 5).length := by
        cases h : cB 5 || cB 0
        · simp
        · simp only [ite_true]; exact hside_of_or 5 (by omega) h
      have hfilt6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
          ([b0, b1, b2, b3, b4, b5].filter (fun b => b)).length =
          (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
          (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) := by
        intro b0 b1 b2 b3 b4 b5
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl
      rw [hfilt6]
      have hr6 : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
      rw [hr6]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    have hk_eq : k = ([cB 0, cB 1, cB 2, cB 3, cB 4, cB 5].filter (fun b => !b)).length := rfl
    omega

/-- Translate a hexagon by `t`. -/
def shiftHex (t : Pt) (H : Hex) : Hex :=
  ⟨ptAdd H.center t, H.radius, H.radius_pos⟩

theorem subHex_shiftHex (t : Pt) (H1 H2 : Hex) :
    subHex (shiftHex t H1) (shiftHex t H2) ↔ subHex H1 H2 := by
  unfold subHex shiftHex; simp only [hexDist_translate]

theorem disjHex_shiftHex (t : Pt) (H1 H2 : Hex) :
    disjHex (shiftHex t H1) (shiftHex t H2) ↔ disjHex H1 H2 := by
  unfold disjHex shiftHex; simp only [hexDist_translate]

/-- Every element of a finite list `L'` of hexagons is contained in a maximal element of `L'`. -/
theorem exists_maximal_super (L' : List Hex) (K : Hex) (hK : K ∈ L') :
    ∃ M ∈ L', subHex K M ∧ ∀ X ∈ L', subHex M X → X = M := by
  -- Strong induction on the gap (maxRadius - K.radius), or simply on (L'.filter (subHex K)).length?
  -- Even simpler: pick M ∈ L' with subHex K M of MAXIMUM radius!
  have aux : ∀ (l : List Hex), (∃ X ∈ l, subHex K X) →
      ∃ M ∈ l, subHex K M ∧ ∀ X ∈ l, subHex K X → X.radius ≤ M.radius := by
    intro l
    induction l with
    | nil => rintro ⟨X, hX, _⟩; simp at hX
    | cons a rest ih =>
      intro hex
      by_cases hrest : ∃ X ∈ rest, subHex K X
      · obtain ⟨M, hM, hKM, hmax⟩ := ih hrest
        by_cases ha : subHex K a
        · by_cases hle : M.radius ≤ a.radius
          · refine ⟨a, List.mem_cons_self .., ha, ?_⟩
            intro X hX hKX; rw [List.mem_cons] at hX
            rcases hX with rfl | hX; · exact Nat.le_refl _
            · exact Nat.le_trans (hmax X hX hKX) hle
          · refine ⟨M, List.mem_cons_of_mem a hM, hKM, ?_⟩
            intro X hX hKX; rw [List.mem_cons] at hX
            rcases hX with rfl | hX; · omega
            · exact hmax X hX hKX
        · refine ⟨M, List.mem_cons_of_mem a hM, hKM, ?_⟩
          intro X hX hKX; rw [List.mem_cons] at hX
          rcases hX with rfl | hX; · exact absurd hKX ha
          · exact hmax X hX hKX
      · obtain ⟨X, hX, hKX⟩ := hex
        rw [List.mem_cons] at hX
        rcases hX with rfl | hX
        · refine ⟨X, List.mem_cons_self .., hKX, ?_⟩
          intro Y hY hKY; rw [List.mem_cons] at hY
          rcases hY with rfl | hY; · exact Nat.le_refl _
          · exact absurd ⟨Y, hY, hKY⟩ hrest
        · exact absurd ⟨X, hX, hKX⟩ hrest
  obtain ⟨M, hM, hKM, hmax⟩ := aux L' ⟨K, hK, subHex_refl K⟩
  refine ⟨M, hM, hKM, ?_⟩
  intro X hX hMX
  have hKX := subHex_trans hKM hMX
  have hle := hmax X hX hKX
  unfold subHex at hMX
  have hrad : X.radius = M.radius := by omega
  have hdist : hexDist M.center X.center = 0 := by omega
  have hcent : M.center = X.center := (hexDist_eq_zero _ _).mp hdist
  rcases M with ⟨mc, mr, mp⟩; rcases X with ⟨xc, xr, xp⟩
  simp only at hrad hcent; subst hrad; subst hcent; rfl

/-- Core inductive upper bound for laminar families inside any hexagon `H`. -/
theorem laminar_upper_bound_aux :
    ∀ (r : Nat) (H : Hex), H.radius = r → ∀ (L : List Hex),
      L.Nodup → (∀ K ∈ L, subHex K H) → (∀ K1 ∈ L, ∀ K2 ∈ L, compatHex K1 K2) →
      7 * L.length ≤ hexSize r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro H hHr L hLnd hLsub hLcomp
    have hr_pos : 1 ≤ r := by rw [← hHr]; exact H.radius_pos
    let L' := L.filter (fun K => decide (K ≠ H))
    have hL'_nd : L'.Nodup := nodup_filter _ hLnd
    have hL_le : L.length ≤ L'.length + 1 := by
      -- Every element of L is either in L' or equals H (which appears at most once in L)
      have hsub_all : ∀ x ∈ L, x ∈ H :: L' := by
        intro x hx
        by_cases hxH : x = H
        · subst hxH; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem H (List.mem_filter.mpr ⟨hx, by simp [hxH]⟩)
      have hle := nodup_length_le_of_subset L (H :: L') hLnd hsub_all
      simp only [List.length_cons] at hle; exact hle
    by_cases hr1 : r = 1
    · -- No proper sub-hexagon of radius-1 hexagon exists!
      have hL'_nil : L' = [] := by
        cases h : L' with
        | nil => rfl
        | cons K _ =>
          have hKm : K ∈ L' := by rw [h]; exact List.mem_cons_self ..
          have hKL := (List.mem_filter.mp hKm).1
          have hKne : K ≠ H := by have := (List.mem_filter.mp hKm).2; simp at this; exact this
          have hsubK := hLsub K hKL
          have hKp := K.radius_pos
          unfold subHex at hsubK
          have hreq : K.radius = H.radius := by omega
          have hdeq : hexDist K.center H.center = 0 := by omega
          have hceq := (hexDist_eq_zero _ _).mp hdeq
          rcases K with ⟨kc, kr, kp⟩; rcases H with ⟨hc, hr', hp⟩
          simp only at hreq hceq; subst hreq; subst hceq; exact absurd rfl hKne
      rw [hL'_nil] at hL_le; simp only [List.length_nil] at hL_le
      unfold hexSize; subst hr1; omega
    have hr2 : 2 ≤ r := by omega
    -- Maximal elements M of L'
    let isMaxB (K : Hex) : Bool := L'.all (fun X => decide (X = K ∨ ¬subHex K X))
    let M := L'.filter isMaxB
    have hM_nd : M.Nodup := nodup_filter _ hL'_nd
    have hM_sub_L' : ∀ K ∈ M, K ∈ L' := fun K hK => (List.mem_filter.mp hK).1
    have hM_max : ∀ K ∈ M, ∀ X ∈ L', subHex K X → X = K := by
      intro K hKM X hXL' hKX
      have hall := (List.mem_filter.mp hKM).2
      simp only [isMaxB, List.all_eq_true, decide_eq_true_eq] at hall
      rcases hall X hXL' with h | h
      · exact h
      · exact absurd hKX h
    have hM_prop : ∀ K ∈ M, K.radius < H.radius := by
      intro K hKM
      have hKL' := hM_sub_L' K hKM
      have hKL := (List.mem_filter.mp hKL').1
      have hKne : K ≠ H := by have := (List.mem_filter.mp hKL').2; simp at this; exact this
      have hsubK := hLsub K hKL
      unfold subHex at hsubK
      by_cases hlt : K.radius < H.radius
      · exact hlt
      · exfalso
        have hreq : K.radius = H.radius := by omega
        have hdeq : hexDist K.center H.center = 0 := by omega
        have hceq := (hexDist_eq_zero _ _).mp hdeq
        rcases K with ⟨kc, kr, kp⟩; rcases H with ⟨hc, hr', hp⟩
        simp only at hreq hceq; subst hreq; subst hceq; exact hKne rfl
    have hM_disj : ∀ K1 ∈ M, ∀ K2 ∈ M, K1 ≠ K2 → disjHex K1 K2 := by
      intro K1 h1 K2 h2 hne
      have hc := hLcomp K1 (List.mem_filter.mp (hM_sub_L' K1 h1)).1 K2 (List.mem_filter.mp (hM_sub_L' K2 h2)).1
      rcases hc with h12 | h21 | hd
      · exact absurd (hM_max K1 h1 K2 (hM_sub_L' K2 h2) h12).symm hne
      · exact absurd (hM_max K2 h2 K1 (hM_sub_L' K1 h1) h21) hne
      · exact hd
    -- Partition L' into subtrees L'_K = L'.filter (subHex · K) for K ∈ M
    let subList (K : Hex) : List Hex := L'.filter (fun X => decide (subHex X K))
    have hL'_cov : ∀ X ∈ L', X ∈ M.flatMap subList := by
      intro X hXL'
      obtain ⟨K, hKL', hXK, hKmax⟩ := exists_maximal_super L' X hXL'
      rw [List.mem_flatMap]
      refine ⟨K, ?_, List.mem_filter.mpr ⟨hXL', by simp [hXK]⟩⟩
      rw [List.mem_filter]
      refine ⟨hKL', ?_⟩
      simp only [isMaxB, List.all_eq_true, decide_eq_true_eq]
      intro Y hYL'
      by_cases hKY : subHex K Y
      · exact Or.inl (hKmax Y hYL' hKY)
      · exact Or.inr hKY
    have hL'_le_sum : L'.length ≤ (M.map (fun K => (subList K).length)).sum := by
      have hle := nodup_length_le_of_subset L' (M.flatMap subList) hL'_nd hL'_cov
      rw [List.length_flatMap] at hle
      exact hle
    -- Apply IH to each K ∈ M!
    have h7sum : 7 * (M.map (fun K => (subList K).length)).sum ≤
        (M.map (fun K => hexSize K.radius)).sum := by
      have hgen : ∀ (l : List Hex), (∀ K ∈ l, 7 * (subList K).length ≤ hexSize K.radius) →
          7 * (l.map (fun K => (subList K).length)).sum ≤ (l.map (fun K => hexSize K.radius)).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a rest ihr =>
          simp only [List.map_cons, List.sum_cons]
          have ha := hl a (List.mem_cons_self ..)
          have hrest := ihr (fun K hK => hl K (List.mem_cons_of_mem a hK))
          omega
      apply hgen M
      intro K hKM
      apply ih K.radius (by have := hM_prop K hKM; omega) K rfl (subList K)
      · exact nodup_filter _ hL'_nd
      · intro X hX; have := (List.mem_filter.mp hX).2; simp at this; exact this
      · intro X1 h1 X2 h2
        exact hLcomp X1 (List.mem_filter.mp (List.mem_filter.mp h1).1).1
                     X2 (List.mem_filter.mp (List.mem_filter.mp h2).1).1
    -- Shift M by (-H.center) to apply disj_proper_sum_le on boardHex r!
    let t : Pt := (-H.center.1, -H.center.2)
    let M0 := M.map (shiftHex t)
    have hH0 : shiftHex t H = boardHex r hr_pos := by
      unfold shiftHex boardHex ptAdd
      dsimp only [t]
      rcases H with ⟨⟨hx, hy⟩, hr', hp⟩
      simp only at hHr ⊢
      subst hHr
      congr 1; ext <;> omega
    have hM0_nd : M0.Nodup := by
      apply nodup_map _ hM_nd
      intro A B hAB
      rcases A with ⟨⟨ax, ay⟩, ar, ap⟩; rcases B with ⟨⟨bx, by_⟩, br, bp⟩
      unfold shiftHex ptAdd at hAB
      simp only [Hex.mk.injEq, Prod.mk.injEq] at hAB
      rcases hAB with ⟨⟨h1, h2⟩, h3⟩
      have hx : ax = bx := by omega
      have hy : ay = by_ := by omega
      subst hx; subst hy; subst h3; rfl
    have hM0_sub : ∀ K ∈ M0, subHex K (boardHex r hr_pos) := by
      intro K hK; rw [List.mem_map] at hK
      obtain ⟨A, hAM, rfl⟩ := hK
      rw [← hH0, subHex_shiftHex]
      exact hLsub A (List.mem_filter.mp (hM_sub_L' A hAM)).1
    have hM0_prop : ∀ K ∈ M0, K.radius < r := by
      intro K hK; rw [List.mem_map] at hK
      obtain ⟨A, hAM, rfl⟩ := hK
      have := hM_prop A hAM; simp [shiftHex]; omega
    have hM0_disj : ∀ K1 ∈ M0, ∀ K2 ∈ M0, K1 ≠ K2 → disjHex K1 K2 := by
      intro K1 h1 K2 h2 hne
      rw [List.mem_map] at h1 h2
      obtain ⟨A1, hA1, rfl⟩ := h1
      obtain ⟨A2, hA2, rfl⟩ := h2
      have hAne : A1 ≠ A2 := fun h => hne (by rw [h])
      rw [disjHex_shiftHex]
      exact hM_disj A1 hA1 A2 hA2 hAne
    have hpack := disj_proper_sum_le r hr2 M0 hM0_nd hM0_sub hM0_prop hM0_disj
    have hM0_sum : (M0.map (fun K => hexSize K.radius)).sum = (M.map (fun K => hexSize K.radius)).sum := by
      unfold M0; rw [List.map_map]; rfl
    rw [hM0_sum] at hpack
    omega

/-- Theorem B2 (Sharp Upper Bound for Hexagonal Islands):
    For every n ≥ 1, every height function h on H(n), and every nodup list L of hexagonal islands
    of h on H(n), 7 * |L| ≤ 3n² + 3n + 1 (equivalently |L| ≤ ⌊(3n² + 3n + 1) / 7⌋). -/
theorem hex_island_upper_bound (n : Nat) (hn : 1 ≤ n) (h : UnitTri → Int) (L : List Hex)
    (hnd : L.Nodup) (his : ∀ H ∈ L, isHexIsland n hn h H) :
    7 * L.length ≤ 3 * n * n + 3 * n + 1 := by
  have hsub : ∀ H ∈ L, subHex H (boardHex n hn) := fun H hH => (his H hH).1
  have hcomp : ∀ H1 ∈ L, ∀ H2 ∈ L, compatHex H1 H2 := fun H1 h1 H2 h2 =>
    island_compat n hn h H1 H2 (his H1 h1) (his H2 h2)
  exact laminar_upper_bound_aux n (boardHex n hn) rfl L hnd hsub hcomp

/-- Sharpness at n = 1: there exists a height function on H(1) with 1 hexagonal island = ⌊7/7⌋. -/
theorem hex_island_sharp_one :
    ∃ (h : UnitTri → Int) (L : List Hex),
      L.Nodup ∧ (∀ H ∈ L, isHexIsland 1 (Nat.le_refl 1) h H) ∧ L.length = 1 := by
  let L : List Hex := [boardHex 1 (Nat.le_refl 1)]
  have hlam : isLaminarSystem 1 (Nat.le_refl 1) L := by
    refine ⟨by simp [L], ?_, ?_⟩
    · intro H hH; simp only [L, List.mem_singleton] at hH; subst hH; exact subHex_refl _
    · intro H1 h1 H2 h2; simp only [L, List.mem_singleton] at h1 h2; subst h1; subst h2
      exact Or.inl (subHex_refl _)
  exact ⟨depthHeight L, L, hlam.1, laminar_realization 1 (Nat.le_refl 1) L hlam, rfl⟩

/-! ## Section 5: Eisenstein Lattice Lower Bound & Exact Asymptotic Constant 3/7 -/

/-- Eisenstein lattice L = { (x, y) ∈ ℤ² : (3x + y) mod 7 = 0 }, which tiles ℤ² with 7-vertex balls B(c, 1). -/
def isEisenstein (p : Pt) : Bool :=
  decide ((3 * p.1 + p.2) % 7 = 0)

/-- The 7 residue offsets in B(0, 1) covering all residues 0..6 mod 7 of 3x + y. -/
def eisensteinOffset (r : Int) : Pt :=
  if r = 0 then (0, 0)
  else if r = 1 then (0, 1)
  else if r = 2 then (1, -1)
  else if r = 3 then (1, 0)
  else if r = 4 then (-1, 0)
  else if r = 5 then (-1, 1)
  else (0, -1)

theorem eisenstein_cover (p : Pt) :
    ∃ c : Pt, isEisenstein c = true ∧ hexDist c p ≤ 1 := by
  let r := (3 * p.1 + p.2) % 7
  have hr_range : 0 ≤ r ∧ r < 7 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h
  · exact ⟨(p.1, p.2), by unfold isEisenstein; simp; omega, by unfold hexDist; simp⟩
  · exact ⟨(p.1, p.2 - 1), by unfold isEisenstein; simp; omega, by unfold hexDist; simp; omega⟩
  · exact ⟨(p.1 - 1, p.2 + 1), by unfold isEisenstein; simp; omega, by unfold hexDist; simp; omega⟩
  · exact ⟨(p.1 - 1, p.2), by unfold isEisenstein; simp; omega, by unfold hexDist; simp; omega⟩
  · exact ⟨(p.1 + 1, p.2), by unfold isEisenstein; simp; omega, by unfold hexDist; simp; omega⟩
  · exact ⟨(p.1 + 1, p.2 - 1), by unfold isEisenstein; simp; omega, by unfold hexDist; simp; omega⟩
  · exact ⟨(p.1, p.2 + 1), by unfold isEisenstein; simp; omega, by unfold hexDist; simp; omega⟩

theorem eisenstein_disjoint (c1 c2 : Pt)
    (h1 : isEisenstein c1 = true) (h2 : isEisenstein c2 = true) (hne : c1 ≠ c2) :
    3 ≤ hexDist c1 c2 := by
  unfold isEisenstein at h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  exact Classical.byContradiction fun hlt => by
    have hle : hexDist c1 c2 ≤ 2 := by omega
    rw [hexDist_le_iff] at hle
    rcases c1 with ⟨x1, y1⟩; rcases c2 with ⟨x2, y2⟩
    simp only at h1 h2 hle
    have hdx : x1 - x2 = -2 ∨ x1 - x2 = -1 ∨ x1 - x2 = 0 ∨ x1 - x2 = 1 ∨ x1 - x2 = 2 := by omega
    have hdy : y1 - y2 = -2 ∨ y1 - y2 = -1 ∨ y1 - y2 = 0 ∨ y1 - y2 = 1 ∨ y1 - y2 = 2 := by omega
    rcases hdx with hx | hx | hx | hx | hx <;>
    rcases hdy with hy | hy | hy | hy | hy <;>
    (try omega)
    apply hne; ext <;> omega

/-- Theorem C1 (Eisenstein Lattice Lower Bound):
    For every n ≥ 2, there exists an explicit height function h on H(n) and a nodup list L
    of hexagonal islands of h on H(n) such that 3n² - 9n + 14 ≤ 7 * |L|
    (written without Nat underflow as 3n² + 14 ≤ 7 * |L| + 9n). -/
theorem hex_island_lower_bound (n : Nat) (hn : 2 ≤ n) :
    ∃ (h : UnitTri → Int) (L : List Hex),
      L.Nodup ∧ (∀ H ∈ L, isHexIsland n (by omega) h H) ∧
      3 * n * n + 14 ≤ 7 * L.length + 9 * n := by
  let centers := (hexVerts (0, 0) (n - 1)).filter isEisenstein
  have hc_nd : centers.Nodup := nodup_filter _ (hexVerts_nodup (0, 0) (n - 1))
  let smallHexs : List Hex := centers.map (fun c => ⟨c, 1, Nat.le_refl 1⟩)
  let rootHex : Hex := boardHex n (by omega)
  let L : List Hex := rootHex :: smallHexs
  have hroot_not_mem : rootHex ∉ smallHexs := by
    intro hm; rw [List.mem_map] at hm
    obtain ⟨c, _, heq⟩ := hm
    have hr := congrArg Hex.radius heq
    simp [rootHex, boardHex] at hr; omega
  have hsmall_nd : smallHexs.Nodup := by
    apply nodup_map _ hc_nd
    intro c1 c2 heq; exact congrArg Hex.center heq
  have hL_nd : L.Nodup := List.nodup_cons.mpr ⟨hroot_not_mem, hsmall_nd⟩
  have hL_lam : isLaminarSystem n (by omega) L := by
    refine ⟨hL_nd, ?_, ?_⟩
    · intro H hHL
      rw [List.mem_cons] at hHL
      rcases hHL with rfl | hHL
      · exact subHex_refl _
      · rw [List.mem_map] at hHL
        obtain ⟨c, hc, rfl⟩ := hHL
        have hcm := (mem_hexVerts (0, 0) (n - 1) c).mp (List.mem_filter.mp hc).1
        unfold subHex boardHex; rw [hexDist_symm]; simp only; omega
    · intro H1 h1 H2 h2
      rw [List.mem_cons] at h1 h2
      rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
      · exact Or.inl (subHex_refl _)
      · rw [List.mem_map] at h2
        obtain ⟨c2, hc2, rfl⟩ := h2
        have hcm := (mem_hexVerts (0, 0) (n - 1) c2).mp (List.mem_filter.mp hc2).1
        right; left; unfold subHex rootHex boardHex; rw [hexDist_symm]; simp only; omega
      · rw [List.mem_map] at h1
        obtain ⟨c1, hc1, rfl⟩ := h1
        have hcm := (mem_hexVerts (0, 0) (n - 1) c1).mp (List.mem_filter.mp hc1).1
        left; unfold subHex rootHex boardHex; rw [hexDist_symm]; simp only; omega
      · rw [List.mem_map] at h1 h2
        obtain ⟨c1, hc1, rfl⟩ := h1
        obtain ⟨c2, hc2, rfl⟩ := h2
        by_cases heq : c1 = c2
        · subst heq; exact Or.inl (subHex_refl _)
        · right; right; unfold disjHex; simp only
          have hd := eisenstein_disjoint c1 c2 (List.mem_filter.mp hc1).2 (List.mem_filter.mp hc2).2 heq
          omega
  -- Count: every p ∈ hexVerts (0, 0) (n - 2) is in hexVerts c 1 for some c ∈ centers!
  have hcov_n2 : ∀ p ∈ hexVerts (0, 0) (n - 2), p ∈ centers.flatMap (fun c => hexVerts c 1) := by
    intro p hp
    rw [mem_hexVerts] at hp
    obtain ⟨c, hce, hdcp⟩ := eisenstein_cover p
    rw [List.mem_flatMap]
    refine ⟨c, ?_, (mem_hexVerts c 1 p).mpr hdcp⟩
    rw [List.mem_filter]
    refine ⟨(mem_hexVerts (0, 0) (n - 1) c).mpr ?_, hce⟩
    have ht := hexDist_triangle (0, 0) p c
    rw [hexDist_symm p c] at ht
    omega
  have hle_cov := nodup_length_le_of_subset (hexVerts (0, 0) (n - 2))
    (centers.flatMap (fun c => hexVerts c 1)) (hexVerts_nodup (0, 0) (n - 2)) hcov_n2
  rw [hexVerts_length, List.length_flatMap] at hle_cov
  have hmap7 : (centers.map (fun c => (hexVerts c 1).length)).sum = 7 * centers.length := by
    have hconst : ∀ (l : List Pt), (l.map (fun c => (hexVerts c 1).length)).sum = 7 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ihr =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hexVerts_length a 1, ihr]; unfold hexSize; omega
    exact hconst centers
  rw [hmap7] at hle_cov
  have hL_len : L.length = 1 + centers.length := by
    simp [L, smallHexs]; omega
  -- Arithmetic: hexSize (n - 2) + 7 = 3*(n-2)^2 + 3*(n-2) + 8 = 3n^2 - 9n + 14!
  have harith : 3 * n * n + 14 = hexSize (n - 2) + 7 + 9 * n := by
    unfold hexSize
    have hsub : n = (n - 2) + 2 := by omega
    have hmul : 3 * n * n = 3 * (n - 2) * (n - 2) + 12 * (n - 2) + 12 := by
      calc 3 * n * n = 3 * ((n - 2) + 2) * ((n - 2) + 2) := by rw [← hsub]
        _ = (3 * (n - 2) + 6) * ((n - 2) + 2) := by rw [Nat.mul_add 3]
        _ = 3 * (n - 2) * (n - 2) + 12 * (n - 2) + 12 := by rw [Nat.add_mul, Nat.mul_add]; omega
    omega
  refine ⟨depthHeight L, L, hL_nd, laminar_realization n (by omega) L hL_lam, ?_⟩
  omega

/-- Theorem C2 (Exact Quadratic Asymptotic Density = 3/7):
    For every precision M ≥ 1 and every n ≥ 12 * M, there exists a hexagonal island system L
    on H(n) whose size satisfies |7 * |L| - 3 * n²| * M ≤ n², and every hexagonal island system
    on H(n) satisfies 7 * |L| ≤ 3 * n² + 3 * n + 1. -/
theorem hex_island_asymptotic_density (M : Nat) (hM : 1 ≤ M) (n : Nat) (hn : 12 * M ≤ n) :
    ∃ (h : UnitTri → Int) (L : List Hex),
      L.Nodup ∧ (∀ H ∈ L, isHexIsland n (by omega) h H) ∧
      ((7 * L.length : Int) - 3 * (n : Int) * (n : Int)).natAbs * M ≤ n * n := by
  obtain ⟨h, L, hnd, his, hlb⟩ := hex_island_lower_bound n (by omega)
  have hub := hex_island_upper_bound n (by omega) h L hnd his
  refine ⟨h, L, hnd, his, ?_⟩
  have hcast : ((3 * n * n : Nat) : Int) = 3 * (n : Int) * (n : Int) := by
    simp [Int.natCast_mul]
  have hdiff : ((7 * L.length : Int) - 3 * (n : Int) * (n : Int)).natAbs ≤ 9 * n := by
    rw [← hcast]; omega
  have hmul : ((7 * L.length : Int) - 3 * (n : Int) * (n : Int)).natAbs * M ≤ (9 * n) * M :=
    Nat.mul_le_mul_right M hdiff
  have h9M : 9 * n * M ≤ n * n := by
    have : 9 * M ≤ n := by omega
    calc 9 * n * M = n * (9 * M) := by rw [Nat.mul_comm 9 n, Nat.mul_assoc]
      _ ≤ n * n := Nat.mul_le_mul_left n this
  exact Nat.le_trans hmul h9M

/-! ## Section 6: Exact Minimum Size of Maximal Hexagonal Island Systems g_hex(n) = n -/

/-- A maximal laminar system of hexagons on `H(n)`. -/
def isMaximalHexSystem (n : Nat) (hn : 1 ≤ n) (L : List Hex) : Prop :=
  isLaminarSystem n hn L ∧
  ∀ H : Hex, subHex H (boardHex n hn) → (∀ K ∈ L, compatHex H K) → H ∈ L

/-- Equivalence with height-function island systems: for any maximal laminar system `L`,
    the hexagonal islands of `depthHeight L` are *precisely* the members of `L`. -/
theorem maximal_exact_islands (n : Nat) (hn : 1 ≤ n) (L : List Hex)
    (hmax : isMaximalHexSystem n hn L) :
    ∀ H : Hex, isHexIsland n hn (depthHeight L) H ↔ H ∈ L := by
  intro H
  constructor
  · intro his
    apply hmax.2 H his.1
    intro K hKL
    exact island_compat n hn (depthHeight L) H K his (laminar_realization n hn L hmax.1 K hKL)
  · intro hHL
    exact laminar_realization n hn L hmax.1 H hHL

/-- The concentric chain `{B(0, 1), B(0, 2), ..., B(0, n)}` of length `n`. -/
def chainHex (n : Nat) : List Hex :=
  (List.range n).map (fun i => ⟨(0, 0), i + 1, Nat.succ_le_succ (Nat.zero_le i)⟩)

theorem chainHex_length (n : Nat) : (chainHex n).length = n := by
  unfold chainHex; rw [List.length_map, List.length_range]

/-- Theorem D1 (Upper Bound g_hex(n) ≤ n): For every n ≥ 1, the concentric chain `chainHex n`
    is a maximal hexagonal island system on `H(n)` of size `n` (realized exactly by `depthHeight`). -/
theorem g_hex_upper_bound (n : Nat) (hn : 1 ≤ n) :
    isMaximalHexSystem n hn (chainHex n) ∧ (chainHex n).length = n := by
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, chainHex_length n⟩
  · -- Nodup
    unfold chainHex
    apply nodup_map _ List.nodup_range
    intro i j hij
    have hr := congrArg Hex.radius hij
    simp only at hr; omega
  · -- All subHex of boardHex n
    intro H hH
    unfold chainHex at hH; rw [List.mem_map] at hH
    obtain ⟨i, hi, rfl⟩ := hH
    rw [List.mem_range] at hi
    unfold subHex boardHex; rw [hexDist_self]; simp only; omega
  · -- Pairwise compatHex
    intro H1 h1 H2 h2
    unfold chainHex at h1 h2; rw [List.mem_map] at h1 h2
    obtain ⟨i1, _, rfl⟩ := h1; obtain ⟨i2, _, rfl⟩ := h2
    by_cases hle : i1 ≤ i2
    · left; unfold subHex; rw [hexDist_self]; simp only; omega
    · right; left; unfold subHex; rw [hexDist_self]; simp only; omega
  · -- Maximality
    intro H hsub hcomp
    by_cases hc : H.center = (0, 0)
    · unfold chainHex; rw [List.mem_map]
      unfold subHex boardHex at hsub; rw [hc, hexDist_self] at hsub; simp only at hsub
      have hpos := H.radius_pos
      refine ⟨H.radius - 1, List.mem_range.mpr (by omega), ?_⟩
      rcases H with ⟨c, r, hp⟩; simp only at hc hsub hpos ⊢
      subst hc
      have hr : r - 1 + 1 = r := by omega
      congr 1
    · exfalso
      have hd_pos : 0 < hexDist H.center (0, 0) := by
        by_cases h0 : hexDist H.center (0, 0) = 0
        · exact absurd ((hexDist_eq_zero _ _).mp h0) hc
        · omega
      unfold subHex boardHex at hsub; simp only at hsub
      have hpos := H.radius_pos
      let k := hexDist H.center (0, 0) + H.radius - 1
      have hk1 : 1 ≤ k := by omega
      have hkn : k < n := by omega
      let K : Hex := ⟨(0, 0), k, hk1⟩
      have hKm : K ∈ chainHex n := by
        unfold chainHex; rw [List.mem_map]
        refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        unfold K; congr 1; omega
      have hHK := hcomp K hKm
      rcases hHK with h1 | h2 | h3
      · unfold subHex K at h1; simp only at h1; omega
      · unfold subHex K at h2; rw [hexDist_symm] at h2; simp only at h2; omega
      · unfold disjHex K at h3; simp only at h3; omega

/-- Algebraic core for n ≥ 5: for any list `rs` of ≥ 2 positive radii with sum `s`,
    ∑ hexSize(r_i + 1) ≤ max (3s² + 3s + 20) (19s). -/
theorem sum_hexSize_succ_bound :
    ∀ (rs : List Nat), 2 ≤ rs.length → (∀ r ∈ rs, 1 ≤ r) →
      (rs.map (fun r => hexSize (r + 1))).sum ≤
        max (3 * rs.sum * rs.sum + 3 * rs.sum + 20) (19 * rs.sum) := by
  intro rs
  induction rs with
  | nil => intro h; simp at h
  | cons a rest ih =>
    intro hlen hpos
    have ha : 1 ≤ a := hpos a (List.mem_cons_self ..)
    have hrest_pos : ∀ r ∈ rest, 1 ≤ r := fun r hr => hpos r (List.mem_cons_of_mem a hr)
    have hhex_a : hexSize (a + 1) = 3 * a * a + 9 * a + 7 := by
      unfold hexSize
      have h1 : 3 * (a + 1) * (a + 1) = 3 * a * a + 6 * a + 3 := by
        rw [Nat.mul_add 3, Nat.add_mul, Nat.mul_add]; omega
      omega
    cases rest with
    | nil => simp at hlen
    | cons b bs =>
      cases bs with
      | nil =>
        -- Base case: rs = [a, b]
        have hb : 1 ≤ b := hrest_pos b (List.mem_cons_self ..)
        have hhex_b : hexSize (b + 1) = 3 * b * b + 9 * b + 7 := by
          unfold hexSize
          have h1 : 3 * (b + 1) * (b + 1) = 3 * b * b + 6 * b + 3 := by
            rw [Nat.mul_add 3, Nat.add_mul, Nat.mul_add]; omega
          omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [hhex_a, hhex_b]
        apply Nat.le_trans _ (Nat.le_max_left _ _)
        -- Need: 3a² + 9a + 7 + 3b² + 9b + 7 ≤ 3(a+b)² + 3(a+b) + 20
        -- i.e. 6(a+b) ≤ 6ab + 6, i.e. (a-1)(b-1) ≥ 0!
        have hab : a + b ≤ a * b + 1 := by
          have h1 : 0 ≤ (a - 1) * (b - 1) := Nat.zero_le _
          have ha1 : a = (a - 1) + 1 := by omega
          have hb1 : b = (b - 1) + 1 := by omega
          have hmul : a * b = (a - 1) * (b - 1) + (a - 1) + (b - 1) + 1 := by
            calc a * b = ((a - 1) + 1) * ((b - 1) + 1) := by rw [← ha1, ← hb1]
              _ = (a - 1) * (b - 1) + (a - 1) + (b - 1) + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
          omega
        have hsq : 3 * (a + b) * (a + b) = 3 * a * a + 6 * (a * b) + 3 * b * b := by
          rw [Nat.mul_add 3, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have h1 : 3 * a * b = 3 * (a * b) := Nat.mul_assoc 3 a b
          have h2 : 3 * b * a = 3 * (a * b) := by rw [Nat.mul_assoc 3 b a, Nat.mul_comm b a]
          omega
        omega
      | cons c cs =>
        -- Inductive step: rlist = b :: c :: cs has length ≥ 2!
        let rlist := b :: c :: cs
        have hrest_len : 2 ≤ rlist.length := by simp [rlist]
        have hih := ih hrest_len hrest_pos
        let s' := rlist.sum
        have hs'_ge2 : 2 ≤ s' := by
          have hb := hrest_pos b (List.mem_cons_self ..)
          have hc := hrest_pos c (List.mem_cons_of_mem b (List.mem_cons_self ..))
          simp only [s', rlist, List.sum_cons]; omega
        have hsum_cons : (a :: rlist).sum = a + s' := rfl
        have hmap_cons : ((a :: rlist).map (fun r => hexSize (r + 1))).sum =
            hexSize (a + 1) + (rlist.map (fun r => hexSize (r + 1))).sum := rfl
        change ((a :: rlist).map (fun r => hexSize (r + 1))).sum ≤
          max (3 * (a :: rlist).sum * (a :: rlist).sum + 3 * (a :: rlist).sum + 20) (19 * (a :: rlist).sum)
        rw [hmap_cons, hsum_cons, hhex_a]
        have hsq_split : 3 * (a + s') * (a + s') = 3 * a * a + 6 * (a * s') + 3 * s' * s' := by
          rw [Nat.mul_add 3, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have h1 : 3 * a * s' = 3 * (a * s') := Nat.mul_assoc 3 a s'
          have h2 : 3 * s' * a = 3 * (a * s') := by rw [Nat.mul_assoc 3 s' a, Nat.mul_comm s' a]
          omega
        by_cases hcase : 19 * s' ≤ 3 * s' * s' + 3 * s' + 20
        · have hih' : (rlist.map (fun r => hexSize (r + 1))).sum ≤ 3 * s' * s' + 3 * s' + 20 := by
            have := Nat.max_eq_left hcase; rw [this] at hih; exact hih
          by_cases hsmall : a = 1 ∧ s' = 2
          · rcases hsmall with ⟨rfl, hs2⟩
            have hrest_eq : rlist = [1, 1] := by
              have hb := hrest_pos b (List.mem_cons_self ..)
              have hc := hrest_pos c (List.mem_cons_of_mem b (List.mem_cons_self ..))
              cases cs with
              | nil =>
                simp only [s', rlist, List.sum_cons, List.sum_nil] at hs2
                have hb1 : b = 1 := by omega
                have hc1 : c = 1 := by omega
                subst hb1; subst hc1; rfl
              | cons d ds =>
                have hd := hrest_pos d (List.mem_cons_of_mem b (List.mem_cons_of_mem c (List.mem_cons_self ..)))
                simp only [s', rlist, List.sum_cons] at hs2; omega
            rw [hrest_eq, hs2]; unfold hexSize; simp
          · apply Nat.le_trans _ (Nat.le_max_left _ _)
            have has' : a + 2 ≤ a * s' := by
              by_cases ha2 : 2 ≤ a
              · have : 2 * s' ≤ a * s' := Nat.mul_le_mul_right s' ha2
                have : a * 2 ≤ a * s' := Nat.mul_le_mul_left a hs'_ge2
                omega
              · have ha1 : a = 1 := by omega
                have hs3 : 3 ≤ s' := by omega
                rw [ha1, Nat.one_mul]; omega
            omega
        · have hih' : (rlist.map (fun r => hexSize (r + 1))).sum ≤ 19 * s' := by
            have := Nat.max_eq_right (Nat.le_of_not_le hcase); rw [this] at hih; exact hih
          by_cases ha1 : a = 1
          · subst ha1
            apply Nat.le_trans _ (Nat.le_max_right _ _)
            omega
          · have ha2 : 2 ≤ a := by omega
            apply Nat.le_trans _ (Nat.le_max_left _ _)
            have h3 : 2 * s' ≤ s' * s' := Nat.mul_le_mul_right s' hs'_ge2
            have h5 : 12 * (s' - 1) + 6 * a ≤ 6 * (a * s') := by
              have hs'1 : s' = (s' - 1) + 1 := by omega
              have hmul : a * s' = a * (s' - 1) + a := by
                calc a * s' = a * ((s' - 1) + 1) := by rw [← hs'1]
                  _ = a * (s' - 1) + a := by rw [Nat.mul_add, Nat.mul_one]
              have h2s : 2 * (s' - 1) ≤ a * (s' - 1) := Nat.mul_le_mul_right (s' - 1) ha2
              omega
            have h3s : 3 * (2 * s') ≤ 3 * s' * s' := by
              rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 h3
            omega

theorem sum_hexSize_succ_lt (n : Nat) (hn : 5 ≤ n) (rs : List Nat)
    (hlen : 2 ≤ rs.length) (hpos : ∀ r ∈ rs, 1 ≤ r) (hsum : rs.sum + 2 ≤ n) :
    (rs.map (fun r => hexSize (r + 1))).sum < hexSize (n - 1) := by
  have hbd := sum_hexSize_succ_bound rs hlen hpos
  have hs_le : rs.sum ≤ n - 2 := by omega
  have h1 : 3 * rs.sum * rs.sum + 3 * rs.sum + 20 < hexSize (n - 1) := by
    unfold hexSize
    have hsq : rs.sum * rs.sum ≤ (n - 2) * (n - 2) := Nat.mul_le_mul hs_le hs_le
    have hsq3 : 3 * rs.sum * rs.sum ≤ 3 * (n - 2) * (n - 2) := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hsq
    have hn1 : 3 * (n - 1) * (n - 1) = 3 * (n - 2) * (n - 2) + 6 * (n - 2) + 3 := by
      have hsub : n - 1 = (n - 2) + 1 := by omega
      calc 3 * (n - 1) * (n - 1) = 3 * ((n - 2) + 1) * ((n - 2) + 1) := by rw [← hsub]
        _ = (3 * (n - 2) + 3) * ((n - 2) + 1) := by rw [Nat.mul_add 3, Nat.mul_one]
        _ = 3 * (n - 2) * (n - 2) + 6 * (n - 2) + 3 := by rw [Nat.add_mul, Nat.mul_add]; omega
    omega
  have h2 : 19 * rs.sum < hexSize (n - 1) := by
    unfold hexSize
    have h19 : 19 * rs.sum ≤ 19 * (n - 2) := Nat.mul_le_mul_left 19 hs_le
    have hquad : 3 * (n - 1) * (n - 1) + 3 * (n - 1) + 1 =
        3 * (n - 5) * (n - 5) + 27 * (n - 5) + 61 := by
      have hsub : n - 1 = (n - 5) + 4 := by omega
      calc 3 * (n - 1) * (n - 1) + 3 * (n - 1) + 1
          = 3 * ((n - 5) + 4) * ((n - 5) + 4) + 3 * ((n - 5) + 4) + 1 := by rw [← hsub]
        _ = (3 * (n - 5) + 12) * ((n - 5) + 4) + 3 * (n - 5) + 13 := by
            have h34 : 3 * ((n - 5) + 4) = 3 * (n - 5) + 12 := by rw [Nat.mul_add 3]
            rw [h34]; omega
        _ = 3 * (n - 5) * (n - 5) + 27 * (n - 5) + 61 := by rw [Nat.add_mul, Nat.mul_add]; omega
    omega
  omega

/-- For n = 4: any point `c` at distance ≥ 2 from `(0, 0)` has at least 3 points of `B(c, 2)`
    lying outside `B(0, 3)`, so `|B(c, 2) ∩ B(0, 3)| ≤ 16`. -/
theorem n4_ball_inter_le_16 (c : Pt) (h2 : 2 ≤ hexDist (0, 0) c) :
    ((hexVerts c 2).filter (fun p => decide (hexDist (0, 0) p ≤ 3))).length ≤ 16 := by
  rcases c with ⟨x, y⟩
  have hex3 : ∃ p1 p2 p3 : Pt, p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      hexDist (x, y) p1 ≤ 2 ∧ hexDist (x, y) p2 ≤ 2 ∧ hexDist (x, y) p3 ≤ 2 ∧
      4 ≤ hexDist (0, 0) p1 ∧ 4 ≤ hexDist (0, 0) p2 ∧ 4 ≤ hexDist (0, 0) p3 := by
    have hcases : x ≥ 2 ∨ x ≤ -2 ∨ y ≥ 2 ∨ y ≤ -2 ∨ x + y ≥ 2 ∨ x + y ≤ -2 := by
      unfold hexDist at h2; simp only at h2; omega
    rcases hcases with hx | hx | hy | hy | hz | hz
    · refine ⟨(x + 2, y), (x + 2, y - 1), (x + 2, y - 2),
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega⟩
    · refine ⟨(x - 2, y), (x - 2, y + 1), (x - 2, y + 2),
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega⟩
    · refine ⟨(x, y + 2), (x - 1, y + 2), (x - 2, y + 2),
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega⟩
    · refine ⟨(x, y - 2), (x + 1, y - 2), (x + 2, y - 2),
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega⟩
    · refine ⟨(x + 2, y), (x + 1, y + 1), (x, y + 2),
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega⟩
    · refine ⟨(x - 2, y), (x - 1, y - 1), (x, y - 2),
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by intro h; simp only [Prod.mk.injEq] at h; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega,
        by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega, by unfold hexDist; simp only; omega⟩
  obtain ⟨p1, p2, p3, h12, h13, h23, hd1, hd2, hd3, ho1, ho2, ho3⟩ := hex3
  let F := (hexVerts (x, y) 2).filter (fun p => decide (hexDist (0, 0) p ≤ 3))
  have hFnd : F.Nodup := nodup_filter _ (hexVerts_nodup (x, y) 2)
  have hnotF : ∀ p, 4 ≤ hexDist (0, 0) p → p ∉ F := by
    intro p ho hm; have := (List.mem_filter.mp hm).2; simp at this; omega
  have h3nd : (p1 :: p2 :: p3 :: F).Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, hFnd⟩
    · simp only [List.mem_cons, not_or]; exact ⟨h12, h13, hnotF p1 ho1⟩
    · simp only [List.mem_cons, not_or]; exact ⟨h23, hnotF p2 ho2⟩
    · exact hnotF p3 ho3
  have hsub : ∀ p ∈ p1 :: p2 :: p3 :: F, p ∈ hexVerts (x, y) 2 := by
    intro p hp; simp only [List.mem_cons] at hp
    rcases hp with h | h | h | hp
    · rw [h]; exact (mem_hexVerts (x, y) 2 p1).mpr hd1
    · rw [h]; exact (mem_hexVerts (x, y) 2 p2).mpr hd2
    · rw [h]; exact (mem_hexVerts (x, y) 2 p3).mpr hd3
    · exact (List.mem_filter.mp hp).1
  have hle := nodup_length_le_of_subset (p1 :: p2 :: p3 :: F) (hexVerts (x, y) 2) h3nd hsub
  rw [hexVerts_length] at hle
  unfold hexSize at hle
  simp only [List.length_cons] at hle
  dsimp only [F] at hle
  omega

/-- Key geometric step: given a proper sub-hexagon `H1 ⊂ H` with `H1.radius + 2 ≤ H.radius`,
    there exists a hexagon `H'` with `H'.radius = H1.radius + 1` strictly between `H1` and `H`. -/
theorem exists_intermediate_hex (H1 H : Hex) (hsub : subHex H1 H) (hgap : H1.radius + 2 ≤ H.radius) :
    ∃ H' : Hex, H'.radius = H1.radius + 1 ∧ subHex H1 H' ∧ subHex H' H ∧ H' ≠ H1 ∧ H' ≠ H := by
  unfold subHex at hsub
  by_cases h0 : hexDist H1.center H.center = 0
  · refine ⟨⟨H1.center, H1.radius + 1, by omega⟩, rfl, ?_, ?_, ?_, ?_⟩
    · unfold subHex; rw [hexDist_self]; simp only; omega
    · unfold subHex; simp only; omega
    · intro heq; have := congrArg Hex.radius heq; simp at this
    · intro heq; have := congrArg Hex.radius heq; simp at this; omega
  · have hpos : 0 < hexDist H1.center H.center := by omega
    obtain ⟨c', hc1, hc2⟩ := hex_step_toward H1.center H.center hpos
    refine ⟨⟨c', H1.radius + 1, by omega⟩, rfl, ?_, ?_, ?_, ?_⟩
    · unfold subHex; simp only; omega
    · unfold subHex; simp only; omega
    · intro heq; have := congrArg Hex.radius heq; simp at this
    · intro heq; have := congrArg Hex.radius heq; simp at this; omega

/-- Core inductive lower bound for maximal laminar systems inside any hexagon `H`. -/
theorem g_hex_lower_bound_aux :
    ∀ (r : Nat) (H : Hex), H.radius = r → ∀ (L : List Hex),
      L.Nodup → (∀ K ∈ L, subHex K H) → (∀ K1 ∈ L, ∀ K2 ∈ L, compatHex K1 K2) →
      (∀ K : Hex, subHex K H → (∀ X ∈ L, compatHex K X) → K ∈ L) →
      r ≤ L.length := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro H hHr L hLnd hLsub hLcomp hLmax
    have hr_pos : 1 ≤ r := by rw [← hHr]; exact H.radius_pos
    -- H itself MUST be in L!
    have hHL : H ∈ L := hLmax H (subHex_refl H) (fun X hX => Or.inr (Or.inl (hLsub X hX)))
    by_cases hr1 : r = 1
    · subst hr1; exact List.length_pos_of_mem hHL
    have hr2 : 2 ≤ r := by omega
    -- Proper sub-islands L' = L.filter (· ≠ H)
    let L' := L.filter (fun K => decide (K ≠ H))
    have hL'_nd : L'.Nodup := nodup_filter _ hLnd
    have hL_ge : L'.length + 1 ≤ L.length := by
      have hsub : ∀ x ∈ H :: L', x ∈ L := by
        intro x hx; rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hHL
        · exact (List.mem_filter.mp hx).1
      have hHnot : H ∉ L' := by intro hm; have := (List.mem_filter.mp hm).2; simp at this
      have hle := nodup_length_le_of_subset (H :: L') L (List.nodup_cons.mpr ⟨hHnot, hL'_nd⟩) hsub
      simp only [List.length_cons] at hle; exact hle
    -- Maximal elements M of L'
    let isMaxB (K : Hex) : Bool := L'.all (fun X => decide (X = K ∨ ¬subHex K X))
    let M := L'.filter isMaxB
    have hM_nd : M.Nodup := nodup_filter _ hL'_nd
    have hM_sub_L' : ∀ K ∈ M, K ∈ L' := fun K hK => (List.mem_filter.mp hK).1
    have hM_max : ∀ K ∈ M, ∀ X ∈ L', subHex K X → X = K := by
      intro K hKM X hXL' hKX
      have hall := (List.mem_filter.mp hKM).2
      simp only [isMaxB, List.all_eq_true, decide_eq_true_eq] at hall
      rcases hall X hXL' with h | h
      · exact h
      · exact absurd hKX h
    have hM_prop : ∀ K ∈ M, K.radius < r := by
      intro K hKM
      have hKL' := hM_sub_L' K hKM
      have hKL := (List.mem_filter.mp hKL').1
      have hKne : K ≠ H := by have := (List.mem_filter.mp hKL').2; simp at this; exact this
      have hsubK := hLsub K hKL
      unfold subHex at hsubK
      by_cases hlt : K.radius < r
      · exact hlt
      · exfalso
        have hreq : K.radius = H.radius := by omega
        have hdeq : hexDist K.center H.center = 0 := by omega
        have hceq := (hexDist_eq_zero _ _).mp hdeq
        rcases K with ⟨kc, kr, kp⟩; rcases H with ⟨hc, hr', hp⟩
        simp only at hreq hceq; subst hreq; subst hceq; exact hKne rfl
    have hM_disj : ∀ K1 ∈ M, ∀ K2 ∈ M, K1 ≠ K2 → disjHex K1 K2 := by
      intro K1 h1 K2 h2 hne
      have hc := hLcomp K1 (List.mem_filter.mp (hM_sub_L' K1 h1)).1 K2 (List.mem_filter.mp (hM_sub_L' K2 h2)).1
      rcases hc with h12 | h21 | hd
      · exact absurd (hM_max K1 h1 K2 (hM_sub_L' K2 h2) h12).symm hne
      · exact absurd (hM_max K2 h2 K1 (hM_sub_L' K1 h1) h21) hne
      · exact hd
    -- Every X ∈ L' is contained in some K ∈ M
    have hL'_in_M : ∀ X ∈ L', ∃ K ∈ M, subHex X K := by
      intro X hXL'
      obtain ⟨K, hKL', hXK, hKmax⟩ := exists_maximal_super L' X hXL'
      refine ⟨K, List.mem_filter.mpr ⟨hKL', ?_⟩, hXK⟩
      simp only [isMaxB, List.all_eq_true, decide_eq_true_eq]
      intro Y hYL'
      by_cases hKY : subHex K Y
      · exact Or.inl (hKmax Y hYL' hKY)
      · exact Or.inr hKY
    -- Each K ∈ M has a maximal subsystem subList K of size ≥ K.radius, and they are pairwise disjoint in L'!
    let subList (K : Hex) : List Hex := L'.filter (fun X => decide (subHex X K))
    have hsub_ge : ∀ K ∈ M, K.radius ≤ (subList K).length := by
      intro K hKM
      apply ih K.radius (hM_prop K hKM) K rfl (subList K)
      · exact nodup_filter _ hL'_nd
      · intro X hX; have := (List.mem_filter.mp hX).2; simp at this; exact this
      · intro X1 h1 X2 h2
        exact hLcomp X1 (List.mem_filter.mp (List.mem_filter.mp h1).1).1
                     X2 (List.mem_filter.mp (List.mem_filter.mp h2).1).1
      · intro Z hZK hZcomp
        -- Show Z ∈ L' by showing Z is compatible with ALL X ∈ L!
        have hZH : subHex Z H := subHex_trans hZK (hLsub K (List.mem_filter.mp (hM_sub_L' K hKM)).1)
        have hZneH : Z ≠ H := by
          intro heq; subst heq; have := hM_prop K hKM; unfold subHex at hZK; omega
        have hZL : Z ∈ L := by
          apply hLmax Z hZH
          intro X hXL
          by_cases hXH : X = H
          · subst hXH; exact Or.inl hZH
          · have hXL' : X ∈ L' := List.mem_filter.mpr ⟨hXL, by simp [hXH]⟩
            by_cases hXK : subHex X K
            · exact hZcomp X (List.mem_filter.mpr ⟨hXL', by simp [hXK]⟩)
            · -- Since X ∈ L' and ¬subHex X K, X is disjoint from K (by maximality of K in L'!)
              have hcompXK := hLcomp X hXL K (List.mem_filter.mp (hM_sub_L' K hKM)).1
              rcases hcompXK with h1 | h2 | hdisj
              · exact absurd h1 hXK
              · have heq := hM_max K hKM X hXL' h2; subst heq; exact Or.inl hZK
              · right; right
                rw [disjHex_iff_disjoint]
                intro p ⟨hpZ, hpX⟩
                exact (disjHex_iff_disjoint X K).mp hdisj p ⟨hpX, (subHex_iff_subset Z K).mp hZK p hpZ⟩
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hZL, by simp [hZneH]⟩, by simp [hZK]⟩
    -- The lists `subList K` for `K ∈ M` are pairwise disjoint and contained in L'!
    have hflat_nd : (M.flatMap subList).Nodup := by
      apply nodup_flatMap hM_nd
      · intro K _; exact nodup_filter _ hL'_nd
      · intro K1 h1 K2 h2 hne X hX1 hX2
        have h1' : subHex X K1 := by have := (List.mem_filter.mp hX1).2; simp at this; exact this
        have h2' : subHex X K2 := by have := (List.mem_filter.mp hX2).2; simp at this; exact this
        have hd := hM_disj K1 h1 K2 h2 hne
        have hin1 : inHex K1 X.center := (subHex_iff_subset X K1).mp h1' X.center (by unfold inHex; rw [hexDist_self]; exact Nat.zero_le _)
        have hin2 : inHex K2 X.center := (subHex_iff_subset X K2).mp h2' X.center (by unfold inHex; rw [hexDist_self]; exact Nat.zero_le _)
        exact (disjHex_iff_disjoint K1 K2).mp hd X.center ⟨hin1, hin2⟩
    have hflat_sub : ∀ X ∈ M.flatMap subList, X ∈ L' := by
      intro X hX; rw [List.mem_flatMap] at hX
      obtain ⟨K, _, hXK⟩ := hX; exact (List.mem_filter.mp hXK).1
    have hL'_ge_sum : (M.map Hex.radius).sum ≤ L'.length := by
      have hle := nodup_length_le_of_subset (M.flatMap subList) L' hflat_nd hflat_sub
      rw [List.length_flatMap] at hle
      have hsum_le : (M.map Hex.radius).sum ≤ (M.map (fun K => (subList K).length)).sum := by
        have hgen : ∀ (l : List Hex), (∀ K ∈ l, K.radius ≤ (subList K).length) →
            (l.map Hex.radius).sum ≤ (l.map (fun K => (subList K).length)).sum := by
          intro l hl; induction l with
          | nil => simp
          | cons a rest ihr =>
            simp only [List.map_cons, List.sum_cons]
            have ha := hl a (List.mem_cons_self ..)
            have hr := ihr (fun K hK => hl K (List.mem_cons_of_mem a hK))
            omega
        exact hgen M hsub_ge
      omega
    -- Now case split on M.length: 0, 1, or ≥ 2!
    cases hM : M with
    | nil =>
      -- M = [] means L' = [], so B(H.center, 1) can be added to L!
      exfalso
      let H1 : Hex := ⟨H.center, 1, Nat.le_refl 1⟩
      have hH1sub : subHex H1 H := by unfold subHex H1; rw [hexDist_self]; simp only; omega
      have hH1neH : H1 ≠ H := by intro heq; have := congrArg Hex.radius heq; simp [H1] at this; omega
      have hH1L : H1 ∈ L := by
        apply hLmax H1 hH1sub
        intro X hXL
        by_cases hXH : X = H
        · subst hXH; exact Or.inl hH1sub
        · exfalso
          obtain ⟨K, hKM, _⟩ := hL'_in_M X (List.mem_filter.mpr ⟨hXL, by simp [hXH]⟩)
          rw [hM] at hKM; simp at hKM
      obtain ⟨K, hKM, _⟩ := hL'_in_M H1 (List.mem_filter.mpr ⟨hH1L, by simp [hH1neH]⟩)
      rw [hM] at hKM; simp at hKM
    | cons H1 rest =>
      cases rest with
      | nil =>
        -- M = [H1]: if H1.radius + 2 ≤ r, insert intermediate hexagon H' between H1 and H!
        have hH1M : H1 ∈ M := by rw [hM]; exact List.mem_cons_self ..
        have hH1sub : subHex H1 H := hLsub H1 (List.mem_filter.mp (hM_sub_L' H1 hH1M)).1
        by_cases hgap : H1.radius + 2 ≤ H.radius
        · exfalso
          obtain ⟨H', _, h1', h'H, hne1, hneH⟩ := exists_intermediate_hex H1 H hH1sub hgap
          have hH'L : H' ∈ L := by
            apply hLmax H' h'H
            intro X hXL
            by_cases hXH : X = H
            · subst hXH; exact Or.inl h'H
            · obtain ⟨K, hKM, hXK⟩ := hL'_in_M X (List.mem_filter.mpr ⟨hXL, by simp [hXH]⟩)
              rw [hM, List.mem_singleton] at hKM; subst hKM
              exact Or.inr (Or.inl (subHex_trans hXK h1'))
          obtain ⟨K, hKM, hH'K⟩ := hL'_in_M H' (List.mem_filter.mpr ⟨hH'L, by simp [hneH]⟩)
          rw [hM, List.mem_singleton] at hKM; subst hKM
          exact hne1 (subHex_antisymm hH'K h1')
        · simp only [hM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hL'_ge_sum
          omega
      | cons H2 bs =>
        -- M has ≥ 2 elements! If (M.map Hex.radius).sum + 1 ≥ r, done!
        by_cases hok : r ≤ (M.map Hex.radius).sum + 1
        · omega
        exfalso
        have hsum_le : (M.map Hex.radius).sum + 2 ≤ r := by omega
        -- Check r = 2 or r = 3: impossible since M has ≥ 2 elements of radius ≥ 1 so sum ≥ 2!
        have hH1M : H1 ∈ M := by rw [hM]; exact List.mem_cons_self ..
        have hH2M : H2 ∈ M := by rw [hM]; exact List.mem_cons_of_mem H1 (List.mem_cons_self ..)
        have hp1 := H1.radius_pos; have hp2 := H2.radius_pos
        have hsum_ge2 : 2 ≤ (M.map Hex.radius).sum := by
          simp only [hM, List.map_cons, List.sum_cons]; omega
        -- So r ≥ 4!
        -- Helper: if there exists c ∈ hexVerts H.center (r - 1) such that ∀ K ∈ M, K.radius + 1 < hexDist c K.center,
        -- then B(c, 1) can be added to L, contradicting maximality!
        have add_unit_contradiction : ∀ c : Pt, hexDist H.center c ≤ r - 1 →
            (∀ K ∈ M, K.radius + 1 < hexDist c K.center) → False := by
          intro c hc hdisjM
          let U : Hex := ⟨c, 1, Nat.le_refl 1⟩
          have hUH : subHex U H := by unfold subHex U; rw [hexDist_symm]; simp only; omega
          have hUneH : U ≠ H := by intro heq; have := congrArg Hex.radius heq; simp [U] at this; omega
          have hUL : U ∈ L := by
            apply hLmax U hUH
            intro X hXL
            by_cases hXH : X = H
            · subst hXH; exact Or.inl hUH
            · obtain ⟨K, hKM, hXK⟩ := hL'_in_M X (List.mem_filter.mpr ⟨hXL, by simp [hXH]⟩)
              right; right
              have hdUK : disjHex U K := by unfold disjHex U; simp only; have := hdisjM K hKM; omega
              rw [disjHex_iff_disjoint]
              intro p ⟨hpU, hpX⟩
              exact (disjHex_iff_disjoint U K).mp hdUK p ⟨hpU, (subHex_iff_subset X K).mp hXK p hpX⟩
          obtain ⟨K, hKM, hUK⟩ := hL'_in_M U (List.mem_filter.mpr ⟨hUL, by simp [hUneH]⟩)
          have hdUK := hdisjM K hKM
          unfold subHex U at hUK; simp only at hUK; omega
        by_cases hr4 : r = 4
        · -- Case r = 4: bs = [], H1.radius = 1, H2.radius = 1!
          have hbs_nil : bs = [] := by
            cases bs with
            | nil => rfl
            | cons H3 _ =>
              have hp3 := H3.radius_pos
              simp only [hM, List.map_cons, List.sum_cons] at hsum_le; omega
          have hr1_eq : H1.radius = 1 := by
            simp only [hM, hbs_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum_le; omega
          have hr2_eq : H2.radius = 1 := by
            simp only [hM, hbs_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum_le; omega
          -- Shift to origin by t = (-H.center.1, -H.center.2)
          have hcancel : ∀ p : Pt, ptAdd (ptSub p H.center) H.center = p := by
            intro p; rcases p with ⟨a, b⟩; unfold ptAdd ptSub; ext <;> simp
          let c1 : Pt := ptSub H1.center H.center
          let c2 : Pt := ptSub H2.center H.center
          have hne12 : H1 ≠ H2 := by
            rw [hM, List.nodup_cons] at hM_nd
            intro heq; apply hM_nd.1; rw [heq]; exact List.mem_cons_self ..
          have hd12 : 3 ≤ hexDist c1 c2 := by
            have hd := hM_disj H1 hH1M H2 hH2M hne12
            unfold disjHex at hd; rw [hr1_eq, hr2_eq] at hd
            have htr : hexDist c1 c2 = hexDist H1.center H2.center := by
              have := hexDist_translate c1 c2 H.center
              rw [hcancel H1.center, hcancel H2.center] at this
              exact this.symm
            omega
          -- At least one of c1, c2 has hexDist (0, 0) c_i ≥ 2!
          have hge2 : 2 ≤ hexDist (0, 0) c1 ∨ 2 ≤ hexDist (0, 0) c2 := by
            have ht := hexDist_triangle c1 (0, 0) c2
            rw [hexDist_symm c1 (0, 0)] at ht; omega
          let F1 := (hexVerts c1 2).filter (fun p => decide (hexDist (0, 0) p ≤ 3))
          let F2 := (hexVerts c2 2).filter (fun p => decide (hexDist (0, 0) p ≤ 3))
          have hlen12 : (F1 ++ F2).length < (hexVerts (0, 0) 3).length := by
            rw [List.length_append, hexVerts_length]
            have hle1 : F1.length ≤ 19 := by
              have := List.length_filter_le (fun p => decide (hexDist (0, 0) p ≤ 3)) (hexVerts c1 2)
              rw [hexVerts_length] at this; unfold hexSize at this; exact this
            have hle2 : F2.length ≤ 19 := by
              have := List.length_filter_le (fun p => decide (hexDist (0, 0) p ≤ 3)) (hexVerts c2 2)
              rw [hexVerts_length] at this; unfold hexSize at this; exact this
            unfold hexSize
            rcases hge2 with h1 | h2
            · have hf1 : F1.length ≤ 16 := n4_ball_inter_le_16 c1 h1; omega
            · have hf2 : F2.length ≤ 16 := n4_ball_inter_le_16 c2 h2; omega
          -- Therefore there exists q ∈ hexVerts (0, 0) 3 NOT in F1 ++ F2!
          have hex_q : ∃ q ∈ hexVerts (0, 0) 3, q ∉ F1 ++ F2 :=
            Classical.byContradiction fun hall => by
              have hsub : ∀ q ∈ hexVerts (0, 0) 3, q ∈ F1 ++ F2 := fun q hq =>
                Classical.byContradiction fun hq' => hall ⟨q, hq, hq'⟩
              have hle := nodup_length_le_of_subset (hexVerts (0, 0) 3) (F1 ++ F2) (hexVerts_nodup (0, 0) 3) hsub
              omega
          obtain ⟨q, hq3, hqnot⟩ := hex_q
          rw [mem_hexVerts] at hq3
          apply add_unit_contradiction (ptAdd q H.center)
          · have h0 : ptAdd (0, 0) H.center = H.center := by
              unfold ptAdd; ext <;> simp
            have htr := hexDist_translate (0, 0) q H.center
            rw [h0] at htr
            rw [htr]; omega
          · intro K hKM
            rw [hM, hbs_nil] at hKM
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hKM
            rcases hKM with hK1 | hK2
            · rw [hK1, hr1_eq]
              have htr : hexDist (ptAdd q H.center) H1.center = hexDist q c1 := by
                have := hexDist_translate q c1 H.center
                rw [hcancel H1.center] at this; exact this
              rw [htr, hexDist_symm]
              by_cases hd : hexDist c1 q ≤ 2
              · exfalso; apply hqnot; rw [List.mem_append]; left
                exact List.mem_filter.mpr ⟨(mem_hexVerts c1 2 q).mpr hd, by simp [hq3]⟩
              · omega
            · rw [hK2, hr2_eq]
              have htr : hexDist (ptAdd q H.center) H2.center = hexDist q c2 := by
                have := hexDist_translate q c2 H.center
                rw [hcancel H2.center] at this; exact this
              rw [htr, hexDist_symm]
              by_cases hd : hexDist c2 q ≤ 2
              · exfalso; apply hqnot; rw [List.mem_append]; right
                exact List.mem_filter.mpr ⟨(mem_hexVerts c2 2 q).mpr hd, by simp [hq3]⟩
              · omega
        · -- Case r ≥ 5: apply sum_hexSize_succ_lt!
          have hr5 : 5 ≤ r := by omega
          let blocked := M.flatMap (fun K => hexVerts K.center (K.radius + 1))
          have hbl_lt : blocked.length < (hexVerts H.center (r - 1)).length := by
            rw [hexVerts_length]
            unfold blocked; rw [List.length_flatMap]
            have hmap_eq : (M.map (fun K => (hexVerts K.center (K.radius + 1)).length)) =
                ((M.map Hex.radius).map (fun k => hexSize (k + 1))) := by
              rw [List.map_map]
              apply List.map_congr_left
              intro K _; exact hexVerts_length K.center (K.radius + 1)
            rw [hmap_eq]
            apply sum_hexSize_succ_lt r hr5 (M.map Hex.radius)
            · simp only [List.length_map, hM, List.length_cons]; omega
            · intro k hk; rw [List.mem_map] at hk; obtain ⟨K, _, rfl⟩ := hk; exact K.radius_pos
            · exact hsum_le
          have hex_c : ∃ c ∈ hexVerts H.center (r - 1), c ∉ blocked :=
            Classical.byContradiction fun hall => by
              have hsub : ∀ c ∈ hexVerts H.center (r - 1), c ∈ blocked := fun c hc =>
                Classical.byContradiction fun hc' => hall ⟨c, hc, hc'⟩
              have hle := nodup_length_le_of_subset (hexVerts H.center (r - 1)) blocked (hexVerts_nodup H.center (r - 1)) hsub
              omega
          obtain ⟨c, hc_in, hc_not⟩ := hex_c
          rw [mem_hexVerts] at hc_in
          apply add_unit_contradiction c hc_in
          intro K hKM
          by_cases hd : hexDist K.center c ≤ K.radius + 1
          · exfalso; apply hc_not; unfold blocked; rw [List.mem_flatMap]
            exact ⟨K, hKM, (mem_hexVerts K.center (K.radius + 1) c).mpr hd⟩
          · rw [hexDist_symm]; omega

/-- Theorem D2 (Lower Bound g_hex(n) ≥ n): Every maximal hexagonal island system on H(n)
    has cardinality at least n. -/
theorem g_hex_lower_bound (n : Nat) (hn : 1 ≤ n) (L : List Hex)
    (hmax : isMaximalHexSystem n hn L) :
    n ≤ L.length :=
  g_hex_lower_bound_aux n (boardHex n hn) rfl L hmax.1.1 hmax.1.2.1 hmax.1.2.2 hmax.2

/-- Theorem D (Exact Minimum Size of Maximal Hexagonal Island Systems):
    For every n ≥ 1, g_hex(n) = n: there exists a maximal hexagonal island system on H(n)
    of size n (realized by an explicit height function), and every maximal hexagonal island
    system on H(n) has size at least n. -/
theorem g_hex_exact (n : Nat) (hn : 1 ≤ n) :
    (∃ L : List Hex, isMaximalHexSystem n hn L ∧ L.length = n ∧
      (∀ H : Hex, isHexIsland n hn (depthHeight L) H ↔ H ∈ L)) ∧
    (∀ L : List Hex, isMaximalHexSystem n hn L → n ≤ L.length) := by
  constructor
  · obtain ⟨hmax, hlen⟩ := g_hex_upper_bound n hn
    exact ⟨chainHex n, hmax, hlen, maximal_exact_islands n hn (chainHex n) hmax⟩
  · intro L hmax
    exact g_hex_lower_bound n hn L hmax

end HexagonalIslands

/-! ## Axiom Verification -/
#print axioms HexagonalIslands.island_compat
#print axioms HexagonalIslands.laminar_realization
#print axioms HexagonalIslands.disj_proper_sum_le
#print axioms HexagonalIslands.hex_island_upper_bound
#print axioms HexagonalIslands.hex_island_sharp_one
#print axioms HexagonalIslands.hex_island_lower_bound
#print axioms HexagonalIslands.hex_island_asymptotic_density
#print axioms HexagonalIslands.g_hex_upper_bound
#print axioms HexagonalIslands.g_hex_lower_bound
#print axioms HexagonalIslands.g_hex_exact

