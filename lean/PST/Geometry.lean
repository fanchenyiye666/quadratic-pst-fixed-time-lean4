import PST.Basic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Geometry forced by a certificate

The two weighted neighbour identities are positive in every nonterminal
direction. They supply walks to both ends. Since an edge changes rank by
exactly one, these walks are shortest and their lengths sum to d.
-/

namespace PST.Certificate

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A rank which decreases at some neighbour of each non-root vertex yields
walks to its unique root. This is used in both directions. -/
private theorem descend (r : V → ℕ) {a : V} (unique : ∀ x, r x = 0 ↔ x = a)
    (down : ∀ x, 0 < r x → ∃ y, G.Adj x y ∧ r y + 1 = r x) (x : V) :
    ∃ p : G.Walk x a, p.length = r x := by
  induction h : r x generalizing x with
  | zero =>
    have := (unique x).mp h
    subst x
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy, hr⟩ := down x (by omega)
    obtain ⟨p, hp⟩ := ih y (by omega)
    exact ⟨.cons hy p, by simp [hp]⟩

variable [Fintype V] [DecidableRel G.Adj] {u v : V} {d t : ℕ} (C : Certificate G u v d t)

theorem lowerNeighbor (x : V) (h : 0 < C.rank x) :
    ∃ y, G.Adj x y ∧ C.rank y + 1 = C.rank x := by
  by_contra! no
  have hz : t * C.rank x * C.w x = 0 := by
    rw [← C.lower]
    exact Finset.sum_eq_zero fun y hy => if_neg (no y ((G.mem_neighborFinset x y).mp hy))
  exact (Nat.mul_pos (Nat.mul_pos C.tpos h) (C.pos x)).ne' hz

theorem upperNeighbor (x : V) (h : C.rank x < d) :
    ∃ y, G.Adj x y ∧ C.rank x + 1 = C.rank y := by
  by_contra! no
  have hz : t * (d - C.rank x) * C.w x = 0 := by
    rw [← C.upper]
    exact Finset.sum_eq_zero fun y hy => if_neg (no y ((G.mem_neighborFinset x y).mp hy))
  exact (Nat.mul_pos (Nat.mul_pos C.tpos (Nat.sub_pos_of_lt h)) (C.pos x)).ne' hz

theorem walkLeft (x : V) : ∃ p : G.Walk x u, p.length = C.rank x :=
  descend C.rank C.left C.lowerNeighbor x

theorem walkRight (x : V) : ∃ p : G.Walk x v, p.length = d - C.rank x := by
  apply descend (fun y => d - C.rank y)
  · intro y
    rw [← C.right y]
    have := C.bound y
    omega
  · intro y hy
    obtain ⟨z, hz, hstep⟩ := C.upperNeighbor y (by omega)
    exact ⟨z, hz, by omega⟩

theorem walkBound {x y : V} (p : G.Walk x y) : C.rank x ≤ C.rank y + p.length := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [Walk.length_cons]
    have := C.step _ _ h
    omega

include C

theorem connected : G.Connected := by
  letI : Nonempty V := ⟨u⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p, _⟩ := C.walkLeft x
  obtain ⟨q, _⟩ := C.walkLeft y
  exact ⟨p.append q.reverse⟩

/-- Layers agree with distance from the transmitting vertex. -/
theorem distLeft (x : V) : G.dist u x = C.rank x := by
  rw [dist_comm]
  obtain ⟨p, hp⟩ := C.walkLeft x
  obtain ⟨q, hq⟩ := C.connected.exists_walk_length_eq_dist x u
  refine le_antisymm ((dist_le p).trans hp.le) ?_
  simpa only [hq, (C.left u).mpr rfl, zero_add] using C.walkBound q

/-- Layers also determine distance from the receiving vertex. -/
theorem distRight (x : V) : G.dist x v = d - C.rank x := by
  obtain ⟨p, hp⟩ := C.walkRight x
  obtain ⟨q, hq⟩ := C.connected.exists_walk_length_eq_dist v x
  refine le_antisymm ((dist_le p).trans hp.le) ?_
  have h := C.walkBound q
  rw [(C.right v).mpr rfl, hq, dist_comm] at h
  omega

theorem distance : G.dist u v = d :=
  (C.distLeft v).trans ((C.right v).mpr rfl)

/-- For any two vertices, the shorter route through a common end costs at most d. -/
theorem distBound (x y : V) : G.dist x y ≤ d := by
  have hl : G.dist x y ≤ G.dist x u + G.dist u y := C.connected.dist_triangle
  have hr : G.dist x y ≤ G.dist x v + G.dist v y := C.connected.dist_triangle
  rw [dist_comm (u := x) (v := u), C.distLeft, C.distLeft] at hl
  rw [dist_comm (u := v) (v := y), C.distRight, C.distRight] at hr
  have := C.bound x
  have := C.bound y
  omega

theorem diameter : G.diam = d := by
  letI : Nonempty V := ⟨u⟩
  obtain ⟨x, y, h⟩ := exists_dist_eq_diam (G := G)
  refine le_antisymm (h ▸ C.distBound x y) ?_
  rw [← C.distance]
  exact dist_le_diam (connected_iff_ediam_ne_top.mp C.connected)

theorem bipartite : G.IsBipartite := by
  refine ⟨fun x => ⟨C.rank x % 2, by omega⟩, fun {x y} h => ?_⟩
  change (⟨C.rank x % 2, _⟩ : Fin 2) ≠ ⟨C.rank y % 2, _⟩
  intro heq
  have := C.step _ _ h
  have hv : C.rank x % 2 = C.rank y % 2 := congrArg Fin.val heq
  omega

end PST.Certificate
