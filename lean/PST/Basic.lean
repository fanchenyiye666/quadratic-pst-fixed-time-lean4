import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! A denominator-cleared form of equation (2.4) of the quadratic manuscript.
A single positive integer weight is attached to each vertex. Only the
weights of the two distinguished vertices have to be equal. -/

namespace PST

variable {V : Type*} [Fintype V]

/-- A locally checkable Krawtchouk certificate at scale t. -/
structure Certificate (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (d t : ℕ) where
  rank : V → ℕ
  w : V → ℕ
  tpos : 0 < t
  pos : ∀ x, 0 < w x
  bound : ∀ x, rank x ≤ d
  left : ∀ x, rank x = 0 ↔ x = u
  right : ∀ x, rank x = d ↔ x = v
  ends : w u = w v
  step : ∀ x y, G.Adj x y → rank y + 1 = rank x ∨ rank x + 1 = rank y
  lower : ∀ x, (∑ y ∈ G.neighborFinset x,
    if rank y + 1 = rank x then w y else 0) = t * rank x * w x
  upper : ∀ x, (∑ y ∈ G.neighborFinset x,
    if rank x + 1 = rank y then w y else 0) = t * (d - rank x) * w x

end PST
