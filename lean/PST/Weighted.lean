/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Basic

/-! Intermediate symmetric integer edge multiplicities. Only the final
simple graph is used in the adjacency matrix exponential. -/

namespace PST

universe a

structure WeightedCertificate {V : Type a} [Fintype V] (M : V → V → ℕ)
    (u v : V) (d t : ℕ) where
  rank : V → ℕ
  w : V → ℕ
  tpos : 0 < t
  pos : ∀ x, 0 < w x
  bound : ∀ x, rank x ≤ d
  left : ∀ x, rank x = 0 ↔ x = u
  right : ∀ x, rank x = d ↔ x = v
  ends : w u = w v
  step : ∀ x y, 0 < M x y → rank y + 1 = rank x ∨ rank x + 1 = rank y
  lower : ∀ x, (∑ y, M x y * (if rank y + 1 = rank x then w y else 0)) = t * rank x * w x
  upper : ∀ x, (∑ y, M x y * (if rank x + 1 = rank y then w y else 0)) = t * (d - rank x) * w x
  symm : ∀ x y, M x y = M y x
  small : ∀ x y, M x y ≤ 27
  stars : ∀ x y, x = u ∨ x = v → M x y ≤ 1
  dist : 2 ≤ d

end PST
