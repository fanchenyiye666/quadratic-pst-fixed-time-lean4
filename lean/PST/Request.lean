/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Stages

/-! A request specifies one simultaneous matrix. For rows with small
remaining stock the construction itself bounds usage. For all other
rows the bound by stock will follow separately in PST.pay. -/

namespace PST

structure Request {d i j : ℕ} {f : Layer} (s : History d i f j) (a : Batch f) : Prop where
  number : a.n = Budget.boxes (forced f (s.P j)) (9*i*3^j) s.r
  cap : ∀ x y, a.A x y ≤ 26
  col : ∀ y, ∑ x, a.A x y * f.w x = 9*i*3^j
  sameRem : ∀ x, a.use x % 3 = s.P j x % 3
  early : ∀ x, f.e x < f.K → 3^j ≤ f.w x → 1000*a.use x ≤ M d
  late : ∀ x, f.e x < f.K → f.w x < 3^j → 27*3^j ≤ beta d i*f.w x → a.use x ≤ 8
  poor : ∀ x, f.e x < f.K → f.w x < 3^j → beta d i*f.w x < 27*3^j → a.use x ≤ s.P j x
  top : ∀ x, f.e x = f.K → a.use x < 500
  eligible : ∀ x, 9*i*3^j < 9*f.w x → a.use x = 0

end PST
