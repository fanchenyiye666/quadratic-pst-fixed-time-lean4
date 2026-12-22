/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Slice

/-! First rescale each layer to obtain common link coefficients. Reflect
the rescaled layers about the central rank, which is used once. -/

namespace PST

def leaves (d : ℕ) : Layer := ⟨M d, fun _ => 0, 0⟩

theorem leaves_good {d : ℕ} (hd : 2 ≤ d) : Good d 1 (leaves d) := by
  constructor
  · simp [Layer.w, leaves, Q, M]
  · simp [leaves]
  · intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [Layer.count, leaves, this, M]
    omega
  · intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [Layer.count, leaves, this]
    omega
  · simp [Layer.count, leaves]

def scaled (m i : ℕ) (f : Layer) : Slice :=
  ⟨f.n, fun x => 59049^(m+1-i) * f.w x, fun x => by unfold Layer.w; positivity⟩

theorem link_star (m : ℕ) : Link (2*m) 1 (pole m) (scaled m 1 (leaves (2*m))) := by
  refine ⟨fun _ _ => 1, by simp, by simp, ?_, ?_⟩
  · intro y
    simp [pole, scaled, leaves, Layer.w]
  · intro x
    simp [pole, scaled, leaves, Layer.w, M]
    ring

theorem link_block {m i : ℕ} {f g : Layer} (hi : 2 ≤ i) (him : i ≤ m)
    (h : Block (2*m) i f g) :
    Link (2*m) i (scaled m (i-1) f) (scaled m i g) := by
  obtain ⟨B, hb, h1, h2⟩ := h
  refine ⟨B, fun x y => (hb x y).trans (by decide), by omega, ?_, ?_⟩
  · intro y
    change ∑ x, B x y * (59049 ^ (m+1-(i-1)) * f.w x) = 531441 * i * (59049^(m+1-i) * g.w y)
    simp_rw [mul_left_comm (B _ y), ← Finset.mul_sum, h1,
      show m+1-(i-1) = m+1-i+1 by omega, pow_succ]
    ring
  · intro x
    change ∑ y, B x y * (59049^(m+1-i) * g.w y) = 531441 * (2*m+1-i) * (59049^(m+1-(i-1)) * f.w x)
    simp_rw [mul_left_comm (B x _), ← Finset.mul_sum, h2, beta,
      show m+1-(i-1) = m+1-i+1 by omega, pow_succ]
    ring

theorem Link.reflect {d i : ℕ} {s t : Slice} (hi : 1 ≤ i) (hid : i ≤ d)
    (h : Link d i s t) : Link d (d+1-i) t s := by
  obtain ⟨B, hb, hs, h1, h2⟩ := h
  refine ⟨fun x y => B y x, fun x y => hb y x,
    fun he x y => hs (by omega) y x, h2, ?_⟩
  rw [show d + 1 - (d + 1 - i) = i by omega]
  exact h1

def mirror (m : ℕ) (a : ℕ → Slice) (i : ℕ) := a (min i (2*m-i))

theorem mirror_links {m : ℕ} {a : ℕ → Slice}
    (h : ∀ i, 1 ≤ i → i ≤ m → Link (2*m) i (a (i-1)) (a i)) :
    ∀ i, 1 ≤ i → i ≤ 2*m → Link (2*m) i (mirror m a (i-1)) (mirror m a i) := by
  intro i hi him
  unfold mirror
  by_cases hle : i ≤ m
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    exact h i hi hle
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    have hh := Link.reflect (d := 2*m) (i := 2*m+1-i) (by omega) (by omega)
      (h (2*m+1-i) (by omega) (by omega))
    rw [show 2*m+1-(2*m+1-i) = i by omega, show 2*m+1-i-1 = 2*m-i by omega] at hh
    rw [show 2*m-(i-1) = 2*m+1-i by omega]
    exact hh

end PST
