/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import PST.Assembly
import PST.Assemble
import PST.Scale
import PST.Clones
import PST.Geometry
import PST.Dynamics

/-! Iterate the interface theorem, maintaining the width bound 106 M.
The simple certificate has speed 27 · 531441. Keep the width witness
so Fixed can count the two singleton ranks separately. -/

namespace PST

open SimpleGraph

theorem chain (h : Extension) {d k : ℕ} (hk : 1 ≤ k) (hkd : 2*k ≤ d) :
    ∃ f : ℕ → Layer, f 1 = leaves d ∧ Good d k (f k) ∧
      (∀ i, 1 ≤ i → i ≤ k → (f i).n ≤ 106*M d) ∧
      ∀ i, 2 ≤ i → i ≤ k → Block d i (f (i-1)) (f i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k
      refine ⟨fun _ => leaves d, rfl, leaves_good (by omega), ?_, ?_⟩
      · intro i _ _
        change M d ≤ 106*M d
        omega
      · intro i hi hi'
        omega
    obtain ⟨f, h1, hf, hsize, hprev⟩ := ih (by omega) (by omega)
    obtain ⟨g, hg, hb, hn⟩ := h d (k+1) (by omega) hkd (f k) hf
    have ng : g.n ≤ 106*M d := by
      have hw := hg.height (by omega) hkd
      have np := hsize k (by omega) le_rfl
      unfold M at *
      omega
    refine ⟨fun i => if i = k+1 then g else f i, ?_, ?_, ?_, ?_⟩
    · simpa only [if_neg (show 1 ≠ k+1 by omega)] using h1
    · simpa using hg
    · intro i hi hik
      dsimp only
      split
      · exact ng
      · exact hsize _ hi (by omega)
    · intro i hi hik
      dsimp only
      rw [if_neg (show i-1 ≠ k+1 by omega)]
      split
      · rename_i hix
        subst i
        exact hb
      · exact hprev i hi (by omega)

theorem evenWeighted (h : Extension) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (A : V → V → ℕ) (u v : V),
      (∃ C : WeightedCertificate A u v (2*m) 531441, Width C.rank (106*M (2*m))) ∧
      Fintype.card V ≤ (2*m+1)*(106*M (2*m)) := by
  obtain ⟨f, h1, _, hw, hb⟩ := chain h hm (le_refl (2*m))
  let a : ℕ → Slice := fun i => if i = 0 then pole m else scaled m i (f i)
  have links : ∀ i, 1 ≤ i → i ≤ m → Link (2*m) i (a (i-1)) (a i) := by
    intro i hi him
    unfold a
    by_cases he : i = 1
    · subst i
      simp only [Nat.sub_self, ↓reduceIte, one_ne_zero, h1]
      exact link_star m
    · rw [if_neg (show i - 1 ≠ 0 by omega), if_neg (show i ≠ 0 by omega)]
      exact link_block (by omega) him (hb i (by omega) him)
  apply assemble (m := m) (by omega) (mirror m a) _ _ (mirror_links links)
  · intro i hi
    let j := min i (2*m-i)
    change (a j).n ≤ _
    unfold a
    split
    · change 1 ≤ 106 * M (2*m)
      unfold M
      omega
    · have hj : j ≤ m := by unfold j; omega
      exact hw j (by omega) hj
  · simp [mirror, a]
  · simp [mirror, a]

def evenCost : ℕ := 729 * 2 * 106 * 282429536481

def CertifiedOrder (d n width : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (u v : V), Fintype.card V ≤ n ∧ ∃ C : Certificate G u v d 14348907, Width C.rank width

theorem evenCertificate (h : Extension) {m : ℕ} (hm : 1 ≤ m) :
    CertifiedOrder (2*m) (evenCost * (2*m)^2) (729 * (106 * M (2*m))) := by
  obtain ⟨V, _, A, u, v, ⟨C, hw⟩, hV⟩ := evenWeighted h hm
  obtain ⟨X, _, G, _, x, y, ⟨D, hwD⟩, hX⟩ := C.realize hw
  refine ⟨X, inferInstance, G, inferInstance, x, y, ?_, ⟨D, hwD⟩⟩
  calc
    _ ≤ 729 * ((2*m+1) * (106 * M (2*m))) := hX.trans (Nat.mul_le_mul_left 729 hV)
    _ ≤ 729 * ((2*(2*m)) * (106 * M (2*m))) :=
      Nat.mul_le_mul_left 729 (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by unfold evenCost M; ring

end PST
