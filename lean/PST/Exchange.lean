/- Adapted from quadraticPST (Apache-2.0), commit 8f0e64b.
   Modified for the ternary fixed-time construction. See NOTICE.md. -/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

/-! Equal-weight bundles retain all colour counts. For a merge either
the total multiplicity of each colour is already at most 26 or the
conflict graph permits a partition into independent groups. First
merge by threes and finally by h. The case K = 0 skips the triples. -/

namespace PST
open Finset

variable {α : Type*} [Fintype α] {n r Δ : ℕ}

theorem group_card (f : α ≃ Fin n × Fin r) (i : Fin n) :
    (univ.filter fun a => (f a).1 = i).card = r := by
  calc
    _ = (({i} : Finset (Fin n)) ×ˢ (univ : Finset (Fin r))).card := by
      apply Finset.card_equiv f
      intro a
      simp only [mem_filter, mem_product, mem_univ, mem_singleton, true_and, and_true]
    _ = r := by simp

private theorem swap_partner (C : α → α → Prop) [DecidableRel C]
    (degree : ∀ x, (univ.filter (C x)).card ≤ Δ)
    (large : 2 * r * Δ < Fintype.card α)
    (f : α ≃ Fin n × Fin r) (x : α) :
    ∃ z, (∀ b, C x b → (f z).1 ≠ (f b).1) ∧
         (∀ b, (f b).1 = (f x).1 → ¬ C b z) := by
  classical
  let nbr (a : α) := univ.filter (C a)
  let grp (a : α) := univ.filter fun b => (f b).1 = (f a).1
  have gc : ∀ a, (grp a).card = r := fun a => group_card f (f a).1
  let A := (nbr x).biUnion grp
  let B := (grp x).biUnion nbr
  have ca : A.card ≤ Δ * r :=
    (card_biUnion_le_card_mul _ grp r (fun b _ => (gc b).le)).trans
      (Nat.mul_le_mul_right r (degree x))
  have cb : B.card ≤ r * Δ :=
    (card_biUnion_le_card_mul _ nbr Δ (fun b _ => degree b)).trans
      (Nat.mul_le_mul_right Δ (gc x).le)
  have small : (A ∪ B).card < (univ : Finset α).card := by
    refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add ca cb)) ?_
    rw [card_univ, Nat.mul_comm Δ r, ← Nat.two_mul, ← Nat.mul_assoc]
    exact large
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨z, ?_, ?_⟩
  · intro b hxb he
    exact hz (mem_union_left _ (mem_biUnion.mpr
      ⟨b, mem_filter.mpr ⟨mem_univ _, hxb⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩))
  · intro b he hbz
    exact hz (mem_union_right _ (mem_biUnion.mpr
      ⟨b, mem_filter.mpr ⟨mem_univ _, he⟩, mem_filter.mpr ⟨mem_univ _, hbz⟩⟩))

theorem conflict_free_grid (C : α → α → Prop) [DecidableRel C]
    (symm : ∀ a b, C a b → C b a) (irr : ∀ a, ¬ C a a)
    (degree : ∀ a, (univ.filter (C a)).card ≤ Δ)
    (size : Fintype.card α = n * r)
    (large : 2 * r * Δ < Fintype.card α) :
    ∃ f : α ≃ Fin n × Fin r, ∀ a b, C a b → (f a).1 ≠ (f b).1 := by
  classical
  let bad (f : α ≃ Fin n × Fin r) :=
    (univ : Finset (α × α)).filter fun p => C p.1 p.2 ∧ (f p.1).1 = (f p.2).1
  let f₀ : α ≃ Fin n × Fin r := Fintype.equivOfCardEq (by simpa using size)
  have ex : ∃ k : ℕ, ∃ f, (bad f).card = k := ⟨_, f₀, rfl⟩
  obtain ⟨f, hf⟩ := Nat.find_spec ex
  refine ⟨f, ?_⟩
  intro x y hxy he
  obtain ⟨z, avoid, safe⟩ := swap_partner C degree large f x
  have hzx : (f z).1 ≠ (f x).1 := fun h => avoid y hxy (h.trans he)
  let g := (Equiv.swap x z).trans f
  have gx : (g x).1 = (f z).1 := by simp [g]
  have gz : (g z).1 = (f x).1 := by simp [g]
  have fixed : ∀ a, a ≠ x → a ≠ z → g a = f a := by
    intro a hx hz
    simp [g, Equiv.swap_apply_of_ne_of_ne hx hz]
  -- Neither swapped object can belong to a new internal conflict.
  have unchanged : ∀ a b, C a b → (g a).1 = (g b).1 → a ≠ x ∧ a ≠ z := by
    intro a b hab eq
    constructor
    · intro ha
      subst a
      by_cases hx : b = x
      · subst b
        exact irr x hab
      by_cases hz : b = z
      · rw [hz, gx, gz] at eq
        exact hzx eq
      rw [gx, fixed b hx hz] at eq
      exact avoid b hab eq
    · intro ha
      subst a
      by_cases hx : b = x
      · rw [hx, gz, gx] at eq
        exact hzx eq.symm
      by_cases hz : b = z
      · subst b
        exact irr z hab
      rw [gz, fixed b hx hz] at eq
      exact safe b eq.symm (symm _ _ hab)
  have sub : bad g ⊆ bad f := by
    rintro ⟨a,b⟩ hp
    change (a,b) ∈ bad g at hp
    have h : C a b ∧ (g a).1 = (g b).1 := (mem_filter.mp hp).2
    obtain ⟨ha,ha'⟩ := unchanged a b h.1 h.2
    obtain ⟨hb,hb'⟩ := unchanged b a (symm _ _ h.1) h.2.symm
    refine mem_filter.mpr ⟨mem_univ _, h.1, ?_⟩
    change (f a).1 = (f b).1
    rw [← fixed a ha ha', ← fixed b hb hb']
    exact h.2
  have smaller : (bad g).card < (bad f).card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset sub).mpr ⟨(x,y), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, hxy, he⟩
    · intro hp
      exact (unchanged x y hxy (mem_filter.mp hp).2.2).1 rfl
  exact Nat.find_min ex (smaller.trans_eq hf) ⟨g, rfl⟩

theorem exchange (C : α → α → Prop) [DecidableRel C]
    (symm : ∀ a b, C a b → C b a) (irr : ∀ a, ¬ C a a)
    (degree : ∀ a, (univ.filter (C a)).card ≤ Δ)
    (divides : r ∣ Fintype.card α) (large : 2 * r * Δ < Fintype.card α) :
    ∃ f : α → Fin (Fintype.card α / r),
      (∀ i, (univ.filter fun a => f a = i).card = r) ∧
      (∀ a b, C a b → f a ≠ f b) := by
  obtain ⟨f, hf⟩ := conflict_free_grid C symm irr degree
    (Nat.div_mul_cancel divides).symm large
  exact ⟨fun a => (f a).1, group_card f, hf⟩

namespace Packing

variable {γ : Type*} [Fintype γ] {w b β : ℕ}

def Clash (X : α → γ → ℕ) (a z : α) : Prop :=
  a ≠ z ∧ ∃ c, 0 < X a c ∧ 0 < X z c

theorem clash_degree (X : α → γ → ℕ) [DecidableRel (Clash X)] (wt : γ → ℕ)
    (hb : 0 < b) (mass : ∀ a, (∑ c, X a c * wt c) = w)
    (budget : ∀ c, b * (∑ a, X a c) ≤ β * wt c) (a : α) :
    (univ.filter (Clash X a)).card ≤ β * w / b := by
  classical
  have count : (univ.filter (Clash X a)).card ≤ ∑ z, ∑ c, X a c * X z c := by
    rw [Finset.card_eq_sum_ones]
    refine le_trans (b := ∑ z ∈ univ.filter (Clash X a), ∑ c, X a c * X z c)
      (sum_le_sum ?_) (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
    intro z hz
    obtain ⟨c, ha, hz'⟩ := (mem_filter.mp hz).2.2
    exact (Nat.mul_pos ha hz').trans_le
      (single_le_sum (f := fun c => X a c * X z c) (fun _ _ => Nat.zero_le _) (mem_univ c))
  refine (Nat.le_div_iff_mul_le hb).mpr ((Nat.mul_le_mul_right b count).trans ?_)
  rw [sum_comm, sum_mul, ← mass a, mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [← mul_sum, Nat.mul_assoc, Nat.mul_comm _ b, Nat.mul_left_comm β]
  exact Nat.mul_le_mul_left _ (budget c)

theorem merge_equal (X : α → γ → ℕ) (wt : γ → ℕ)
    (hb : 0 < b) (mass : ∀ a, (∑ c, X a c * wt c) = w)
    (cap : ∀ a c, X a c ≤ 26) (budget : ∀ c, b * (∑ a, X a c) ≤ β * wt c)
    (size : Fintype.card α = n * r)
    (ok : β * w / b < 27 ∨ 2 * r * (β * w / b) < Fintype.card α) :
    ∃ Y : Fin n → γ → ℕ, (∀ i, (∑ c, Y i c * wt c) = r * w) ∧
      (∀ i c, Y i c ≤ 26) ∧ (∀ c, ∑ i, Y i c = ∑ a, X a c) := by
  classical
  have ef : ∃ f : α ≃ Fin n × Fin r,
      ∀ i c, (∑ a ∈ univ.filter (fun a => (f a).1 = i), X a c) ≤ 26 := by
    rcases ok with small | large
    · let f : α ≃ Fin n × Fin r := Fintype.equivOfCardEq (by simpa using size)
      refine ⟨f, fun i c => ?_⟩
      refine le_trans (b := ∑ a, X a c) (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) ?_
      by_cases hc : ∃ a, 0 < X a c
      · obtain ⟨a, ha⟩ := hc
        have hwt : wt c ≤ w := by
          rw [← mass a]
          exact (Nat.le_mul_of_pos_left _ ha).trans (single_le_sum
            (f := fun i => X a i * wt i) (fun _ _ => Nat.zero_le _) (mem_univ c))
        have H : (∑ a, X a c) ≤ β * w / b := by
          rw [Nat.le_div_iff_mul_le hb, Nat.mul_comm]
          exact (budget c).trans (Nat.mul_le_mul_left _ hwt)
        exact H.trans (Nat.le_of_lt_succ small)
      · have h0 : ∀ a, X a c = 0 := fun a =>
          Nat.eq_zero_of_not_pos (fun h => hc ⟨a, h⟩)
        simp [h0]
    · have hs : ∀ a z, Clash X a z → Clash X z a := by
        rintro a z ⟨hne, c, ha, hz⟩
        exact ⟨hne.symm, c, hz, ha⟩
      obtain ⟨f, hf⟩ := conflict_free_grid (Clash X) hs (fun _ h => h.1 rfl)
        (clash_degree X wt hb mass budget) size large
      refine ⟨f, fun i c => ?_⟩
      let S := univ.filter (fun a => (f a).1 = i)
      by_cases hc : ∃ a ∈ S, 0 < X a c
      · obtain ⟨a, ha, hpos⟩ := hc
        rw [sum_eq_single_of_mem a ha]
        · exact cap a c
        · intro z hz hne
          apply Nat.eq_zero_of_not_pos
          intro hz'
          exact hf z a ⟨hne, c, hz', hpos⟩
            ((mem_filter.mp hz).2.trans (mem_filter.mp ha).2.symm)
      · have h0 : (∑ a ∈ S, X a c) = 0 := sum_eq_zero fun a ha =>
          Nat.eq_zero_of_not_pos (fun h => hc ⟨a, ha, h⟩)
        exact h0.le.trans (Nat.zero_le _)
  obtain ⟨f, hf⟩ := ef
  refine ⟨fun i c => ∑ a ∈ univ.filter (fun a => (f a).1 = i), X a c,
    ?_, hf, fun c => sum_fiberwise univ (fun a => (f a).1) (fun a => X a c)⟩
  intro i
  simp only [sum_mul]
  rw [sum_comm]
  simp [mass, group_card f]

private structure Batch (e P : γ → ℕ) (k : ℕ) where
  m : ℕ
  X : Fin m → γ → ℕ
  mass : ∀ a, (∑ c, X a c * 3 ^ e c) = 3 ^ k
  cap : ∀ a c, X a c ≤ 26
  total : ∀ c, (∑ a, X a c) = if e c ≤ k then P c else 0
  fresh : (∑ c, if e c = k then P c else 0) ≤ m

variable {e P : γ → ℕ} {k K h : ℕ}

private theorem add_level (k : ℕ) (Y : Fin n → γ → ℕ)
    (mass : ∀ a, (∑ c, Y a c * 3 ^ e c) = 3 ^ k)
    (cap : ∀ a c, Y a c ≤ 26)
    (total : ∀ c, (∑ a, Y a c) = if e c < k then P c else 0) :
    Nonempty (Batch e P k) := by
  classical
  let D (c : γ) := if e c = k then P c else 0
  let A := Fin n ⊕ (Σ c, Fin (D c))
  let X : A → γ → ℕ := Sum.elim Y (fun a c => if a.1 = c then 1 else 0)
  let f : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  refine ⟨⟨Fintype.card A, fun a => X (f a), ?_, ?_, ?_, ?_⟩⟩
  · intro a
    change (∑ c, X (f a) c * 3 ^ e c) = 3 ^ k
    rcases (f a) with i | ⟨c, j⟩
    · exact mass i
    · have hk : e c = k := by
        by_contra hne
        have := j.isLt
        simp [D, hne] at this
      simp [X, hk]
  · intro a c
    change X (f a) c ≤ 26
    rcases (f a) with i | ⟨c', j⟩
    · exact cap i c
    · simp only [X, Sum.elim_inr]
      split <;> decide
  · intro c
    rw [Equiv.sum_comp f (fun a => X a c), Fintype.sum_sum_type, Fintype.sum_sigma]
    have hD : (∑ i, ∑ _ : Fin (D i), if i = c then 1 else 0 : ℕ) = D c := by
      rw [sum_eq_single_of_mem c (mem_univ _)]
      · simp
      · intro i _ hi
        simp [hi]
    simp only [X, Sum.elim_inl, Sum.elim_inr, total, hD]
    unfold D
    split_ifs <;> omega
  · simp [A, D]

private theorem batch_mass (B : Batch e P k) :
    B.m * 3 ^ k = ∑ c, (if e c ≤ k then P c else 0) * 3 ^ e c := by
  calc
    _ = ∑ a : Fin B.m, ∑ c, B.X a c * 3 ^ e c := by simp [B.mass]
    _ = _ := by rw [sum_comm]; simp only [← sum_mul, B.total]

private theorem triple_batch (B : Batch e P k) (hk : k < K)
    (total : (∑ c, P c * 3 ^ e c) = n * h * 3 ^ K) : 3 ∣ B.m := by
  have rest : 3 ^ (k+1) ∣ ∑ c, (if e c ≤ k then 0 else P c) * 3 ^ e c := by
    apply dvd_sum
    intro c _
    split
    · simp
    · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega)) _
  have all : 3 ^ (k+1) ∣ ∑ c, P c * 3 ^ e c := by
    rw [total]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 hk) _
  rw [← Nat.mul_dvd_mul_iff_right (show 0 < (3:ℕ)^k from Nat.pow_pos (by decide)),
    Nat.mul_comm 3, ← Nat.pow_succ, batch_mass B, Nat.dvd_add_iff_left rest,
    ← sum_add_distrib]
  convert all using 2
  split <;> simp

private theorem rich_batch (B : Batch e P k) (hb : 0 < b)
    (many : 81 ≤ (univ.filter (fun c => e c = k)).card)
    (rich : ∀ c, e c = k → 27 * b ≤ β * 3 ^ k → β * 3 ^ k ≤ 2 * P c * b)
    (big : 27 ≤ β * 3 ^ k / b) : 2 * 3 * (β * 3 ^ k / b) < B.m := by
  let S := univ.filter fun c => e c = k
  let q := β * 3 ^ k / b
  have hpair : ∀ c ∈ S, q ≤ 2 * P c := by
    intro c hc
    apply Nat.le_of_mul_le_mul_right _ hb
    exact (Nat.div_mul_le_self _ _).trans
      (rich c (mem_filter.mp hc).2 ((Nat.le_div_iff_mul_le hb).mp big))
  have hsum : 81 * q ≤ 2 * B.m := by
    apply le_trans (Nat.mul_le_mul_right q many)
    change S.card * q ≤ 2 * B.m
    calc
      _ = ∑ _ ∈ S, q := by simp
      _ ≤ ∑ c ∈ S, 2 * P c := sum_le_sum hpair
      _ = 2 * (∑ c, if e c = k then P c else 0) := by
        rw [← mul_sum, ← sum_filter]
      _ ≤ _ := Nat.mul_le_mul_left _ B.fresh
  change 2 * 3 * q < B.m
  change 27 ≤ q at big
  omega

private theorem all_levels (hb : 0 < b)
    (budget : ∀ c, b * P c ≤ β * 3 ^ e c)
    (many : ∀ j < K, 81 ≤ (univ.filter (fun c => e c = j)).card)
    (rich : ∀ c, e c < K → 27 * b ≤ β * 3 ^ e c → β * 3 ^ e c ≤ 2 * P c * b)
    (total : (∑ c, P c * 3 ^ e c) = n * h * 3 ^ K)
    (hk : k ≤ K) : Nonempty (Batch e P k) := by
  induction k with
  | zero =>
    exact add_level 0 (fun (_ : Fin 0) (_ : γ) => 0)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by simp)
  | succ k ih =>
    obtain ⟨B⟩ := ih (Nat.le_of_succ_le hk)
    have triple := triple_batch B hk total
    have bound : ∀ c, b * (∑ a, B.X a c) ≤ β * 3 ^ e c := by
      intro c
      rw [B.total]
      split
      · exact budget c
      · simp
    have ok : β * 3 ^ k / b < 27 ∨ 2 * 3 * (β * 3 ^ k / b) < Fintype.card (Fin B.m) := by
      apply or_iff_not_imp_left.mpr
      intro hq
      rw [Fintype.card_fin]
      refine rich_batch B hb (many _ hk) ?_ (Nat.le_of_not_lt hq)
      intro c he
      have hc := rich c (he.trans_lt hk)
      rw [he] at hc
      exact hc
    have size : Fintype.card (Fin B.m) = (B.m / 3) * 3 := by
      rw [Fintype.card_fin, Nat.div_mul_cancel triple]
    obtain ⟨Y, hm, hcap, ht⟩ := merge_equal B.X (fun c => 3 ^ e c)
      hb B.mass B.cap bound size ok
    apply add_level (k+1) Y _ hcap
    · intro c
      simp only [ht, B.total, Nat.lt_succ_iff]
    · intro a
      rw [hm, Nat.pow_succ, Nat.mul_comm]

theorem top_boxes (e P : γ → ℕ) (hb : 0 < b) (hh : 0 < h)
    (maxexp : ∀ c, e c ≤ K)
    (budget : ∀ c, b * P c ≤ β * 3 ^ e c)
    (many : ∀ j < K, 81 ≤ (univ.filter (fun c => e c = j)).card)
    (rich : ∀ c, e c < K → 27 * b ≤ β * 3 ^ e c → β * 3 ^ e c ≤ 2 * P c * b)
    (total : (∑ c, P c * 3 ^ e c) = n * h * 3 ^ K)
    (large : 2 * (β * 3 ^ K / b) < n) :
    ∃ Y : Fin n → γ → ℕ, (∀ i, (∑ c, Y i c * 3 ^ e c) = h * 3 ^ K) ∧
      (∀ i c, Y i c ≤ 26) ∧ (∀ c, ∑ i, Y i c = P c) := by
  obtain ⟨B⟩ := all_levels hb budget many rich total (le_refl K)
  have used : ∀ c, ∑ a, B.X a c = P c := by
    intro c
    rw [B.total, if_pos (maxexp c)]
  have m : B.m = n * h := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (3:ℕ)^K from Nat.pow_pos (by decide))
    rw [batch_mass B, ← total]
    simp [maxexp]
  have bound : ∀ c, b * (∑ a, B.X a c) ≤ β * 3 ^ e c := by
    simpa only [used] using budget
  have size : Fintype.card (Fin B.m) = n * h := by rw [Fintype.card_fin, m]
  have big : 2 * h * (β * 3 ^ K / b) < Fintype.card (Fin B.m) := by
    rw [size, Nat.mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right large hh
  obtain ⟨Y, hm, hcap, ht⟩ := merge_equal B.X (fun c => 3 ^ e c) hb B.mass B.cap
    bound size (Or.inr big)
  exact ⟨Y, hm, hcap, fun c => (ht c).trans (used c)⟩

end Packing
end PST
