/- Reading edition
Shows that meets of finite suprema of grid corners x(a) ⊓ y(b) built from antitone
families equal a single supremum over pairs of corners taken at coordinatewise maxima,
proved by induction on total cardinality.
-/

module

public import Mathlib

@[expose] public section

namespace AuxiliaryTheory.UltraproductTheory

variable {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α]
  [LinearOrder β]
  {x : α → L} {y : β → L}

def gridCorner (x : α → L) (y : β → L) (p : α × β) : L := x p.1 ⊓ y p.2

omit [OrderBot L] [IsModularLattice L] in
theorem gridCorner_antitone (hx : Antitone x) (hy : Antitone y) {p q : α × β} (h₁ : p.1 ≤ q.1)
    (h₂ : p.2 ≤ q.2) :
    gridCorner x y q ≤ gridCorner x y p :=
  inf_le_inf (hx h₁) (hy h₂)

omit [OrderBot L] [IsModularLattice L] in
theorem gridCorner_inf (hx : Antitone x) (hy : Antitone y) (p q : α × β) :
    gridCorner x y p ⊓ gridCorner x y q = x (max p.1 q.1) ⊓ y (max p.2 q.2) :=
  le_antisymm
    (le_inf (max_rec' (_ ≤ x ·) (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (max_rec' (_ ≤ y ·) (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
    (le_inf (inf_le_inf (hx (le_max_left _ _)) (hy (le_max_left _ _)))
      (inf_le_inf (hx (le_max_right _ _)) (hy (le_max_right _ _))))

open Classical in
noncomputable def truncate2 (a : α) (s : Finset (α × β)) : Finset (α × β) :=
  s.image fun p => (max p.1 a, p.2)

theorem sup_inf_le_truncate_sup (hx : Antitone x) (hy : Antitone y) (s : Finset (α × β)) (a : α) :
    s.sup (gridCorner x y) ⊓ x a ≤ (truncate2 a s).sup (gridCorner x y) := by
  have hmem (p) (hp : p ∈ s) : gridCorner x y (max p.1 a, p.2) ≤ (truncate2 a s).sup (gridCorner x y) :=
    Finset.le_sup (Finset.mem_image_of_mem _ hp)
  rcases (s.filter (·.1 < a)).eq_empty_or_nonempty with h | h
  · refine inf_le_left.trans (Finset.sup_le fun p hp => ?_)
    simpa [max_eq_left (not_lt.1 (Finset.filter_eq_empty_iff.1 h hp))] using hmem p hp
  obtain ⟨b, hb, hMin⟩ := (s.filter (·.1 < a)).exists_min_image Prod.snd h
  rw [Finset.mem_filter] at hb
  have hT : (truncate2 a s).sup (gridCorner x y) ≤ x a := Finset.sup_le fun q hq => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    exact inf_le_left.trans (hx (le_max_right _ _))
  calc s.sup (gridCorner x y) ⊓ x a ≤ ((truncate2 a s).sup (gridCorner x y) ⊔ y b.2) ⊓ x a := by
        refine inf_le_inf_right _ (Finset.sup_le fun p hp => ?_)
        rcases lt_or_ge p.1 a with hpa | hpa
        · exact le_sup_of_le_right (inf_le_right.trans (hy (hMin p (by simp [hp, hpa]))))
        · exact le_sup_of_le_left (by simpa [max_eq_left hpa] using hmem p hp)
    _ = (truncate2 a s).sup (gridCorner x y) ⊔ y b.2 ⊓ x a := sup_inf_assoc_of_le _ hT
    _ ≤ _ := sup_le le_rfl (by simpa [gridCorner, inf_comm, max_eq_right hb.2.le] using hmem b hb.1)

def cornerDistribUpTo (x : α → L) (y : β → L) (z : L) (n : ℕ) : Prop :=
  ∀ s t : Finset (α × β), s.card + t.card ≤ n →
    (∀ p ∈ s, ∀ q ∈ t, gridCorner x y p ⊓ gridCorner x y q ≤ z) →
    s.sup (gridCorner x y) ⊓ t.sup (gridCorner x y) ≤ z

variable {z : L} {n : ℕ}

omit [LinearOrder α] [LinearOrder β] in
theorem cornerDistrib_step_of_le (ih : cornerDistribUpTo x y z n) {s t : Finset (α × β)}
    (hn : s.card + t.card ≤ n + 1)
    (H : ∀ p ∈ s, ∀ q ∈ t, gridCorner x y p ⊓ gridCorner x y q ≤ z) {u v : α × β} (hu : u ∈ s) (hWitness : v ∈ t)
    (huv : gridCorner x y v ≤ gridCorner x y u) : s.sup (gridCorner x y) ⊓ t.sup (gridCorner x y) ≤ z := by
  classical
  rw [← Finset.insert_erase hWitness, Finset.sup_insert, inf_comm,
    sup_inf_assoc_of_le _ (huv.trans (Finset.le_sup hu)), inf_comm]
  have := Finset.card_erase_lt_of_mem hWitness
  exact sup_le ((le_inf huv le_rfl).trans (H u hu v hWitness))
    (ih s _ (by omega) fun p hp q hq => H p hp q (Finset.mem_of_mem_erase hq))

theorem cornerDistrib_step_of_fst_le (hx : Antitone x) (hy : Antitone y) (ih : cornerDistribUpTo x y z n)
    {s t : Finset (α × β)} (hn : s.card + t.card ≤ n + 1)
    (H : ∀ p ∈ s, ∀ q ∈ t, gridCorner x y p ⊓ gridCorner x y q ≤ z) {u v : α × β}
    (hu : u ∈ s) (hWitness : v ∈ t) (huv : u.1 ≤ v.1) (hBelowFind : ∀ q ∈ t, v.1 ≤ q.1) :
    s.sup (gridCorner x y) ⊓ t.sup (gridCorner x y) ≤ z := by
  refine le_trans (le_inf ((le_inf inf_le_left (inf_le_right.trans (Finset.sup_le fun q hq =>
    inf_le_left.trans (hx (hBelowFind q hq))))).trans (sup_inf_le_truncate_sup hx hy s v.1)) inf_le_right) ?_
  have hu' : (v.1, u.2) ∈ truncate2 v.1 s := Finset.mem_image.2 ⟨u, hu, by simp [huv]⟩
  have hn' : (truncate2 v.1 s).card + t.card ≤ n + 1 :=
    (Nat.add_le_add_right Finset.card_image_le _).trans hn
  have H' : ∀ p ∈ truncate2 v.1 s, ∀ q ∈ t, gridCorner x y p ⊓ gridCorner x y q ≤ z := by
    intro p' hp' q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    simpa [gridCorner_inf hx hy, max_assoc, max_eq_right (hBelowFind q hq)] using H p hp q hq
  rcases le_total u.2 v.2 with h | h
  · exact cornerDistrib_step_of_le ih hn' H' hu' hWitness (gridCorner_antitone hx hy le_rfl h)
  · rw [inf_comm]
    exact cornerDistrib_step_of_le ih (by omega) (fun q hq p hp => by rw [inf_comm]; exact H' p hp q hq)
      hWitness hu' (gridCorner_antitone hx hy le_rfl h)

theorem cornerDistrib_all (hx : Antitone x) (hy : Antitone y) (z : L) (n : ℕ) : cornerDistribUpTo x y z n := by
  induction n with
  | zero =>
    intro s t hn _
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 (by omega)
    simp
  | succ n ih =>
    intro s t hn H
    obtain rfl | hs := s.eq_empty_or_nonempty
    · simp
    obtain rfl | ht := t.eq_empty_or_nonempty
    · simp
    obtain ⟨u, hu, hu'⟩ := s.exists_min_image Prod.fst hs
    obtain ⟨v, hWitness, hv'⟩ := t.exists_min_image Prod.fst ht
    rcases le_total u.1 v.1 with h | h
    · exact cornerDistrib_step_of_fst_le hx hy ih hn H hu hWitness h hv'
    · rw [inf_comm]
      exact cornerDistrib_step_of_fst_le hx hy ih (by omega) (fun q hq p hp => by rw [inf_comm]; exact H p hp q hq)
        hWitness hu h hu'

theorem sup_inf_sup_eq_prod_sup (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := by
  refine le_antisymm (cornerDistrib_all hx hy _ _ s t le_rfl fun p hp q hq =>
    Finset.le_sup_of_le (Finset.mk_mem_product hp hq) (gridCorner_inf hx hy p q).le)
    (Finset.sup_le fun q hq => (gridCorner_inf hx hy q.1 q.2).ge.trans ?_)
  exact inf_le_inf (Finset.le_sup (Finset.mem_product.1 hq).1)
    (Finset.le_sup (f := gridCorner x y) (Finset.mem_product.1 hq).2)

end AuxiliaryTheory.UltraproductTheory
