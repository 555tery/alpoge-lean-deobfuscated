/- Reading edition
Shows Teichmüller multiplication scales the j-th Witt coefficient by x^(p^j), builds
filtered Laurent subrings, and proves the filtered Witt predicate is closed under sums,
negation, products, powers and matrix actions.
-/

module
public import Q.AdditionalResults.W.WeightedDegreeAndOrderCalculus

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace EquivariantBasisChanges
variable {p : ℕ} [Fact p.Prime]

def teichScale {S : Type*} [CommRing S] (x : S) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => x ^ p ^ j * a.coeff j

theorem map_teichScale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (a : WittVector p R) : WittVector.map f (teichScale x a) = teichScale (f x) (WittVector.map f a) := by
  ext j; simp [teichScale, WittVector.map_coeff]

theorem teichmuller_mul_eq_teichScale_rat {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = teichScale x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  ext1 n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, teichScale, WittVector.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : (x ^ p ^ i) ^ p ^ (n - i) = x ^ p ^ n := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi']
  rw [mul_pow, e]; ring

theorem teichmuller_mul_eq_teichScale_int {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = teichScale x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, map_teichScale, teichmuller_mul_eq_teichScale_rat]

theorem teichmuller_mul_eq_teichScale {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = teichScale x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hx : f (X none) = x := by simp [f]
  have ha : WittVector.map f (WittVector.mk p fun i => (X (some i) : MvPolynomial (Option ℕ) ℤ)) = a := by
    ext i; simp [f, WittVector.map_coeff]
  have := congrArg (WittVector.map f)
    (teichmuller_mul_eq_teichScale_int (p := p) (X none : MvPolynomial (Option ℕ) ℤ) (WittVector.mk p fun i => X (some i)))
  rwa [map_mul, WittVector.map_teichmuller, map_teichScale, hx, ha] at this

end EquivariantBasisChanges

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Filtration2 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem teichmuller_mul_coeff2 (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [EquivariantBasisChanges.teichmuller_mul_eq_teichScale]; simp [EquivariantBasisChanges.teichScale]

namespace EquivariantBasisChanges
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

def filteredLaurent (Φ : Filtration2 S) : Subring (LaurentPolynomial S) where
  carrier := {f | ∀ x, f.coeff x ∈ Φ.F x}
  mul_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun h _ => ?_
    have := Φ.mul (hf h) (hg (-h + x))
    rwa [add_neg_cancel_left] at this
  one_mem' x := by
    have e : (1 : LaurentPolynomial S) = AddMonoidAlgebra.single 0 1 := rfl
    rw [e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact Φ.one
    · exact zero_mem _
  add_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf x) (hg x)
  zero_mem' x := by simp
  neg_mem' {f} hf x := by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hf x)

theorem single_mem_filteredLaurent_iff {Φ : Filtration2 S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ filteredLaurent Φ ↔ s ∈ Φ.F x := by
  constructor
  · intro h; have := h x
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  · intro h y
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · subst e; exact h
    · exact zero_mem _

def wittSubring (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem mem_wittSubring_iff {A : Subring S} {w : WittVector p S} : w ∈ wittSubring A ↔ ∀ j, w.coeff j ∈ A := by
  constructor
  · rintro ⟨v, rfl⟩ j; rw [WittVector.map_coeff]; exact (v.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, ?_⟩
    ext j; simp [WittVector.map_coeff]

def slotDegree (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem slotDegree_mem_iff {Φ : Filtration2 S} {γ : ℤ} {c : WittVector p S} :
    slotDegree γ c ∈ wittSubring (filteredLaurent Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [mem_wittSubring_iff]
  refine forall_congr' fun j => ?_
  rw [slotDegree, teichmuller_mul_coeff2, WittVector.map_coeff, LaurentPolynomial.T_pow, mul_comm,
    ← LaurentPolynomial.single_eq_C_mul_T, single_mem_filteredLaurent_iff]
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [e]

theorem slot_degree_add (γ : ℤ) (c d : WittVector p S) : slotDegree γ (c + d) = slotDegree γ c + slotDegree γ d := by
  simp [slotDegree, mul_add]

theorem slot_degree_neg (γ : ℤ) (c : WittVector p S) : slotDegree γ (-c) = -slotDegree γ c := by
  rw [slotDegree, slotDegree, map_neg, mul_neg]

theorem slot_degree_mul (γ δ : ℤ) (c d : WittVector p S) : slotDegree (γ + δ) (c * d) = slotDegree γ c * slotDegree δ d := by
  simp only [slotDegree, map_mul, LaurentPolynomial.T_add]; ring

def translateWitt (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem truncWitt_coeff_of_le {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (translateWitt m a).coeff j = a.coeff j := by
  simp [translateWitt, h]

theorem slot_degree_of_mem_translate_support {Φ : Filtration2 S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : HasWittDegreeBound Φ γ m a) :
    slotDegree γ (translateWitt m a) ∈ wittSubring (filteredLaurent Φ) := by
  rw [slotDegree_mem_iff]; intro j
  simp only [translateWitt, WittVector.coeff_mk]
  split_ifs with hj
  · exact h j hj
  · exact zero_mem _

theorem witt_filtered_of_slot_mem {Φ : Filtration2 S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h :
    slotDegree γ c ∈ wittSubring (filteredLaurent Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : HasWittDegreeBound Φ γ m a := fun j hj => by
  rw [e j hj]; exact slotDegree_mem_iff.1 h j

end EquivariantBasisChanges

open EquivariantBasisChanges

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Filtration2 S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem truncate_eq_iff_coeff : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) h
    simpa [TruncatedWittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h i (by omega)

namespace EquivariantBasisChanges
theorem truncate_eq_of_coeff_eq {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := truncate_eq_iff_coeff.2 h
theorem truncate_truncWitt (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (translateWitt m a) = WittVector.truncate (m + 1) a :=
  truncate_eq_of_coeff_eq fun j hj => truncWitt_coeff_of_le a hj
end EquivariantBasisChanges

set_option linter.unusedSectionVars false
theorem HasWittDegreeBound.topPath : HasWittDegreeBound Φ γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]; exact zero_mem _

theorem HasWittDegreeBound.one2 : HasWittDegreeBound Φ 0 m (1 : WittVector p S) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]; simpa using Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]; exact zero_mem _

theorem HasWittDegreeBound.of_eq2 (ha : HasWittDegreeBound Φ γ m a) (e : γ = δ) : HasWittDegreeBound Φ δ m a := e ▸ ha

theorem HasWittDegreeBound.add (ha : HasWittDegreeBound Φ γ m a) (hb : HasWittDegreeBound Φ γ m b) :
    HasWittDegreeBound Φ γ m (a + b) := by
  refine witt_filtered_of_slot_mem (c := translateWitt m a + translateWitt m b) ?_ ?_
  · rw [slot_degree_add]; exact add_mem (slot_degree_of_mem_translate_support ha) (slot_degree_of_mem_translate_support hb)
  · refine truncate_eq_iff_coeff.1 ?_
    rw [map_add, map_add, truncate_truncWitt, truncate_truncWitt]

theorem HasWittDegreeBound.neg2 (ha : HasWittDegreeBound Φ γ m a) : HasWittDegreeBound Φ γ m (-a) := by
  refine witt_filtered_of_slot_mem (c := -translateWitt m a) ?_ ?_
  · rw [slot_degree_neg]; exact neg_mem (slot_degree_of_mem_translate_support ha)
  · refine truncate_eq_iff_coeff.1 ?_
    rw [map_neg, map_neg, truncate_truncWitt]

theorem HasWittDegreeBound.mul (ha : HasWittDegreeBound Φ γ m a) (hb : HasWittDegreeBound Φ δ m b) :
    HasWittDegreeBound Φ (γ + δ) m (a * b) := by
  refine witt_filtered_of_slot_mem (c := translateWitt m a * translateWitt m b) ?_ ?_
  · rw [slot_degree_mul]; exact mul_mem (slot_degree_of_mem_translate_support ha) (slot_degree_of_mem_translate_support hb)
  · refine truncate_eq_iff_coeff.1 ?_
    rw [map_mul, map_mul, truncate_truncWitt, truncate_truncWitt]

theorem HasWittDegreeBound.pow (ha : HasWittDegreeBound Φ γ m a) (r : ℕ) : HasWittDegreeBound Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact HasWittDegreeBound.one2.of_eq2 (by simp)
  | succ r ih => rw [pow_succ]; exact (ih.mul ha).of_eq2 (by push_cast; ring)

theorem HasWittDegreeBound.sum2 {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, HasWittDegreeBound Φ γ m (c i)) :
    HasWittDegreeBound Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact HasWittDegreeBound.topPath
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem HasWittDegreeBound.teichmuller2 {x : S} (hx : x ∈ Φ.F γ) : HasWittDegreeBound Φ γ m (WittVector.teichmuller p x) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.teichmuller_coeff_zero]; simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]; exact zero_mem _

theorem HasWittDegreeBound.mono (hm : Monotone Φ.F) (ha : HasWittDegreeBound Φ γ m a) (h : γ ≤ δ) : HasWittDegreeBound Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)

theorem HasWittDegreeBound.constantLift {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : HasWittDegreeBound Φ 0 m (constantLift p k S c) := fun j _ => by
  rw [WittAuxiliary.constantLift, WittVector.map_coeff, zero_mul]; exact hk _

theorem HasWittDegreeBound.act2 {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, HasWittDegreeBound Φ γ m (z i)) (i : Fin n) :
    HasWittDegreeBound Φ γ m (act2 B z i) := by
  simp only [WittAuxiliary.act2, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact HasWittDegreeBound.sum2 fun l _ => ((HasWittDegreeBound.constantLift hk (B i l)).mul (hz l)).of_eq2 (zero_add γ)

namespace EquivariantBasisChanges
theorem add_coeff_of_low_zero {x y : WittVector p S} {j : ℕ} (hx : ∀ l < j, x.coeff l = 0)
    (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  obtain ⟨u, rfl⟩ : ∃ u, x = WittVector.verschiebung^[j] u := ⟨_, WittVector.eq_iterate_verschiebung hx⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = WittVector.verschiebung^[j] v := ⟨_, WittVector.eq_iterate_verschiebung hy⟩
  rw [← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have h1 := WittVector.iterate_verschiebung_coeff (u + v) j 0
  have h2 := WittVector.iterate_verschiebung_coeff u j 0
  have h3 := WittVector.iterate_verschiebung_coeff v j 0
  simp only [zero_add] at h1 h2 h3
  rw [h1, h2, h3, WittVector.add_coeff_zero]
end EquivariantBasisChanges

theorem add_coeff_sub_mem_of_low_mem (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A) (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have hWittCoeffAux : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l; simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  have hCoeffMemA : ∀ l, c.coeff l ∈ A := by
    have : c ∈ wittSubring A := by
      refine add_mem (mem_wittSubring_iff.2 fun l => ?_) (mem_wittSubring_iff.2 fun l => ?_) <;>
      · rw [hWittCoeffAux]; split_ifs with h
        · first | exact ha l h | exact hb l h
        · exact zero_mem _
    exact mem_wittSubring_iff.1 this
  set a2 := WittVector.select (fun i => ¬P i) a
  set bRest := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl; rw [hWittCoeffAux]; simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + bRest)) := by
    have haSplit : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have hbSplit : WittVector.select P b + bRest = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -haSplit - hbSplit
  have hab := EquivariantBasisChanges.add_coeff_of_low_zero (hi a) (hi b)
  have hcab := EquivariantBasisChanges.add_coeff_of_low_zero (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [hWittCoeffAux, if_neg (lt_irrefl j)]
    have h1 : c2.coeff j = c.coeff j := by rw [hWittCoeffAux]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [hWittCoeffAux]; simp [P]
    have h3 : bRest.coeff j = b.coeff j := by rw [hWittCoeffAux]; simp [P]
    rw [h1, h2, h3]
    convert hCoeffMemA j using 1; ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left; rw [hWittCoeffAux, if_neg hl]

end WittAuxiliary
