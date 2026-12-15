/- Reading edition
Defines a per-slot integer filtration on doubly polynomial rings and shows the Witt
addition pullback respects slot degrees, so outer and inner degrees sum to an original
degree.
-/

module
public import P.CoordinateModels.W.WittAdditionPullbackVariables

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback
open MvPolynomial WittAuxiliary

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem slot_degree_add (a b : WittMultiIndex dep) : slotDegree p (a + b) = slotDegree p a + slotDegree p b :=
  funext fun _ => map_add _ a b

theorem slot_degree_zero : slotDegree p (0 : WittMultiIndex dep) = 0 :=
  funext fun _ => map_zero _

theorem slot_degree_single (v : CoordIndex dep) (l : ι) :
    slotDegree p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 :=
  WeightedBounds.weight_single_one _ v

variable (p dep K) in
def slotGradingFiltration (l : ι) : Filtration2 (CoordPolynomial (CoordPolynomial K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((slotDegree p a l + slotDegree p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [WeightedBounds.eq_zero_of_mem_support_C ha, slot_degree_zero]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', slot_degree_add, slot_degree_add]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem monomial_mem_slotGrading (l : ι) (I a : WittMultiIndex dep) (c : K) :
    (monomial I (monomial a c) : CoordPolynomial (CoordPolynomial K dep) dep) ∈ (slotGradingFiltration p dep K l).F
        (slotDegree p a l + slotDegree p I l : ℕ) := by
  intro I' a' ha
  rw [coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  · simp at ha

variable [Fact p.Prime]

theorem additionPullback_X_mem (l : ι) (v : CoordIndex dep) :
    wittAdditionPullback p dep K (X v) ∈ (slotGradingFiltration p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have hSingleWeightCast : ∀ t : CoordIndex dep, ((slotDegree p (Finsupp.single t 1) l : ℕ) : ℤ) =
      (if t.1.1 = l then 1 else 0) * (p : ℤ) ^ t.1.2 := by
    intro t
    rw [slot_degree_single]
    split_ifs <;> simp
  have hw : HasWittDegreeBound (slotGradingFiltration p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : CoordPolynomial K dep →+* CoordPolynomial (CoordPolynomial K dep) dep) (wittVariables p dep K v.1.1)) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomial_mem_slotGrading (p := p) l 0 (Finsupp.single (mkCoord _ i hi') 1) (1 : K)
    rw [slot_degree_zero, Pi.zero_apply, add_zero, hSingleWeightCast] at h
    rw [WittVector.map_coeff, wittVariables_coeff hi']
    exact h
  have he : HasWittDegreeBound (slotGradingFiltration p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (wittVariables p dep (CoordPolynomial K dep) v.1.1) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomial_mem_slotGrading (p := p) l (Finsupp.single (mkCoord _ i hi') 1) 0 (1 : K)
    rw [slot_degree_zero, Pi.zero_apply, zero_add, hSingleWeightCast] at h
    rw [wittVariables_coeff hi']
    exact h
  have h := (hw.add he) v.1.2 le_rfl
  rw [additionPullback_X_eq_coeff_sum]
  convert h using 2
  split_ifs <;> simp

theorem additionPullback_monomial_mem (l : ι) (b : WittMultiIndex dep) (c : K) :
    wittAdditionPullback p dep K (monomial b c) ∈ (slotGradingFiltration p dep K l).F (slotDegree p b l) := by
  have hC : ∀ c : K, algebraMap K (CoordPolynomial (CoordPolynomial K dep) dep) c ∈ (slotGradingFiltration p dep K l).F 0 := fun c => by
    have h := monomial_mem_slotGrading (p := p) l (0 : WittMultiIndex dep) 0 c
    rw [slot_degree_zero] at h
    exact h
  rw [aeval_unique (wittAdditionPullback p dep K)]
  refine Filtration2.aeval_mem_of_homogeneous _ hC (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => additionPullback_X_mem l v) fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact weight_nat_cast b

theorem exists_support_slotDegree_split {I a : WittMultiIndex dep} {Q : CoordPolynomial K dep} (ha :
    a ∈ ((wittAdditionPullback p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, slotDegree p b = slotDegree p a + slotDegree p I := by
  rw [Q.as_sum, map_sum, coeff_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (additionPullback_monomial_mem l b _ I a hab).symm

end AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback
