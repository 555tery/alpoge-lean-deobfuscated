/- Reading edition
Shows that injective coordinate renaming preserves weight bounds and embeds relation
spaces, then transfers selected Frobenius powers to auxiliary slots modulo extended
relations.
-/

import P.NumberFields.W.WittScalingAndVanishingDescent
import P.Arithmetic.H.HomogenizationLawsProof
import P.Arithmetic.S.ScaledSubstitutionDegreeBounds
import P.Arithmetic.W.WittHomogenizationConstraintReduction
import P.Arithmetic.F.FrobeniusLiftHomogenizationReduction

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous (ExtendedIndex2 RelationIndex pairGradingTwist hQBound8 ackermannBound2
    weightedDegree2 hom relationPolys relationWittFamily liftedConstraintPow slotFrobeniusPow stageChoice2)

namespace SelectedFrobeniusPowerTransfer

def mapWittCoordIndex {κ' κ : Type} (n : ℕ) (e : κ' → κ) (v : CoordIndex fun _ : κ' => n) : CoordIndex fun _ : κ => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem map_witt_coord_index_injective {κ' κ : Type} (n : ℕ) {e : κ' → κ} (he : Function.Injective e) :
    Function.Injective (mapWittCoordIndex n e) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [mapWittCoordIndex, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (he h'.1) h'.2)

theorem indexWeight_mapDomain_reindex {κ' κ : Type} (p n : ℕ) (e : κ' → κ) (a : WittMultiIndex fun _ : κ' => n) :
    indexWeight p 1 (Finsupp.mapDomain (mapWittCoordIndex n e) a) = indexWeight p 1 a := by
  unfold indexWeight
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single v m => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]; rfl

theorem rename_mem_weight_interval {κ' κ : Type} (p : ℕ) (K : Type) [Field K] (n k : ℕ) {e : κ' → κ}
    (he : Function.Injective e) {F : CoordPolynomial K fun _ : κ' => n}
    (hF : F ∈ weightAtLeast p (fun _ : κ' => n) K 1 1 ⊓ weightAtMost p (fun _ : κ' => n) K 1 k) :
    rename (mapWittCoordIndex n e) F ∈ weightAtLeast p (fun _ : κ => n) K 1 1 ⊓ weightAtMost p (fun _ : κ => n) K 1 k := by
  classical
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hF
  rw [weightAtLeast, mem_restrictSupport_iff] at h1
  rw [weightAtMost, mem_restrictSupport_iff] at h2
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [weightAtLeast, mem_restrictSupport_iff, support_rename_of_injective (map_witt_coord_index_injective n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show 1 ≤ indexWeight p 1 _
    rw [indexWeight_mapDomain_reindex]
    exact h1 hb
  · rw [weightAtMost, mem_restrictSupport_iff, support_rename_of_injective (map_witt_coord_index_injective n he),
        Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show indexWeight p 1 _ ≤ k
    rw [indexWeight_mapDomain_reindex]
    exact h2 hb

theorem relation_space_comp_embedding_le {κ' κ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (n k : ℕ)
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) {e : κ' → κ} (he : Function.Injective e) :
    relationSpace p K n k (r ∘ e) ≤ relationSpace p K n k r := by
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨rename (mapWittCoordIndex n e) F, rename_mem_weight_interval p K n k he hF, ?_⟩
  simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
  rfl

theorem hom_weighted_degree_X {ι : Type} {s : ℕ} (w : ι → ℕ) (l : ι) :
    hom (φ := Unit) (s := s) w (weightedDegree2 w (X l)) (X l : MvPolynomial ι ℤ) = X (Sum.inl l) := by
  classical
  simp only [hom, weightedDegree2, support_X, Finset.sum_singleton, Finset.sup_singleton, coeff_X,
      Finsupp.weight_single,
    one_smul, tsub_self, Finsupp.single_zero, add_zero, Finsupp.mapDomain_single]
  rfl

theorem aux_relation_eq_extended_relation {ι κ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
    (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (E : κ → ℕ) (x : RelationIndex Empty Unit s) :
    relationWittFamily (s := s) p n k τ (fun i => i.elim) (selectedVariableFamily u) x =
      wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u) (Sum.map Empty.elim id x) := by
  rcases x with i | ⟨⟨j, f⟩, a⟩
  · exact i.elim
  · fin_cases a <;> simp [relationWittFamily, wittRelationFamily4, extendedRelationPolys, relationPolys,
      selectedVariableFamily, hom_weighted_degree_X]

theorem selected_family_frobenius_pow_eq {ι : Type} (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℕ → ι) (g : ℕ → ℕ) (j : ℕ) :
    liftedConstraintPow p n (selectedVariableFamily u) (fun j _ => g j) j () = selectedFrobeniusPower p n u g j () := by
  simp [liftedConstraintPow, selectedFrobeniusPower, selectedVariableFamily]

theorem slot_frobenius_pow_eq_aux_pow {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    slotFrobeniusPow (ι := ι) (s := s) p n (fun j _ => g j) j () =
        selectedFrobeniusPower p n (unitSlotIndex (ι := ι) s) g j () := by
  simp [slotFrobeniusPow, selectedFrobeniusPower, unitSlotIndex]

end SelectedFrobeniusPowerTransfer

open SelectedFrobeniusPowerTransfer in
theorem selected_frobenius_power_transfer : SelectedFrobeniusPowerTransfer := by
  intro ι κ _ _ n s k hn hnk τ u g p _ ρ E hτ j hj hg A hA
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h1, h2⟩ := ArithmeticCore.E.PositivelyHomogeneous.constraint_reduction_assembly
      ArithmeticCore.E.PositivelyHomogeneous.homogenization_laws ArithmeticCore.E.PositivelyHomogeneous.substitution_laws
    ArithmeticCore.E.PositivelyHomogeneous.relation_lift_membership ι Empty Unit n s k hn hnk τ (fun i =>
        i.elim) (selectedVariableFamily u)
        (fun j _ => g j) p hτ j hj ()
    (by simpa [selectedVariableFamily] using hk) hg A hA
  rw [selected_family_frobenius_pow_eq] at h1 h2
  rw [slot_frobenius_pow_eq_aux_pow] at h2
  refine ⟨h1, ?_⟩
  have hr : relationWittFamily (s := s) p n k τ (fun i => i.elim) (selectedVariableFamily u) =
      wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u) ∘ Sum.map Empty.elim id :=
          funext (aux_relation_eq_extended_relation p n k τ u ρ E)
  have hinj : Function.Injective (Sum.map (Empty.elim : Empty → κ)
      (id : (Fin s × Unit) × Fin 2 → _)) :=
    Sum.map_injective.2 ⟨fun a => a.elim, Function.injective_id⟩
  rw [hr] at h2
  have hle := relation_space_comp_embedding_le p (PrimeCoordinates.PrimeFieldClosure p) n
      (ArithmeticCore.E.PositivelyHomogeneous.hSecondCoord k)
      (wittRelationFamily4 p n (extendedRelationPolys n k τ E ρ u)) hinj
  exact (mul_le_mul' (sup_le_sup_left hle _) le_rfl) h2
