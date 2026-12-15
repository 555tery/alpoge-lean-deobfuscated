/- Reading edition
Packages the generic point of a minimal prime component, constructs tangent derivations
dual to the free coordinates, proves they form a basis of derivations, and assembles the
resulting pair and imported model.
-/

module
public import P.Vojta.C.CramerTangentDerivations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.Field
open MvPolynomial ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.Derivation ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.IntegralDifferentialLift

variable {S : System} {lead : S.B → S.σ} {p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ)} {K : Type} [Field K]
  [CharZero K] {f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K}

structure GenericPointData (S : System) (lead : S.B → S.σ) (p : Ideal (MvPolynomial (S.σ ⊕ S.ν) ℚ))
    (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Prop where
  leadValid : S.IsCompatibleLead lead
  minimal : p ∈ ((normalizedRelationIdeal S) lead).minimalPrimes
  detNotMem : (jacobianMatrix3 S).det ∉ p
  ker : ∀ r, f r = 0 ↔ r ∈ p
  decomposes : IsFractionPresented f

namespace GenericPointData
variable (hc : GenericPointData S lead p f)
include hc

theorem map_eq_zero_of_mem_ideal {r : MvPolynomial (S.σ ⊕ S.ν) ℚ} (hr : r ∈ (normalizedRelationIdeal S) lead) : f r = 0 :=
  (hc.ker r).2 (hc.minimal.1.2 hr)

theorem map_relation_eq_zero (i : S.ν) : f ((ratRelation S) i) = 0 :=
  hc.map_eq_zero_of_mem_ideal (Ideal.subset_span (Or.inl ⟨i, rfl⟩))

theorem map_lead_coord_eq_one (s : S.σ) : f (X (.inl (lead (S.β (.inl s))))) = 1 :=
  sub_eq_zero.1 (by rw [← map_one f, ← map_sub]; exact hc.map_eq_zero_of_mem_ideal (Ideal.subset_span (Or.inr ⟨s, rfl⟩)))

theorem map_jacobian_det_ne_zero : f (jacobianMatrix3 S).det ≠ 0 := fun h => hc.detNotMem ((hc.ker _).1 h)

def normalizedTangentDerivation (t : S.GridBoundary lead) : Derivation ℚ K K :=
  (f (jacobianMatrix3 S).det)⁻¹ • extendDerivation ((tangentDerivation S) t.1) hc.decomposes fun r hr => (hc.ker _).2
    (deriv_mem_minimal_prime _ ((tangent_derivation_preserves_ideal S) lead hc.leadValid t) hc.minimal ((hc.ker r).1 hr))

theorem tangent_apply_coord (t : S.GridBoundary lead) (s : S.σ) : hc.normalizedTangentDerivation t (f (X (.inl s))) = if t.1 = s then 1 else 0 := by
  simp only [normalizedTangentDerivation, Derivation.smul_apply, extend_derivation_apply_image, tangent_derivation_X, cramerVectorField, Sum.elim_inl,
    smul_eq_mul]
  by_cases h : t.1 = s
  · subst h; simp [inv_mul_cancel₀ hc.map_jacobian_det_ne_zero]
  · simp [h, Ne.symm h]

theorem derivation_eq_zero_of_vanishes_on_free (E : Derivation ℚ K K) (hE : ∀ s, E (f (X (.inl s))) = 0) : E = 0 := by
  have hWitness : Matrix.mulVec (f.mapMatrix (jacobianMatrix3 S)) (fun j => E (f (X (.inr j)))) = 0 := by
    ext i
    have h0 := congrArg E (hc.map_relation_eq_zero i)
    rw [map_zero, ring_hom_eq_aeval_images f ((ratRelation S) i), derivation_aeval_eq_sum_pderiv6, Fintype.sum_sum_type] at h0
    simp only [hE, mul_zero, Finset.sum_const_zero, zero_add] at h0
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.zero_apply]
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [jacobianMatrix3, Matrix.of_apply, ring_hom_eq_aeval_images f]
  have hDetAux4 : (f.mapMatrix (jacobianMatrix3 S)).det ≠ 0 := by
    rw [← RingHom.map_det]; exact hc.map_jacobian_det_ne_zero
  have imported_bound_spec : ∀ l, E (f (X l)) = 0 := by
    rintro (s | j)
    · exact hE s
    · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hDetAux4 hWitness) j
  refine derivation_eq_zero_of_vanish_on_image hc.decomposes E fun r => ?_
  rw [ring_hom_eq_aeval_images f r, derivation_aeval_eq_sum_pderiv6]
  simp [imported_bound_spec]

omit hc in
abbrev finEquivGridBoundary (S : System) (lead : S.B → S.σ) : Fin (Fintype.card (S.GridBoundary lead)) ≃ S.GridBoundary lead :=
  (Fintype.equivFin _).symm

theorem tangent_linear_independent :
    LinearIndependent K fun j => hc.normalizedTangentDerivation (finEquivGridBoundary S lead j) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun E : Derivation ℚ K K => E (f (X (.inl (finEquivGridBoundary S lead i).1)))) hg
  simp only [sum_smul_derivation_apply3, tangent_apply_coord, Derivation.zero_apply] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hji
    rw [if_neg, mul_zero]
    intro h'
    exact hji ((finEquivGridBoundary S lead).injective (Subtype.ext h'))
  · intro h'; exact absurd hi h'

theorem tangent_span_top : ⊤ ≤ Submodule.span K (Set.range fun j => hc.normalizedTangentDerivation (finEquivGridBoundary S lead j)) := by
  intro E _
  have hE : E = ∑ j, E (f (X (.inl (finEquivGridBoundary S lead j).1))) • hc.normalizedTangentDerivation (finEquivGridBoundary S lead j) := by
    rw [← sub_eq_zero]
    refine hc.derivation_eq_zero_of_vanishes_on_free _ fun s => ?_
    rw [Derivation.sub_apply, sum_smul_derivation_apply3]
    by_cases hs : lead (S.β (.inl s)) = s
    · have h1 := hc.map_lead_coord_eq_one s
      rw [hs] at h1
      simp [h1]
    · simp only [tangent_apply_coord]
      rw [Finset.sum_eq_single ((finEquivGridBoundary S lead).symm ⟨s, hs⟩)]
      · simp
      · intro j _ hj
        rw [if_neg, mul_zero]
        intro h
        apply hj
        rw [Equiv.eq_symm_apply]
        exact Subtype.ext h
      · simp
  rw [hE]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

def tangentBasis : Module.Basis (Fin (Fintype.card (S.GridBoundary lead))) K (Derivation ℚ K K) :=
  Module.Basis.mk hc.tangent_linear_independent hc.tangent_span_top

theorem tangent_basis_apply (j : Fin (Fintype.card (S.GridBoundary lead))) :
    hc.tangentBasis j = hc.normalizedTangentDerivation (finEquivGridBoundary S lead j) :=
  Module.Basis.mk_apply _ _ _

end GenericPointData

abbrev NonzeroCoord (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Type := {l : S.σ ⊕ S.ν // f (X l) ≠ 0}

def coordinateTuple (f : MvPolynomial (S.σ ⊕ S.ν) ℚ →+* K) : Fin (Nat.card (NonzeroCoord f) + 1) → K :=
  Fin.cons 1 fun i => f (X ((Finite.equivFin (NonzeroCoord f)).symm i).1)

theorem coords_succ_eq (l : S.σ ⊕ S.ν) (hl : f (X l) ≠ 0) :
    coordinateTuple f ((Finite.equivFin (NonzeroCoord f) ⟨l, hl⟩).succ) = f (X l) := by
  simp [coordinateTuple]

namespace GenericPointData
variable (hc : GenericPointData S lead p f)
include hc

theorem adjoin_coordinate_tuple_eq_top : IntermediateField.adjoin ℚ (Set.range (coordinateTuple f)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, b, hb, rfl⟩ := hc.decomposes y
  have h1 : ∀ l, f (X l) ∈ IntermediateField.adjoin ℚ (Set.range (coordinateTuple f)) := by
    intro l
    by_cases hl : f (X l) = 0
    · rw [hl]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨_, coords_succ_eq l hl⟩
  have hmem : ∀ r, f r ∈ IntermediateField.adjoin ℚ (Set.range (coordinateTuple f)) := by
    intro r
    rw [ring_hom_eq_aeval_images f r]
    induction r using MvPolynomial.induction_on with
    | C q => rw [aeval_C]; exact IntermediateField.algebraMap_mem _ q
    | add r q hr hq => rw [map_add]; exact add_mem hr hq
    | mul_X r l hr => rw [map_mul, aeval_X]; exact mul_mem hr (h1 l)
  exact div_mem (hmem a) (hmem b)

def pair2 : StatementData.Pair where
  K := K
  M := Nat.card (NonzeroCoord f)
  x := coordinateTuple f
  x_zero := rfl
  x_ne := by
    intro b
    refine Fin.cases ?_ (fun i => ?_) b
    · simp [coordinateTuple]
    · simpa [coordinateTuple] using ((Finite.equivFin (NonzeroCoord f)).symm i).2
  auxProof := hc.adjoin_coordinate_tuple_eq_top
  n := Fintype.card (S.GridBoundary lead)
  shiftDerivation := hc.tangentBasis
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def transportModel : S.ImportedModel lead where
  P := hc.pair2
  X := fun l => f (X l)
  zero i := by
    show aeval (fun l => f (X l)) (S.ρ i) = 0
    rw [← (aeval_rat_relation S), ← ring_hom_eq_aeval_images f]
    exact hc.map_relation_eq_zero i
  jacobian := by
    show (Matrix.of fun i j => aeval (fun l => f (X l)) (pderiv (.inr j) (S.ρ i))).det ≠ 0
    rw [← (aeval_jacobian_det S), ← ring_hom_eq_aeval_images f]
    exact hc.map_jacobian_det_ne_zero
  hLeadOne3 := hc.map_lead_coord_eq_one
  hXOneOrVar := by
    intro b
    refine Fin.cases (Or.inl ?_) (fun i => Or.inr ⟨((Finite.equivFin (NonzeroCoord f)).symm i).1, ?_⟩) b
    · exact hc.pair2.x_zero
    · show coordinateTuple f i.succ = _
      exact Fin.cons_succ _ _ _
  coord := by
    intro l
    by_cases hl : f (X l) = 0
    · exact Or.inl hl
    · exact Or.inr ⟨(Finite.equivFin (NonzeroCoord f) ⟨l, hl⟩).succ, coords_succ_eq l hl⟩
  free := finEquivGridBoundary S lead
  dual := by
    intro j s
    have h := hc.tangent_basis_apply j
    show hc.tangentBasis j (f (X (.inl s))) = _
    rw [h]
    exact hc.tangent_apply_coord _ s

theorem exists_specialization_of_le_ker {F : Type} [Field F] [CharZero F] (x : S.σ ⊕ S.ν → F)
    (hx : p ≤ RingHom.ker (aeval x : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] F)) :
    ∃ φ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) →ₐ[ℚ] F,
      ∀ l, φ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = x l := by
  let g : MvPolynomial (S.σ ⊕ S.ν) ℚ →ₐ[ℚ] K := aeval fun l => f (X l)
  have hg : ∀ r, g r = f r := fun r => (ring_hom_eq_aeval_images f r).symm
  have hKer : ∀ a ∈ RingHom.ker g, aeval x a = 0 := by
    intro r hr
    apply hx
    rw [RingHom.mem_ker, hg] at hr
    exact (hc.ker r).1 hr
  have hadj : Algebra.adjoin ℚ (Set.range fun l => f (X l)) = g.range := Algebra.adjoin_range_eq_range_aeval ℚ _
  let e₁ : Algebra.adjoin ℚ (Set.range fun l => f (X l)) ≃ₐ[ℚ] g.range :=
    Subalgebra.equivOfEq (Algebra.adjoin ℚ (Set.range fun l => f (X l))) g.range hadj
  let e₂ : (MvPolynomial (S.σ ⊕ S.ν) ℚ ⧸ RingHom.ker g) ≃ₐ[ℚ] g.range := Ideal.quotientKerEquivRange g
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) hKer).comp (e₂.symm.toAlgHom.comp e₁.toAlgHom),
    fun l => ?_⟩
  have h1 : e₁ ⟨f (X l), Algebra.subset_adjoin (Set.mem_range_self l)⟩ = e₂ (Ideal.Quotient.mk _ (X l)) := by
    apply Subtype.ext
    simp [e₁, e₂, Ideal.quotientKerEquivRange, g]
  show Ideal.Quotient.liftₐ (RingHom.ker g) (aeval x) hKer (e₂.symm (e₁ _)) = x l
  rw [h1, AlgEquiv.symm_apply_apply, Ideal.Quotient.liftₐ_apply]
  exact (Ideal.Quotient.lift_mk (RingHom.ker g) _ hKer).trans (by simp)

end GenericPointData

end ArithmeticCore.V.CenteredGaussianCombinations.FiniteImportedModelCover.Field
