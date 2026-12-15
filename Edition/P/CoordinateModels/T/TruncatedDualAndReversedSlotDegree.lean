/- Reading edition
Studies coefficient functionals on truncated polynomial spaces, computing annihilators of
weight-restricted subspaces, and introduces a reversed slot degree whose additivity and
finiteness yield matching dimensions of truncated subspaces and their duals.
-/

module
public import P.CoordinateModels.W.WeightedMonomialCountsAndDualDimensions

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def conjugationEndomorphism (I : WittMultiIndex dep) : TruncatedDual p dep K N := (lcoeff K I).comp (truncatedSpace p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeffFunctional_apply (I : WittMultiIndex dep) (Q : truncatedSpace p dep K N) :
    conjugationEndomorphism p K N I Q = (Q : CoordPolynomial K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem mem_truncatedAnnihilator_iff {M : Submodule K (CoordPolynomial K dep)} {φ : TruncatedDual p dep K N} :
    φ ∈ truncatedAnnihilator p dep K N M ↔ ∀ Q : truncatedSpace p dep K N, (Q : CoordPolynomial K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_mem_truncatedSpace {I : WittMultiIndex dep} (hI : indexWeight p 1 I < N) : (monomial I 1 :
    CoordPolynomial K dep) ∈ truncatedSpace p dep K N :=
  (monomial_mem_restrictSupport K).2 (Or.inl hI)

omit [DecidableEq ι] in
theorem finite_indexWeight_lt (N : ℝ) : {I : WittMultiIndex dep | indexWeight p 1 I < N}.Finite :=
  (finite_index_weight_le (p := p) N).subset fun a (h : indexWeight p 1 a < N) => (h.le : indexWeight p 1 a ≤ N)

omit [DecidableEq ι] in
theorem dual_eq_sum_coeffFunctional (φ : TruncatedDual p dep K N) :
    φ = ∑ I ∈ (finite_indexWeight_lt (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomial_mem_truncatedSpace ((finite_indexWeight_lt N).mem_toFinset.1 I.2)⟩ •
          conjugationEndomorphism p K N I.1 := by
  refine LinearMap.ext fun Q => ?_
  have hQ : Q = ∑ I ∈ (finite_indexWeight_lt (p := p) (dep := dep) N).toFinset.attach,
      (Q : CoordPolynomial K dep).coeff I.1 • (⟨monomial I.1 1, monomial_mem_truncatedSpace
          ((finite_indexWeight_lt N).mem_toFinset.1 I.2)⟩ :
        truncatedSpace p dep K N) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach _ fun I => (monomial I ((Q : CoordPolynomial K dep).coeff I) : CoordPolynomial K dep)]
    conv_lhs => rw [(Q : CoordPolynomial K dep).as_sum]
    refine Finset.sum_subset (fun I hI => (Set.Finite.mem_toFinset _).2 (mem_weight_lt_iff.1 Q.2 I hI)) fun I _ hI => ?_
    rw [notMem_support_iff.1 hI, map_zero]
  conv_lhs => rw [hQ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, coeffFunctional_apply, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
theorem annihilator_restrictSupport_eq_span (U : Set (WittMultiIndex dep)) :
    truncatedAnnihilator p dep K N (restrictSupport K U) = Submodule.span K (conjugationEndomorphism p K N '' Uᶜ) := by
  apply le_antisymm
  · intro φ hφ
    rw [dual_eq_sum_coeffFunctional φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · rw [mem_truncatedAnnihilator_iff.1 hφ _ ((monomial_mem_restrictSupport K).2 (Or.inl hI)), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    refine mem_truncatedAnnihilator_iff.2 fun Q hQ => ?_
    rw [coeffFunctional_apply]
    by_contra h
    exact hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem annihilator_weightBelow_eq_bot : truncatedAnnihilator p dep K N (weightBelow p dep K 1 N) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  exact LinearMap.ext fun Q => mem_truncatedAnnihilator_iff.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem annihilator_weightAtLeast_eq_top : truncatedAnnihilator p dep K N (weightAtLeast p dep K 1 N) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine mem_truncatedAnnihilator_iff.2 fun Q hQ => ?_
  have : Q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun a ha => absurd (mem_weight_lt_iff.1 Q.2 a ha) (not_lt.2 (mem_weightedDegGeOne.1 hQ a ha))
  rw [this, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem annihilator_map_dualMap_eq_comap {u u' : Module.End K (truncatedSpace p dep K N)} {g :
    CoordPolynomial K dep →ₗ[K] CoordPolynomial K dep}
    (hu : ∀ Q, (u Q : CoordPolynomial K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q) (M :
        Submodule K (CoordPolynomial K dep)) :
    (truncatedAnnihilator p dep K N M).map u.dualMap = truncatedAnnihilator p dep K N (M.comap g) := by
  apply le_antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    refine mem_truncatedAnnihilator_iff.2 fun Q hQ => mem_truncatedAnnihilator_iff.1 hφ (u Q) ?_
    rwa [hu]
  · intro ψ hψ
    refine ⟨u'.dualMap ψ, mem_truncatedAnnihilator_iff.2 fun Q hQ => mem_truncatedAnnihilator_iff.1 hψ (u' Q) ?_,
        LinearMap.ext fun Q => ?_⟩
    · rwa [Submodule.mem_comap, ← hu, h]
    · simp only [LinearMap.dualMap_apply, h']

def reversedSlotDegree (p : ℕ) (a : WittMultiIndex dep) : ι → ℕ := slotDegree p (a.mapDomain reverseCoord)

variable (p dep) in
def slotVectorWeight (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem indexWeight_eq_slotVectorWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : indexWeight p ω a =
    slotVectorWeight p dep ω (slotDegree p a) := indexWeight_eq_sum ω a

omit [Fintype ι] [DecidableEq ι] in
theorem mapDomain_reverse_reverse (a : WittMultiIndex dep) : (a.mapDomain (reverseCoord (dep := dep))).mapDomain reverseCoord = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (reverseCoord ∘ reverseCoord : CoordIndex dep → CoordIndex dep) = id := funext reverse_reverse2
  rw [this, Finsupp.mapDomain_id]

theorem reversedWeight_eq_slotVectorWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : dualIndexWeight p ω a =
    slotVectorWeight p dep ω (reversedSlotDegree p a) := by
  rw [reversedSlotDegree, ← indexWeight_eq_slotVectorWeight, ← dual_weight_reverse_eq_index_weight, mapDomain_reverse_reverse]

omit [Fact p.Prime] [Fintype ι] in
theorem slot_degree_add (a b : WittMultiIndex dep) : slotDegree p (a + b) = slotDegree p a + slotDegree p b :=
    funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem slot_degree_zero : slotDegree p (0 : WittMultiIndex dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem slot_degree_single (v : CoordIndex dep) (s : ℕ) : slotDegree p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  rw [slotDegree, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [Fact p.Prime] [Fintype ι] in
theorem reversedSlotDegree_add (a b : WittMultiIndex dep) : reversedSlotDegree p (a + b) =
    reversedSlotDegree p a + reversedSlotDegree p b := by
  rw [reversedSlotDegree, Finsupp.mapDomain_add, slot_degree_add, reversedSlotDegree, reversedSlotDegree]

omit [Fact p.Prime] [Fintype ι] in
theorem reversedSlotDegree_zero : reversedSlotDegree p (0 : WittMultiIndex dep) = 0 := by
  rw [reversedSlotDegree, Finsupp.mapDomain_zero, slot_degree_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem reversedSlotDegree_single (v : CoordIndex dep) (s : ℕ) :
    reversedSlotDegree p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (reverseCoord v).1.2 * s) := by
  rw [reversedSlotDegree, Finsupp.mapDomain_single, slot_degree_single]
  rfl

omit [DecidableEq ι] in
theorem finite_reversedWeight_lt (N : ℝ) : {a : WittMultiIndex dep | dualIndexWeight p 1 a < N}.Finite := by
  refine ((finite_indexWeight_lt (p := p) (dep := dep) N).image (Finsupp.mapDomain reverseCoord)).subset fun a ha => ?_
  refine ⟨a.mapDomain reverseCoord, ?_, mapDomain_reverse_reverse a⟩
  rwa [Set.mem_ofPred_eq, ← dual_weight_reverse_eq_index_weight, mapDomain_reverse_reverse]

omit [DecidableEq ι] in
theorem finite_reversedWeightBelow (N : ℝ) : Module.Finite K (dualWeightLT p dep K 1 N) :=
  have := (finite_reversedWeight_lt (p := p) (dep := dep) N).to_subtype
  Module.Finite.of_basis (basisRestrictSupport K _)

theorem finrank_reversedWeightBelow_eq_dual (N : ℝ) : Module.finrank K (dualWeightLT p dep K 1 N) =
    Module.finrank K (TruncatedDual p dep K N) := by
  rw [finrank_eq_ncard_weight_lt]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)

theorem ker_eq_of_map_top_map_bot (π : CoordPolynomial K dep →ₗ[K] TruncatedDual p dep K N) (hlt : (dualWeightLT p dep K 1 N).map π = ⊤)
    (hNegOne2 : (dualWeightGE p dep K 1 N).map π = ⊥) : LinearMap.ker π = dualWeightGE p dep K 1 N := by
  classical
  have hle : dualWeightGE p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 hNegOne2
  refine le_antisymm (fun φ hφ => ?_) hle
  have := finite_reversedWeightBelow (p := p) (dep := dep) (K := K) N
  have hinj : Function.Injective (π.domRestrict (dualWeightLT p dep K 1 N)) := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_reversedWeightBelow_eq_dual N), ← LinearMap.range_eq_top,
      LinearMap.range_domRestrict, hlt]
  have hsup : dualWeightLT p dep K 1 N ⊔ dualWeightGE p dep K 1 N = ⊤ := by
    rw [dualWeightLT, dualWeightGE, restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, ← restrictSupport_univ]
    congr 1
    ext a
    simpa using lt_or_ge _ _
  obtain ⟨φ₁, h₁, φ₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : φ ∈ _ ⊔ _)
  have h0 : π φ₁ = 0 := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (hle h₂), add_zero] at hφ
    exact hφ
  have : (⟨φ₁, h₁⟩ : dualWeightLT p dep K 1 N) = 0 := hinj (by rw [map_zero]; exact h0)
  rw [show φ₁ = 0 from congrArg Subtype.val this, zero_add]
  exact h₂

end AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
