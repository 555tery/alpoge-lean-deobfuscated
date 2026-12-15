/- Reading edition
Shows how constant translations act on specialization sets and lifts their stabilizer to
field automorphisms when the point generates the field.
-/

module
public import P.Consequences.S.SpecialisationRelationLemmas

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ProductCompatibility.TranslationStabilizer
open NumberField MvPolynomial importedLogForms Pointwise
variable (S : ProductCompatibility) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem const_self2 (c : S.G.RationalPoint2 S.E) : S.const S.E c = c := by
  have := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (RationalPoint2.has_rep c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact RationalPoint2.Has2.ext this (RationalPoint2.has_rep c)

private theorem map_const3 (f : K →ₐ[S.E] L) (c : S.G.RationalPoint2 S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K c) = S.const L c := by
  unfold ProductCompatibility.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.map_map2, e]

private theorem map_id2 (P : S.G.RationalPoint2 K) : S.G.map S.homogeneous ((AlgHom.id S.E K).restrictScalars S.k) P = P :=
  RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _ (RationalPoint2.has_rep P)) (RationalPoint2.has_rep P)

theorem specialisations_add_const (P : S.G.RationalPoint2 K) (b : S.G.RationalPoint2 S.E) : S.specialisations (P +
    S.const K b) = b +ᵥ S.specialisations P := by
  ext p
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · intro hp
    have := SpecialisationLemmas.specialises_add_const S hp (-b)
    have e1 : P + S.const K b + S.const K (-b) = P := by rw [map_neg, add_neg_cancel_right]
    have e2 : p + S.const S.E (-b) = -b + p := by rw [const_self2, add_comm]
    rw [e1, e2] at this
    exact this
  · intro hp
    have := SpecialisationLemmas.specialises_add_const S hp b
    have e : -b + p + S.const S.E b = p := by rw [const_self2]; abel
    rw [e] at this
    exact this

private theorem aeval_mem_intermediate_field (F : IntermediateField S.E K) {n : Type} (v : n → K) (hWitness : ∀ s, v s ∈ F)
    (p : MvPolynomial n S.k) : aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hWitness i)

private theorem adjoin_sub_const_coords_le {Q : S.G.RationalPoint2 K} {x ξ : Fin (S.r + 1) → K} (hx : Q.Has2 x)
    (c : S.G.RationalPoint2 S.E) {b : Fin (S.r + 1)} (hξ : (Q - S.const K c).Has2 ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) ≤ IntermediateField.adjoin S.E (Set.range x) := by
  let F := IntermediateField.adjoin S.E (Set.range x)
  have hc := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (RationalPoint2.has_rep c)
  obtain ⟨j, l, hjl⟩ := S.G.complete K Q (S.const K c) _ _ hx hc
  let w := fun m => aeval (Sum.elim x fun l => (IsScalarTower.toAlgHom S.k S.E K) (c.1.rep l)) (S.G.law j m)
  have hw : (Q - S.const K c).Has2 w := S.G.sound K Q (S.const K c) _ _ hx hc j l hjl
  have hStruct : ∀ m, w m ∈ F := fun m => aeval_mem_intermediate_field S F _ (by
    rintro (s | s)
    · exact IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
    · simpa using F.algebraMap_mem (c.1.rep s)) _
  obtain ⟨u, -, hAdmissibleWidth⟩ := hw.exists_finite_approx_smul hξ
  have hu : u = (w b)⁻¹ := by
    have := congrFun hAdmissibleWidth b
    simp only [hb, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨m, rfl⟩
  rw [hAdmissibleWidth, Pi.smul_apply, smul_eq_mul, hu]
  exact mul_mem (inv_mem (hStruct b)) (hStruct m)

theorem mem_stabilizer_iff2 (P : S.G.RationalPoint2 K) (b : S.G.RationalPoint2 S.E) :
    b ∈ S.specialisationStabilizer P ↔ ∀ p ∈ S.specialisations P, p + b ∈ S.specialisations P := by
  change b +ᵥ S.specialisations P = S.specialisations P ↔ _
  constructor
  · intro hb p hp
    rw [← hb, add_comm]
    exact Set.vadd_mem_vadd_set hp
  · intro h
    have hsub : b +ᵥ S.specialisations P ⊆ S.specialisations P := by
      rintro _ ⟨p, hp, rfl⟩
      change b + p ∈ S.specialisations P
      rw [add_comm]
      exact h p hp
    have h1 : P.Specialises2 S.E (P + S.const K b) := by
      rw [← SpecialisationLemmas.locus_vanishing_iff_specialises]
      intro q e hq hEvalZero
      refine (SpecialisationLemmas.locus_vanishing_iff_specialises S (P + S.const K b) (P + S.const K b)).2 (fun q e hq h0 => h0) q e hq
        fun p hp => hEvalZero p (hsub ?_)
      rwa [← specialisations_add_const]
    obtain ⟨prodB, ξ, x, hHas, hpx, hNormalizedChart, hxc, -⟩ := h1.local_model_log_estimate S.homogeneous
    have hle := adjoin_sub_const_coords_le S hpx b (by rw [add_sub_cancel_right]; exact hHas) hNormalizedChart.2.1
    have h2 : (P + S.const K b).Specialises2 S.E P := h1.reverse_of_trdeg_le hHas hpx hNormalizedChart.2.1 hxc.2.1
      (trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle))
    refine Set.Subset.antisymm hsub fun p hp => ?_
    rw [← specialisations_add_const]
    exact h2.trans hp

theorem Generates2.exists_stabilizer_galois_action {P : S.G.RationalPoint2 K} (h : S.Generates2 P) :
    ∃ τ : Multiplicative (S.specialisationStabilizer P) →* (K ≃ₐ[S.E] K), ∀ b : S.specialisationStabilizer P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  have homogeneous_eq_span_variable_pow : ∀ b : S.specialisationStabilizer P, P.Specialises2 S.E (P + S.const K b) ∧
      (P + S.const K b).Specialises2 S.E P := by
    intro b
    have hl : S.specialisations (P + S.const K b) = S.specialisations P := by
      rw [specialisations_add_const]
      exact AddAction.mem_stabilizer_iff.1 b.2
    refine ⟨?_, ?_⟩
    · rw [← SpecialisationLemmas.locus_vanishing_iff_specialises, ← hl, SpecialisationLemmas.locus_vanishing_iff_specialises]
      exact fun q e hq h0 => h0
    · rw [← SpecialisationLemmas.locus_vanishing_iff_specialises, hl, SpecialisationLemmas.locus_vanishing_iff_specialises]
      exact fun q e hq h0 => h0
  choose F hF using fun b => SpecialisationLemmas.Generates2.exists_algHom_of_mutual_specialisation S h
      (homogeneous_eq_span_variable_pow b).1 (homogeneous_eq_span_variable_pow b).2
  have hcomp : ∀ b c, (F b).comp (F c) = F (b + c) := fun b c => SpecialisationLemmas.Generates2.algHom_ext_of_map_eq S h (by
    have e : ((F b).comp (F c)).restrictScalars S.k = ((F b).restrictScalars S.k).comp ((F c).restrictScalars S.k) :=
      rfl
    rw [e, ← S.G.map_map2, hF c, map_add, hF b, map_const3, hF (b + c), AddSubgroup.coe_add, map_add, add_assoc])
  have hZeroTerm : F 0 = AlgHom.id S.E K := SpecialisationLemmas.Generates2.algHom_ext_of_map_eq S h (by
    rw [hF 0, map_id2, AddSubgroup.coe_zero, map_zero, add_zero])
  let e : S.specialisationStabilizer P → (K ≃ₐ[S.E] K) := fun b => AlgEquiv.ofAlgHom (F b) (F (-b))
    (by rw [hcomp, add_neg_cancel, hZeroTerm]) (by rw [hcomp, neg_add_cancel, hZeroTerm])
  refine ⟨{ toFun := fun b => e b.toAdd, map_one' := ?_, map_mul' := ?_ }, fun b => hF b⟩
  · ext x
    show F 0 x = x
    rw [hZeroTerm]
    rfl
  · intro b c
    ext x
    show F (b.toAdd + c.toAdd) x = F b.toAdd (F c.toAdd x)
    rw [← hcomp]
    rfl

end ArithmeticResults.LogCotangent2.ProductCompatibility.TranslationStabilizer
