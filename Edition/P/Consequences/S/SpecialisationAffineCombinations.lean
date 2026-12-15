/- Reading edition
Defines the linear map of log-form values on derivations, transfers span membership
through embeddings, and proves specialisations of a generic point are closed under p minus
q plus s.
-/

module
public import P.Consequences.D.DifferentialImagesAndDenseSpecialisations
public import P.Consequences.C.CompositumSpecialisationDifferences
public import P.Consequences.D.DerivationRanksAndTranscendenceDegree

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace SpecialisationsClosedUnderSubAdd

def logFormValueMap (ω : importedLogForms ρ) {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (o : Fin (r + 1))
    (x : Fin (r + 1) → L) : Derivation E L L →ₗ[L] (Fin ω.g → L) where
  toFun D a := ω.value2 a o x D
  map_add' D D' := by funext a; simp [importedLogForms.value2, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by funext a; simp [importedLogForms.value2, Finset.mul_sum, mul_left_comm]

theorem algebraMap_mem_span {K M κ : Type} [Field K] [Field M] [Algebra K M] {g : ℕ} (e : κ → Fin g → K)
    {v : Fin g → K} (hWitness : v ∈ Submodule.span K (Set.range e)) :
    (fun a => algebraMap K M (v a)) ∈ Submodule.span M (Set.range fun j a => algebraMap K M (e j a)) := by
  let f : (Fin g → K) →ₗ[K] (Fin g → M) := LinearMap.pi fun a => (Algebra.linearMap K M).comp (LinearMap.proj a)
  have h1 : f v ∈ (Submodule.span K (Set.range e)).map f := Submodule.mem_map_of_mem hWitness
  rw [Submodule.map_span, ← Set.range_comp] at h1
  exact Submodule.span_le_restrictScalars K M _ h1

theorem logForm_mem_span_basis (ω : importedLogForms ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (hgen : IntermediateField.adjoin E (Set.range ξ) = ⊤) {m : ℕ}
    (e : Fin m → Fin ω.g → E)
    (he : ∀ D : Derivation E K K,
      (fun a => ω.value2 a o ξ D) ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)))
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.value2 a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  obtain ⟨n, y, hy⟩ := FieldDerivations.exists_finite_transcendence_basis (C := K) hgen
  obtain ⟨bas, transcendence_basis_scaled_coords⟩ := FieldDerivations.exists_dual_derivation_basis2 (C := K) (K := K) hy
  letI : Algebra K M := j.toRingHom.toAlgebra
  haveI : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have hExp := derivation_eq_sum_dual_basis (M := M) hy (fun i => bas i) transcendence_basis_scaled_coords D
  have hsum : (fun a => ω.value2 a o (fun l => j (ξ l)) D) =
      ∑ i, D (j (y i)) • fun a => algebraMap K M (ω.value2 a o ξ (bas i)) := by
    funext a
    simp only [importedLogForms.value2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => aeval_comp_alg_hom4 (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ i, D (j (y i)) * algebraMap K M (bas i (ξ l)) := fun l => hExp (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have := algebraMap_mem_span (M := M) _ (he (bas i))
  simpa [← IsScalarTower.algebraMap_apply] using this

end SpecialisationsClosedUnderSubAdd

namespace importedLogForms.importedGroupLaw
variable {ω : importedLogForms ρ} {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
  [IsScalarTower k E K]

theorem specialises_map_base_change (G : ω.importedGroupLaw) (hρ : Homogeneous2 ρ) {P : G.RationalPoint2 K} {p : G.RationalPoint2 E}
    (h : P.Specialises2 E p) : P.Specialises2 E (G.map hρ (IsScalarTower.toAlgHom k E K) p) := by
  intro q e hq h0
  have hm := G.map_has_coords hρ (IsScalarTower.toAlgHom k E K) (RationalPoint2.has_rep p)
  obtain ⟨u, -, hrep⟩ := hm.exists_finite_approx_smul (RationalPoint2.has_rep (G.map hρ (IsScalarTower.toAlgHom k E K) p))
  rw [hrep, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K) (p.1.rep l)) q = algebraMap E K (aeval p.1.rep q) :=
    SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (Algebra.ofId E K) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem map_toAlgHom_self (G : ω.importedGroupLaw) (hρ : Homogeneous2 ρ) (t : G.RationalPoint2 E) :
    G.map hρ (IsScalarTower.toAlgHom k E E) t = t := by
  have h1 := G.map_map2 hρ (IsScalarTower.toAlgHom k E E) (IsScalarTower.toAlgHom k E E) t
  have h2 : (IsScalarTower.toAlgHom k E E).comp (IsScalarTower.toAlgHom k E E) = IsScalarTower.toAlgHom k E E := by
    ext; simp
  rw [h2] at h1
  exact G.map_injective3 hρ _ h1

end importedLogForms.importedGroupLaw

theorem specialisation_affine_closed : SpecialisationsClosedUnderSubAdd := by
  intro k _ _ r ι ρ hρ ω G homogeneous_eq_span_variable_pow E K _ _ _ _ _ _ _ o ξ P hξ hP hgen hconst p q s hp hq hs
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨m, e, he⟩ := hconst
  have heBound : ∀ D : Derivation E K K, (fun a => ω.value2 a o ξ D) ∈
      Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := fun D => (he _).1 ⟨D, trivial, rfl⟩
  let U := Submodule.span E (Set.range e)
  let hTrBasis := Module.finBasis E U
  let u : Fin (Module.finrank E U) → Fin ω.g → E := fun j => (hTrBasis j : Fin ω.g → E)
  have hu : LinearIndependent E u := hTrBasis.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hSpan2 : ∀ j, e j ∈ Submodule.span E (Set.range u) := fun j => by
    have hj : e j ∈ U := Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨hTrBasis.repr ⟨e j, hj⟩, ?_⟩
    have := congrArg Subtype.val (hTrBasis.sum_repr ⟨e j, hj⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective k E K K
  have hP4 : P.Specialises2 E P := fun _ _ _ h => h
  have hPs := G.specialises_map_base_change hρ hs
  have S1 := G.specialises_sub_map hρ i i' hi hP4 hPs
  have WeightedMaximum := G.specialises_sub_map hρ i i' hi hp hq
  obtain ⟨b, δ, x, hDeltaBound5, hx, hDeltaAux7, hxc, -⟩ := S1.local_model_log_estimate hρ
  have hAdjoinTop6 : IntermediateField.adjoin E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hgen]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin E (Set.range x)
    let jInvariantFormula : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    let shearedFiltration : Fin (r + 1) → F := fun l => algebraMap E F ((-s).1.rep l)
    have hPx : (P - G.map hρ (IsScalarTower.toAlgHom k E K) s).Has2 fun l => (F.val.restrictScalars k) (jInvariantFormula l) := hx
    have hsy : (G.map hρ (IsScalarTower.toAlgHom k E K) (-s)).Has2 fun l => (F.val.restrictScalars k) (shearedFiltration l) :=
      G.map_has_coords hρ (IsScalarTower.toAlgHom k E K) (importedLogForms.RationalPoint2.has_rep (-s))
    obtain ⟨z, hz, -⟩ := G.exists_common_sub_coords (F.val.restrictScalars k) Subtype.val_injective
      (F.val.restrictScalars k) jInvariantFormula shearedFiltration hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨c, -, hSpecialization2⟩ := hz.exists_finite_approx_smul hP
    have ho : c * ((z o : F) : K) = 1 := by
      have := congrFun hSpecialization2 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have hcF : c ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun hSpecialization2 l]
    exact mul_mem hcF (z l).2
  have hRestriction6 : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤ Algebra.trdeg E K := by
    let L := IntermediateField.adjoin E (Set.range δ)
    let deltaBase : Fin (r + 1) → L := fun l => ⟨δ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    have hProductAux13 : IntermediateField.adjoin E (Set.range deltaBase) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have hcLarge : ω.InChart2 b deltaBase := ⟨hDeltaAux7.1, Subtype.ext hDeltaAux7.2.1, fun i => Subtype.val_injective
      ((SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (L.val.restrictScalars k) deltaBase (ρ i)).symm.trans (hDeltaAux7.2.2 i))⟩
    let W := SpecialisationsClosedUnderSubAdd.logFormValueMap (E := E) ω b deltaBase
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := homogeneous_eq_span_variable_pow L b deltaBase hcLarge (D.restrictScalars k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact FieldDerivations.derivation_zero_of_algebraic_adjoin D (S := Set.range deltaBase)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, hProductAux13 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range deltaBase)))
    have hSpan15 : Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (e j a)) ≤
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun j => SpecialisationsClosedUnderSubAdd.algebraMap_mem_span u (hSpan2 j))
    have hc : ∀ j : K →ₐ[E] K₂, ω.InChart2 o fun l => j (ξ l) := fun j =>
      ⟨hξ.1, by simp [hξ.2.1], fun i =>
        (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (j.restrictScalars k) ξ (ρ i)).trans (by rw [hξ.2.2 i, map_zero])⟩
    have hMembership6 : ∀ D, (fun a => algebraMap L K₂ (W D a)) ∈
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) := by
      intro D
      obtain ⟨D₂, hNondeg3⟩ := FieldDerivations.exists_derivation_extension (C := L) (K := K₂) D
      have hQLower := G.map_has_coords hρ (i.restrictScalars k) hP
      have hQBound := G.map_has_coords hρ (i'.restrictScalars k) hP
      have thetaLevel : (fun a => algebraMap L K₂ (W D a)) =
          (fun a => ω.value2 a o (fun l => i (ξ l)) D₂) - fun a => ω.value2 a o (fun l => i' (ξ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (G.invariant K₂ _ _ _ _ δ o o b hQLower hQBound hDeltaBound5 (hc i)
            (hc i') hDeltaAux7 a (D₂.restrictScalars k))
        simp only [W, SpecialisationsClosedUnderSubAdd.logFormValueMap, LinearMap.coe_mk, AddHom.coe_mk,
            importedLogForms.value2, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (L.val.restrictScalars k) deltaBase _).symm
        · exact (hNondeg3 (deltaBase l)).symm
      rw [thetaLevel]
      exact hSpan15 (Submodule.sub_mem _ (SpecialisationsClosedUnderSubAdd.logForm_mem_span_basis ω o ξ hgen e heBound i D₂)
        (SpecialisationsClosedUnderSubAdd.logForm_mem_span_basis ω o ξ hgen e heBound i' D₂))
    have h1 := SpecialisationsClosedUnderSubAdd.trdeg_le_of_derivation_embedding (M := K₂) hProductAux13 W hW u hMembership6
    have h2 := SpecialisationsClosedUnderSubAdd.le_trdeg_of_independent_in_range hgen
        (SpecialisationsClosedUnderSubAdd.logFormValueMap (E := E) ω o ξ) u hu
      fun j => by
        obtain ⟨D, -, hD⟩ := (he _).2 (SpecialisationsClosedUnderSubAdd.algebraMap_mem_span (M := K) e (hTrBasis j).2)
        exact ⟨D, hD⟩
    exact h1.trans h2
  have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) := by
    rw [hAdjoinTop6, IntermediateField.topEquiv.trdeg_eq]; exact hRestriction6
  have placesTheta := S1.reverse_of_trdeg_le hDeltaBound5 hx hDeltaAux7.2.1 hxc.2.1 ht
  have SubstitutionInvariance := G.specialises_sub_constant hρ (placesTheta.trans WeightedMaximum) (-s)
  simpa only [map_neg, G.map_toAlgHom_self hρ, sub_neg_eq_add, sub_add_cancel] using SubstitutionInvariance

end ArithmeticResults.LogCotangent2
