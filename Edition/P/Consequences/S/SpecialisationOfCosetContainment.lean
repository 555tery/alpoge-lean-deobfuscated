/- Reading edition
Transfers coset membership and polynomial vanishing through specialisation to show that
the specialised difference lies in the subgroup and the entire translated subgroup
satisfies the equations.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CosetListReduction
open MvPolynomial Pointwise

theorem specialise_coset_containment (S : ProductCompatibility) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {hasCubeInputSize : S.G.RationalPoint2 Ω} {ξ : Fin (S.r + 1) → Ω} (hPBound2 : hasCubeInputSize.Has2 ξ)
    {segmentOutputExists : S.G.RationalPoint2 C} {η : Fin (S.r + 1) → C} (hQCAux : segmentOutputExists.Has2 η) (hSpecializes : SpecializesPolynomialRelations C ξ η)
    {H : AddSubgroup (S.G.RationalPoint2 S.E)}
    (hH : S.specialisations (hasCubeInputSize - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) segmentOutputExists) = H)
    (hstab : H ≤ S.specialisationStabilizer hasCubeInputSize) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous2 σ)
    (hSigmaOn : hasCubeInputSize.On2 σ) (A : Subalgebra S.E Ω) (φ : A →ₐ[S.E] S.E) (hXiMem : ∀ l, ξ l ∈ A)
    (hEtaAux2 : ∀ l, algebraMap C Ω (η l) ∈ A) {P Q : S.G.RationalPoint2 S.E} (hP : P.Has2 fun l => φ ⟨ξ l, hXiMem l⟩)
    (hQ : Q.Has2 fun l => φ ⟨algebraMap C Ω (η l), hEtaAux2 l⟩) : P - Q ∈ H ∧ ∀ b ∈ H, (Q + b).On2 σ := by
  classical
  have hEvalSpec8 : ∀ (t : Fin (S.r + 1) → A) (q : MvPolynomial (Fin (S.r + 1)) S.E),
      aeval (fun l => (t l : Ω)) q = 0 → aeval (fun l => φ (t l)) q = 0 := by
    intro t q hq
    have h2 : A.val (aeval t q) = aeval (fun l => (t l : Ω)) q :=
      DFunLike.congr_fun (MvPolynomial.comp_aeval t A.val) q
    have h1 : aeval t q = 0 := Subtype.val_injective (by
      change A.val (aeval t q) = A.val 0
      rw [h2, hq, map_zero])
    have h3 : φ (aeval t q) = aeval (fun l => φ (t l)) q := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ) q
    rw [← h3, h1, map_zero]
  have hspec : ∀ {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] (X : S.G.RationalPoint2 K) (p : S.G.RationalPoint2 S.E)
      (t : Fin (S.r + 1) → K) (s : Fin (S.r + 1) → S.E), X.Has2 t → p.Has2 s →
      (∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval t q = 0 → aeval s q = 0) → X.Specialises2 S.E p := by
    intro K _ _ _ X p t s hX hp h q e hq h0
    have hSumLeHalf : Homogeneous2 (fun _ : Unit => q) := fun _ => ⟨e, hq⟩
    have h1 := (hX.isOn_iff_of_chart_coordinates hSumLeHalf).1 (fun _ => h0) ()
    exact (hp.isOn_iff_of_chart_coordinates hSumLeHalf).2 (fun _ => h q h1) ()
  obtain ⟨J, hIndexJ, -⟩ := S.exists_coupling A.val Subtype.val_injective φ
  have hPJ : (hasCubeInputSize, P) ∈ J := (hIndexJ _ _).2 ⟨fun l => ⟨ξ l, hXiMem l⟩, hPBound2, hP⟩
  have hQJLe : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) segmentOutputExists, Q) ∈ J :=
    (hIndexJ _ _).2 ⟨fun l => ⟨algebraMap C Ω (η l), hEtaAux2 l⟩, S.G.map_has_coords S.homogeneous _ hQCAux, hQ⟩
  obtain ⟨t, hDeltaT, htSpec4⟩ := (hIndexJ _ _).1 (J.sub_mem hPJ hQJLe)
  refine ⟨?_, fun b hb => ?_⟩
  · have h : P - Q ∈ S.specialisations (hasCubeInputSize - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) segmentOutputExists) :=
      hspec _ _ _ _ hDeltaT htSpec4 fun q hq => hEvalSpec8 t q hq
    rw [hH] at h
    exact h
  ·
    have hQSpec22 : Q ∈ S.specialisations hasCubeInputSize := by
      refine hspec _ _ _ _ hPBound2 hQ fun q hq => hEvalSpec8 (fun l => ⟨algebraMap C Ω (η l), hEtaAux2 l⟩) q ?_
      have h1 : aeval η (map (algebraMap S.E C) q) = 0 := hSpecializes _ (by rw [aeval_map_algebraMap]; exact hq)
      rw [aeval_map_algebraMap] at h1
      change aeval (algebraMap C Ω ∘ η) q = 0
      rw [aeval_algebraMap_apply, h1, map_zero]
    have hbs : b +ᵥ S.specialisations hasCubeInputSize = S.specialisations hasCubeInputSize := AddAction.mem_stabilizer_iff.1 (hstab hb)
    have hQb : Q + b ∈ S.specialisations hasCubeInputSize := by
      rw [← hbs, add_comm]
      exact Set.vadd_mem_vadd_set hQSpec22
    intro i
    obtain ⟨e, he⟩ := hσ i
    have h := hQb (map (algebraMap S.k S.E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact hSigmaOn i)
    rwa [aeval_map_algebraMap] at h

end ArithmeticResults.LogCotangent2.CosetListReduction
