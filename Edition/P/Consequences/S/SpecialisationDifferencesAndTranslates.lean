/- Reading edition
Shows that two specialised points differ by an element of the given stabilizing subgroup
and that every corresponding translate satisfies the original homogeneous equations.
-/

module
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
open MvPolynomial Pointwise

theorem sub_mem_and_translates_on (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) {hasCubeInputSize preimage4 : S.G.RationalPoint2 Ω} {ξ η : Fin (S.r + 1) → Ω} (hPBound2 : hasCubeInputSize.Has2 ξ)
    (hQW : preimage4.Has2 η) (hXiMem : ∀ l, ξ l ∈ A) (hEtaAux2 : ∀ l, η l ∈ A) {H : AddSubgroup (S.G.RationalPoint2 S.E)}
    (hH : S.specialisations (hasCubeInputSize - preimage4) = H) (hstab : H ≤ S.specialisationStabilizer hasCubeInputSize) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous2 σ) (hSigmaOn : hasCubeInputSize.On2 σ) {P Q : S.G.RationalPoint2 S.E}
    (hP : P.Has2 fun l => φ ⟨ξ l, hXiMem l⟩) (hQ : Q.Has2 fun l => φ ⟨η l, hEtaAux2 l⟩) :
    P - Q ∈ H ∧ ∀ b ∈ H, (Q + b).On2 σ := by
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
  have hQJLe : (preimage4, Q) ∈ J := (hIndexJ _ _).2 ⟨fun l => ⟨η l, hEtaAux2 l⟩, hQW, hQ⟩
  obtain ⟨t, hDeltaT, htSpec4⟩ := (hIndexJ _ _).1 (J.sub_mem hPJ hQJLe)
  have hPQ : P - Q ∈ H := by
    have h : P - Q ∈ S.specialisations (hasCubeInputSize - preimage4) := hspec _ _ _ _ hDeltaT htSpec4 fun q hq => hEvalSpec8 t q hq
    rwa [hH] at h
  refine ⟨hPQ, fun b hb => ?_⟩
  have hPWitt : P ∈ S.specialisations hasCubeInputSize :=
    hspec _ _ _ _ hPBound2 hP fun q hq => hEvalSpec8 (fun l => ⟨ξ l, hXiMem l⟩) q hq
  have hc : b - (P - Q) ∈ H := H.sub_mem hb hPQ
  have hbs : (b - (P - Q)) +ᵥ S.specialisations hasCubeInputSize = S.specialisations hasCubeInputSize := AddAction.mem_stabilizer_iff.1 (hstab hc)
  have hQb : Q + b ∈ S.specialisations hasCubeInputSize := by
    have h : b - (P - Q) + P = Q + b := by abel
    rw [← hbs, ← h]
    exact Set.vadd_mem_vadd_set hPWitt
  intro i
  obtain ⟨e, he⟩ := hσ i
  have h := hQb (map (algebraMap S.k S.E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact hSigmaOn i)
  rwa [aeval_map_algebraMap] at h

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
