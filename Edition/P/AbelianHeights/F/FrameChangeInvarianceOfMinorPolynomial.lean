/- Reading edition
Proves coordinate evaluation is additive, relates tagged forms across frames modulo
regular differentials, and combines transport and minor invariance to show the frame
polynomial value changes only by Jacobian powers.
-/

module
public import P.AbelianHeights.D.DeterminantMinorAndFrameStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

variable {p g n n' : ℕ} {ι B S R K J L σ A : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] {𝒟 : DifferentialReductionData g n n' ι B S R K}

namespace DifferentialReductionData.FormData

variable (μ : 𝒟.FormData J L) (y : R →+* A)

private theorem weierstrassCoords_add (ω ω' : 𝒟.forms2) :
    μ.evalForm2 y (ω + ω') = μ.evalForm2 y ω + μ.evalForm2 y ω' := by
  ext l; simp [evalForm2]

private theorem evalForm_smul (t : R) (ω : 𝒟.forms2) : μ.evalForm2 y (t • ω) = y t • μ.evalForm2 y ω := by
  ext l; simp [evalForm2]

private theorem weierstrassCoords_sum {κ : Type} (s : Finset κ) (ω : κ → 𝒟.forms2) :
    μ.evalForm2 y (∑ i ∈ s, ω i) = ∑ i ∈ s, μ.evalForm2 y (ω i) := by
  ext l; simp [evalForm2]

end DifferentialReductionData.FormData

private theorem exists_regular_tag_relation [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (hLocalBound33 : JacobianDeltaCorrection) (hT : FrameTwistDecomposition) {f' : σ → B} {W' : B}
    (F' : JacobianCoordinates ℤ f' W') {δ : B → R} {weight7 : Fin g → 𝒟.forms2} {basePoint10 : σ → Fin g → 𝒟.forms2}
    (hδ : IsPDerivation p 𝒟.base 1 δ) (hF' : 𝒟.hasWittPair p F' δ weight7 basePoint10) {ε : R} {j : B → R}
    {coords7 : Fin g → 𝒟.forms2} (hj : IsPDerivation p 𝒟.base ε j) (hWittRel : 𝒟.FrobeniusFrameCondition p ε j coords7) (a : Fin g) :
    ∃ z : 𝒟.poleBoundedSubmodule2 n, 𝒟.base W' ^ p • coords7 a =
      ε • weight7 a + ∑ s, j (f' s) • basePoint10 s a + 𝒟.derivVector z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, hEval61⟩ := hLocalBound33 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.refl2 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.correctedDelta p 𝒟.base δ) (F'.partialFrobenius p 𝒟.base))
    (Option.elim · weight7 basePoint10) ε j coords7 (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) hWittRel.refl2
    (by simp [DifferentialReductionData.Morphism2.refl2, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [DifferentialReductionData.Morphism2.refl2, Fintype.sum_option] using
        hEval61 R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [DifferentialReductionData.Morphism2.push_refl] at hz
  simpa [DifferentialReductionData.Morphism2.refl2, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

theorem frame_change_invariance_holds : frameInvarianceAssembly := by
  intro hLocalBound33 hT hML hMI p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ _ 𝒟 μ f f' W W' F F' δ
    basePoint9 weight7 ϖ basePoint10 y η β γ hr hδ hF hF' hη
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero])
  obtain ⟨hb, hBound, -, -, hEval61⟩ := hLocalBound33 p B R σ f W F 𝒟.base δ hδ
  have hd := hEval61 A y 1 η hη
  have hdiag (t : A) (v : Fin g → L → A) :
      μ.formDeterminant y β γ (fun a => t • v a) = t ^ g * μ.formDeterminant y β γ v := by
    simpa [Matrix.diagonal_apply, ite_smul] using
      hML g n n' r ι B S R K J L A 𝒟 μ y β γ v (Matrix.diagonal fun _ => t)
  rw [DifferentialReductionData.FormData.eval_polynomial, DifferentialReductionData.FormData.eval_polynomial, pow_mul, pow_mul, ← hdiag,
    ← hdiag]
  refine hMI g n n' r ι B S R K J L A 𝒟 μ y β γ _ _ hr fun a => ?_
  obtain ⟨z₀, hz₀⟩ := exists_regular_tag_relation hLocalBound33 hT F' hδ hF' hb hF.1 a
  choose z hz using fun i => exists_regular_tag_relation hLocalBound33 hT F' hδ hF' (hBound i) (hF.2 i) a
  have hv₀ := congrArg (μ.evalForm2 y) hz₀
  have hCongr := fun i => congrArg (μ.evalForm2 y) (hz i)
  simp only [DifferentialReductionData.FormData.weierstrassCoords_add, DifferentialReductionData.FormData.evalForm_smul, DifferentialReductionData.FormData.weierstrassCoords_sum,
    map_pow, zero_smul, zero_add] at hv₀ hCongr
  have hsum : y (𝒟.base W) ^ p • ∑ s, η (f' s) • μ.evalForm2 y (basePoint10 s a) =
      ∑ s, y (F.correctedDelta p 𝒟.base δ (f' s)) • μ.evalForm2 y (basePoint10 s a) +
        ∑ i, η (f i) • ∑ s, y (F.partialFrobenius p 𝒟.base i (f' s)) • μ.evalForm2 y (basePoint10 s a) := by
    simp_rw [Finset.smul_sum, smul_smul, hd, one_mul, add_smul, Finset.sum_add_distrib,
      Finset.sum_smul]
    congr 1
    exact Finset.sum_comm
  have key : y (𝒟.base W') ^ p • (μ.evalForm2 y (basePoint9 a) + ∑ s, η (f s) • μ.evalForm2 y (ϖ s a)) -
      y (𝒟.base W) ^ p • (μ.evalForm2 y (weight7 a) + ∑ s, η (f' s) • μ.evalForm2 y (basePoint10 s a)) =
      μ.evalForm2 y (𝒟.derivVector z₀) + ∑ i, η (f i) • μ.evalForm2 y (𝒟.derivVector (z i)) := by
    rw [smul_add, smul_add, hsum, Finset.smul_sum, hv₀]
    simp_rw [smul_comm (y (𝒟.base W') ^ p) (η _), hCongr, smul_add, Finset.sum_add_distrib]
    abel
  rw [key]
  exact add_mem (Submodule.subset_span ⟨z₀, rfl⟩)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z i, rfl⟩))

end ArithmeticCore.AbelianHeights2.SlotRelation
