/- Reading edition
Combines bounded integer point combinations with specialisation and stabilizer hypotheses
to deduce vanishing of weighted logarithmic derivative sums from subgroup membership.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem zariski_dominated_mono {S : ProductCompatibility} {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    {A B : Set (S.G.RationalPoint2 S.E)} (hAB : A ⊆ B) {δ : S.G.RationalPoint2 K} (h : S.zariskiDominated A δ) :
    S.zariskiDominated B δ :=
  fun q e hq h0 => h q e hq fun p hp => h0 p (hAB hp)

theorem log_deriv_sum_zero_of_sum_mem_subgroup (hUsesSteps : UsesStepsOfStabilizerClosure) {G : ℕ →
    ℕ} (hG : Good G) (hRpowLe : SpecialisationSizeBound G)
    (hMLe4 : BoundedIntegerPointCombination G) (S : ProductCompatibility) (g : ℕ) (θ : S.k) (hS :
        S.DataAndLawsOfSize g θ) {Ω : Type} [Field Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.SpecialisationSubgroupData g P o ξ T)
    {Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁]
    {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι) (modularRelationBound : ι → S.E) (m : ℕ)
    (hind : AlgebraicIndependent S.E fun t : T' => W t) (hsize : ∀ i, AlgOfSize2 m (fun t : T' => W t) (W i))
    (hspec : SpecializesPolynomialRelations S.E W modularRelationBound)
    (hActionAux : ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval W h ≠ 0 → aeval modularRelationBound h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) {N : ℕ} (hN : N ≤ m) (CoordinateFamily : Fin (N + 1) → S.G.RationalPoint2 Ω₁)
    (pt : Fin (N + 1) → S.G.RationalPoint2 S.E) (boxCoord : Fin (N + 1) → Fin (S.r + 1) → ι)
    (hPAux : ∀ i, (CoordinateFamily i).Has2 fun l => W (boxCoord i l)) (hPoint4 : ∀ i, (pt i).Has2 fun l =>
        modularRelationBound (boxCoord i l))
    (c : Fin (N + 1) → ℤ) (hc : ∀ i, (c i).natAbs ≤ m) (hCompact4 : ∑ i, c i • pt i ∈ Ψ.H)
    (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p) :
    ∑ i, (c i : Ω₁) * ∑ a, Ψ.lam b a • S.logDerivative D (CoordinateFamily i) a = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := S.E) W modularRelationBound hspec
  obtain ⟨J, hIndexJ, -⟩ := S.exists_coupling (K := Ω₁) (L := S.E)
    (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).range.val Subtype.val_injective φ
  have hPhiComp : ∀ q : MvPolynomial ι S.E, φ ((aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict q) =
      aeval modularRelationBound q := by
    intro q
    have h : φ.comp (aeval W : MvPolynomial ι S.E →ₐ[S.E] Ω₁).rangeRestrict = aeval modularRelationBound := by
      refine MvPolynomial.algHom_ext fun l => ?_
      rw [AlgHom.comp_apply, aeval_X, ← hφ l]
      congr 1
      exact Subtype.ext (by simp)
    exact AlgHom.congr_fun h q
  have hmem : ∀ i, (CoordinateFamily i, pt i) ∈ J := by
    intro i
    refine (hIndexJ _ _).2 ⟨fun l => ⟨W (boxCoord i l), X (boxCoord i l), aeval_X W _⟩, hPAux i, ?_⟩
    convert hPoint4 i using 2 with l
    exact hφ _
  set δ := ∑ i, c i • CoordinateFamily i with hδ
  set y := ∑ i, c i • pt i with hy
  have hErrorAux : (δ, y) ∈ J := by
    have e : (δ, y) = ∑ i, c i • (CoordinateFamily i, pt i) := Prod.ext (by simp [δ, Prod.fst_sum]) (by simp [y, Prod.snd_sum])
    rw [e]
    exact J.sum_mem fun i _ => J.zsmul_mem (hmem i) _
  obtain ⟨z, hZLtDelta, hzy⟩ := (hIndexJ δ y).1 hErrorAux
  choose q hq using fun l => (AlgHom.mem_range _).1 (z l).2
  have hDeltaW : δ.Has2 fun l => aeval W (q l) := by
    convert hZLtDelta using 2 with l
    exact hq l
  have hKey3 : y.Has2 fun l => aeval modularRelationBound (q l) := by
    convert hzy using 2 with l
    rw [← hPhiComp]
    congr 1
    exact Subtype.ext (by simp [hq])
  have hHalfBound : m ≤ 2 * m := by omega
  have hCountBound : Fintype.card T' + N ≤ 2 * m := by
    have : Fintype.card T' ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact Finset.card_le_univ T'
    omega
  obtain ⟨-, b₁, -, hDeltaAux19, hb₁⟩ := hMLe4 S (2 * m) θ (hS.mono (by omega)) Ω₁ T' (fun t : T' => W t) N CoordinateFamily
    (fun i l => W (boxCoord i l)) c hCountBound hind fun i =>
      ⟨hPAux i, (hc i).trans hHalfBound, fun l => (hsize (boxCoord i l)).mono hHalfBound⟩
  have hTwoM : 2 * m ≤ G^[1] m := hG.val_add_le (i := 0) (le_refl m) (le_refl m) |>.trans_eq' (by ring)
  have hg₁ : G (2 * m) ≤ G^[2] m := hG.growth_le_step hTwoM
  have hgg : G (G (2 * m)) ≤ G^[50] m := hG.up (hG.growth_le_step hg₁) (by norm_num)
  have hProductBound3 : 2 * m ≤ G (2 * m) := (hG.lowerTail _).le
  obtain ⟨o', b', T'', hAtomCount2⟩ := Ψ.size_sub_le
  have hr : S.r + 1 ≤ G (2 * m) := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1.trans (by omega)
  have hgen : ImportedGeneralCase (G (G (2 * m))) W T' modularRelationBound :=
    general_case_of_bounded_nonvanishing hspec hind fun h hb h0 =>
      hActionAux h ⟨hb.1.trans hgg, hb.2.trans (Nat.pow_le_pow_right two_pos hgg)⟩ h0
  have hyMemDiff : y ∈ S.specialisations (P - Ψ.Q) := by
    rw [Ψ.hHyp3]
    exact hCompact4
  have hDiffSpecialises : (P - Ψ.Q).Specialises2 S.E δ :=
    hRpowLe S (G (2 * m)) Ω Ω₁ (P - Ψ.Q) o' b' T'' hr (hAtomCount2.mono (by omega)) ι W T' modularRelationBound
        (hcard.trans (by omega)) hind
      hgen δ y q b₁ hDeltaW hKey3 hDeltaAux19 hb₁ hyMemDiff
  have hClosed4 : S.zariskiDominated (S.specialisationStabilizer P : Set (S.G.RationalPoint2 S.E)) δ := by
    have h := (S.locus_vanishing_iff_specialises _ _).2 hDiffSpecialises
    rw [Ψ.hHyp3] at h
    exact zariski_dominated_mono (fun x hx => Ψ.le hx) h
  obtain ⟨K₀, P₀, hAdjoinJTop, hP₀⟩ := S.exists_generating_model P
  have hloc : S.specialisations P = S.specialisations P₀ := by rw [← hP₀, S.locus_map_eq]
  have hstab : S.specialisationStabilizer P = S.specialisationStabilizer P₀ := by
    unfold ProductCompatibility.specialisationStabilizer
    rw [hloc]
  have haLe4 : S.UsesStepsOf P₀ δ := hUsesSteps S K₀ Ω₁ P₀ δ hAdjoinJTop (hstab ▸ hClosed4)
  have hsum := haLe4 (Ψ.lam b) (fun v hWitness => by
    have h1 := (S.exists_derivation_map_iff K₀.val P₀ v).2 hWitness
    rw [hP₀] at h1
    exact (Ψ.frame v).2 h1 b) D
  have hWitness : ∀ a, S.logDerivative D δ a = ∑ i, (c i : Ω₁) * S.logDerivative D (CoordinateFamily i) a := by
    intro a
    simp only [δ, ProductCompatibility.logDerivative, map_sum, map_zsmul, zsmul_eq_mul]
  rw [← hsum]
  simp only [hWitness, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [Algebra.smul_def]
  ring

end ArithmeticResults.LogCotangent2.FramePeriodReduction
