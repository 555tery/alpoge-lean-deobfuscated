/- Reading edition
Shows that selected coordinates of a bounded pair form a transcendence basis and uses dual
derivations to remove a basis restriction from the period height estimate.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Vojta.L.LogJacobianChangeOfDerivations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData MvPolynomial Module

private theorem isTranscendenceBasis_of_pair_bounded {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (h : PairBounded2 g P T) : IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set s := Set.range (P.x ∘ T)
  have hx : ∀ b, IsAlgebraic (IntermediateField.adjoin ℚ s) (P.x b) := fun b => by
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_contra hb
    obtain ⟨H, hH, -, hHx⟩ := halg b
    have hi := ((hind.option_iff_transcendental (P.x b)).2 hb).restrictScalars
      (R := ℤ) (algebraMap ℤ ℚ).injective_int
    exact hH (hi.eq_zero_of_aeval_eq_zero H hHx)
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin ℚ s
  have htop : ∀ a : P.K, a ∈ IntermediateField.adjoin E (Set.range P.x) := by
    intro a
    have h : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        (IntermediateField.adjoin E (Set.range P.x)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨b, rfl⟩
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin E _ ⟨b, rfl⟩)
    rw [← IntermediateField.mem_restrictScalars ℚ]
    exact h (by rw [P.auxProof]; exact IntermediateField.mem_top)
  have hE : Algebra.IsAlgebraic E (IntermediateField.adjoin E (Set.range P.x)) :=
    (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic E P.K).2 fun _ ⟨b, hb⟩ => hb ▸ hx b
  exact ⟨fun a => IntermediateField.isAlgebraic_iff.1 (hE.isAlgebraic ⟨a, htop a⟩)⟩

private theorem exists_dual_derivation_basis3 (hDual : DualDerivationsExist) (hLimit4 : LogJacobianBounds.DerivationBasisExtensionality) {K : Type}
    [Field K] [CharZero K] {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ b : Basis (Fin n) K (Derivation ℚ K K), ∀ i j, b j (t i) = if i = j then 1 else 0 := by
  have ht' := (LogJacobianBounds.ChangeOfDerivations.isTranscendenceBasis_bot_iff_rat t).2 ht
  obtain ⟨D, -, hD⟩ := hDual K ⊥ n t ht'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    simpa [LogJacobianBounds.ChangeOfDerivations.sum_smul_derivation_apply, hD] using congrArg (fun d => d (t i)) hw
  refine ⟨Basis.mk hli fun d _ => ?_, fun i j => by simp [hD, eq_comm]⟩
  have hd : d - ∑ l, d (t l) • D l = 0 := by
    refine hLimit4 K ⊥ K (Fin n) t ht' _ (fun x hx => ?_) fun i => ?_
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ r
    · simp [hD]
  rw [sub_eq_zero.1 hd]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem log_jacobian_eq_of_change_basis2 (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K))
    (u : Fin P.n → P.K) :
    P.logJacobian2 u = { P with shiftDerivation := b }.logJacobian2 u * (b.toMatrix P.shiftDerivation).det := by
  rw [Pair.logJacobian2, Pair.logJacobian2, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_toMatrix_smul_self P.shiftDerivation j]
  rw [LogJacobianBounds.ChangeOfDerivations.sum_smul_derivation_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem period_height_of_dual_basis_bound : PeriodHeightOfDualBasisBound := by
  intro hDual hLimit4 G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hb⟩ := exists_dual_derivation_basis3 hDual hLimit4 (isTranscendenceBasis_of_pair_bounded hP)
  set c := (b.toMatrix P.shiftDerivation).det with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← b.det_apply]
    exact (b.isUnit_det P.shiftDerivation).ne_zero
  have hExp : ∀ t i, importedCharts.chartEval2 P (𝒞.chart2 t) (𝒞.s t) * (f i / c ^ m / P.x (𝒞.chart2 t) ^ k) =
      ∑ a, importedCharts.chartEval2 P (𝒞.chart2 t) (𝒞.c t i a) *
        ∏ l, ({ P with shiftDerivation := b } : Pair).logJacobian2 (𝒞.u t a l) := by
    intro t i
    have h := 𝒞.expand t i
    simp only [log_jacobian_eq_of_change_basis2 P b, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← hc, ← mul_assoc] at h
    rw [div_right_comm, ← mul_div_assoc, h, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => mul_div_cancel_right₀ _ (pow_ne_zero m hc0)
  let 𝒞' : importedCharts.PeriodRepresentation { P with shiftDerivation := b } m k fun i => f i / c ^ m := { 𝒞 with expand := hExp }
  have hq' : ∀ i, q * c ^ m * (f i / c ^ m) = aeval P.x (p i) := fun i => by
    rw [← hq i]
    field_simp
  exact hV g { P with shiftDerivation := b } T m k N _ 𝒞' p (q * c ^ m) hb hP h𝒞 hp hq' F y hy

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
