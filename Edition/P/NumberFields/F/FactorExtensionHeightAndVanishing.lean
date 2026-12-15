/- Reading edition
Combines Witt reindexing and relation estimates to descend vanishing, then bounds the
heights, degrees and logarithmic norms arising from adjoining factor variables.
-/

import P.NumberFields.F.FactorExtensionDataAndTransferLaws

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace IsStageIndex

theorem weight_at_most_mono29 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end IsStageIndex

theorem descend_factor_extension_vanishing (h₁ : NullSpaceMapCriterion) (h₂ : WeightReindexingBounds) (h₃ : RelationSpaceReindexing)
    (h₄ : FactorRelationPowerTransfer)
    (h₅ : WittCoordinateEvaluationReindexing) (h₆ : FrobeniusLiftReindexing) (h₇ : WittEvaluationReindexing2) : FactorExtensionVanishingDescent := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl : ι → ExtendedVariable ι s) with hψ
  have hkLe : k ≤ k' := by omega
  have hd : (weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k).map ψ.toLinearMap ≤
      weightAtMost p (fun _ : ExtendedVariable ι s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
    have := (h₂ p (PrimeCoordinates.PrimeFieldClosure p) ι (ExtendedVariable ι s) n Sum.inl 1 1 1 k zero_le_one
        (fun _ => by simp)).1
    simpa using this
  have hd' : (weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k).map ψ.toLinearMap ≤
      weightAtMost p (fun _ : ExtendedVariable ι s => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k' :=
    hd.trans (IsStageIndex.weight_at_most_mono29 p _ _ _ (by exact_mod_cast hkLe))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C)
      (wittVariables p (fun _ : ExtendedVariable ι s => n) (PrimeCoordinates.PrimeFieldClosure p))
      (extendedRelations4 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i)) := fun i =>
    h₇ p ι (ExtendedVariable ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (PrimeCoordinates.PrimeFieldClosure p) ι (ExtendedVariable ι s) κ (ExtendedRelation κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (wittVariables p (fun _ : ExtendedVariable ι s => n) (PrimeCoordinates.PrimeFieldClosure p))
        (extendedRelations4 ρ u m i))
    hkLe hr
  have hMapEq12 := h₁ p (PrimeCoordinates.PrimeFieldClosure p) ι (ExtendedVariable ι s) κ (ExtendedRelation κ s) Unit n k k' s ψ _ _ τ
      (extendedWeight2 τ) γ
    (fun j => γ j / 2) (fun j _ => wittFrobeniusSubstitution p _ _ (X (u j)) ^ g j)
    (fun j _ => wittFrobeniusSubstitution p _ _ (X (extendedStageVariable u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ wittNullSpace p n k' (extendedRelations4 ρ u m) (extendedStageVariable u s) g (extendedWeight2 τ)
        (fun j => γ j / 2) s :=
      hMapEq12 (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (PrimeCoordinates.PrimeFieldClosure p) ι (ExtendedVariable ι s) n Sum.inl τ (extendedWeight2 τ) (1 / 2) (γ j)
        (by norm_num)
      (fun l => by simp [extendedWeight2]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (wittFrobeniusSubstitution p _ _ (X (u j)) ^ g j) = wittFrobeniusSubstitution p (fun _ : ExtendedVariable ι s => n) (PrimeCoordinates.PrimeFieldClosure p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : extendedStageVariable u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [extendedStageVariable, hj]
    rw [hb]
    refine h₄ p (ExtendedVariable ι s) (ExtendedRelation κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩)
        (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [extendedRelations4]

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory MvPolynomial NumberField HeightElimination

private lemma affine_bound_le_quarter_double {x t J L : ℝ} (hIndexJ : 0 < J) (hL : L ≤ J / 4) (ht : t ≤ 1 / 4)
    (hx : x ≤ t * J + L) : x ≤ 1 / 4 * (2 * J) := by
  nlinarith

theorem extended_point_height_bounds : ExtendedPointHeightBounds := by
  intro F _ _ ι s J z u τ U V hIndexJ hμ hz hUV l
  rcases l with l | j | j
  · obtain ⟨h1, h2⟩ := hz l
    refine ⟨?_, ?_⟩
    · change logHouse (z l) ≤ τ l / 2 * (2 * J)
      linarith
    · change τ l / 2 ≤ 1 / 4
      linarith
  · refine ⟨?_, ?_⟩
    · change logHouse (U j) ≤ 1 / 4 * (2 * J)
      exact affine_bound_le_quarter_double hIndexJ hμ (hz (u j)).2
        ((hUV j).1.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl
  · refine ⟨?_, ?_⟩
    · change logHouse (V j) ≤ 1 / 4 * (2 * J)
      exact affine_bound_le_quarter_double hIndexJ hμ (hz (u j)).2
        ((hUV j).2.trans (by linarith [(hz (u j)).1]))
    · change (1 / 4 : ℝ) ≤ 1 / 4
      exact le_rfl

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open AuxiliaryTheory MvPolynomial NumberField HeightElimination

namespace SmallHeight2

variable {F : Type} [Field F] [NumberField F]

theorem logHouse_nonneg2 (x : 𝓞 F) : 0 ≤ logHouse x :=
  Real.log_nonneg (le_max_left _ _)

theorem log_house_zero : logHouse (0 : 𝓞 F) = 0 := by
  simp [logHouse, house]

theorem log_house_neg_one : logHouse (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [logHouse, h]

theorem coeff_rename_injective_or_zero {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem degree_height_bound_rename_inl {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (hIndexJ : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : hasDegreeAndHeightBound k Q J P) :
    hasDegreeAndHeightBound (extendedDegreeBound2 k) Q' (2 * J) (rename (Sum.inl : ι → ExtendedVariable ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold extendedDegreeBound2
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * logHouse x ≤ J → (Q' : ℝ) * logHouse x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * logHouse x ≤ Q * logHouse x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (logHouse_nonneg2 x)
      linarith
    rcases coeff_rename_injective_or_zero Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, log_house_zero]; linarith

theorem factor_relation_coeff_cases {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w)
    (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have hXMulXMonomial : (X y * X w : MvPolynomial σ (𝓞 F)) =
      monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, hXMulXMonomial, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end SmallHeight2

open SmallHeight2 in
theorem extended_relation_bounds : ExtendedRelationBounds2 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ hIndexJ hρ hm i
  rcases i with i | j
  · refine ⟨degree_height_bound_rename_inl hk hQ hIndexJ (ρ i) (hρ i).1, ?_⟩
    simp only [extendedRelations4, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [extendedRelations4, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold extendedDegreeBound2; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold extendedDegreeBound2; nlinarith
    · simp only [extendedRelations4, Sum.elim_inr]
      rcases factor_relation_coeff_cases (m j) (x := (Sum.inl (u j) : ExtendedVariable ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, log_house_neg_one]; linarith
      · rw [h, log_house_zero]; linarith
    · simp [extendedRelations4, extendedPoint4, (hm j).1]

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension
open NumberField

private theorem integer_log_height_mul_le8 (a b : ℤ) : ArithmeticCore.integerLogHeight (a * b) ≤ ArithmeticCore.integerLogHeight a + ArithmeticCore.integerLogHeight b := by
  unfold ArithmeticCore.integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem log_norm_mul_le {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    logNorm2 (x * y) ≤ logNorm2 x + logNorm2 y := by
  unfold logNorm2
  rw [map_mul, ← add_div]
  gcongr
  exact integer_log_height_mul_le8 _ _

private theorem log_norm_prod_le {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α]
    (t : Finset α)
    (f : α → 𝓞 F) : logNorm2 (∏ i ∈ t, f i) ≤ ∑ i ∈ t, logNorm2 (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [logNorm2, ArithmeticCore.integerLogHeight]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (log_norm_mul_le _ _).trans (add_le_add le_rfl ih)

private theorem extended_degree_bound_cast (k : ℕ) : (extendedDegreeBound2 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [extendedDegreeBound2]

theorem extended_stage_and_norm_bounds : ExtendedStageAndNormBounds := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk hIndexJ hL hImageMem hM hMHyp hm
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKPos : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, hProp⟩ := hImageMem j hj
    obtain ⟨-, hUSpec, hVSpec, -⟩ := hm ⟨j, hj⟩
    have hExtendedEq : extendedPoint4 z U V (extendedStageVariable u s j) = U ⟨j, hj⟩ := by simp [extendedStageVariable, hj, extendedPoint4]
    rw [hExtendedEq]
    refine ⟨?_, hUSpec, div_nonneg hγ zero_le_two, ?_⟩
    · unfold extendedDegreeBound2
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (logNorm2 (U ⟨j, hj⟩) / J) := by
        refine hProp.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (logNorm2 (U ⟨j, hj⟩) / (2 * J)) = g j * (logNorm2 (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [extended_degree_bound_cast, h3]
      linarith
  · have hsum : ∑ j, logNorm2 (m j) ≤ J := by
      calc ∑ j, logNorm2 (m j) ≤ ∑ _j : Fin s, Real.log (9 * balanceConstant F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * balanceConstant F ^ 2) := by simp
        _ ≤ J := by
          by_cases hLogNonneg58 : 0 ≤ Real.log (9 * balanceConstant F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) hLogNonneg58).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc logNorm2 (M * ∏ j, m j) ≤ logNorm2 M + ∑ j, logNorm2 (m j) :=
          (log_norm_mul_le _ _).trans (add_le_add le_rfl (log_norm_prod_le _ _))
      _ ≤ k * J + J := add_le_add hMHyp hsum
      _ ≤ (extendedDegreeBound2 k : ℝ) * (2 * J) := by
        rw [extended_degree_bound_cast]
        nlinarith [mul_nonneg (sub_nonneg.2 hOneLeK) hIndexJ.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 hOneLeK) (sub_nonneg.2 hOneLeK)) hIndexJ.le]

end ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

end

end
