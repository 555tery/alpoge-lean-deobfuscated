/- Reading edition
Combines monotonicity of size, smallness and lattice height predicates with explicit
power-of-two numeric estimates to show germs are locally realizable when no small
polynomial relation vanishes.
-/

import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds
import P.Vojta.E.EndpointWeightAndGermBasicsPart2

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial NumberField Module Matrix ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.HeightElimination
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open StatementData (ht)
open Fintype (card)

namespace AtlasAssemblyStatement

theorem poly_bound_of_bounded {σ : Type} {g X : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : Bounded2 g P) :
    Small2 X g P :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_left hX g)⟩

theorem bounded_mono43 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem univariate_coefficient_bound_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : UnivariateCoefficientBound g q)
    (hg : g ≤ g') : UnivariateCoefficientBound g' q :=
  ⟨h.1.trans hg, fun k => bounded_mono43 (h.2 k) hg⟩

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional2 e t) (he : e ≤ e') :
    Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono43 hb he, hz⟩

theorem scaledSize_mono {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g g' : ℕ} (h : 𝒮.Size2 ρ g) (hg : g ≤ g') : 𝒮.Size2 ρ g' :=
  ⟨h.1.trans hg, univariate_coefficient_bound_mono h.2.1 hg, univariate_coefficient_bound_mono h.2.2.1 hg,
    fun l => univariate_coefficient_bound_mono (h.2.2.2.1 l) hg, fun i => bounded_mono43 (h.2.2.2.2 i) hg⟩

theorem scaledSize_of_zero_relations {γ σ : Type} [Fintype γ] {s r : ℕ} {𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (h : 𝒮.Size2 0 g) (hρ : ∀ i, Bounded2 g (ρ i)) : 𝒮.Size2 ρ g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hρ⟩

theorem coeffL1Norm_rename_equiv {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (rename E P) = coeffNatAbsSum5 P := by
  classical
  unfold coeffNatAbsSum5
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem small_rename_equiv {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ} (h : Small2 X b P) :
    Small2 X b (rename E P) := by
  refine ⟨?_, (coeffL1Norm_rename_equiv E P).le.trans h.2⟩
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]
  exact h.1

theorem lattice_basis_coordinate_bound_mono {F ι : Type} [Field F] {s r : ℕ} {x : ι → F} {A : Matrix (Fin s) ι F}
    {ν : Matrix (Fin r) ι F} {q q' : F → Prop} (h : PivotRatioProperty x A ν q) (hq : ∀ t, q t → q' t) : PivotRatioProperty x A ν q' := by
  obtain ⟨B, hB, hWitness⟩ := h
  exact ⟨B, hB, fun b y hy l => hq _ (hWitness b y hy l)⟩

theorem latticeHeightControl_mono {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] {s : ℕ} {x : σ ⊕ ι → F}
    {V : Matrix σ (σ ⊕ ι) F} {A : Matrix (Fin s) (σ ⊕ ι) F} {Λ Λ' : ℝ} (h : HasBoundedTangentComplement x V A Λ) (hΛ : Λ ≤ Λ') :
    HasBoundedTangentComplement x V A Λ' := by
  obtain ⟨r, Γ, m, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, Γ, m, h1, h2, h3.trans hΛ, h4,
    fun w => lattice_basis_coordinate_bound_mono (h5 w) fun t ht => ht.trans (Real.exp_le_exp.2 hΛ)⟩

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem two_pow_add_two_le (n : ℕ) : 2 ^ n + 2 ≤ 2 ^ (n + 2) := by
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  have := Nat.one_le_two_pow (n := n)
  omega

theorem two_add_sq_le_two_pow (g : ℕ) : 2 + g ^ 2 ≤ 2 ^ (2 * g + 2) := by
  have h1 : g ^ 2 ≤ 2 ^ (2 * g) := by
    calc g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 2 ^ (2 * g) := by rw [← pow_mul, mul_comm]
  have h2 := Nat.one_le_two_pow (n := 2 * g)
  rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
  omega

theorem degree_constant_le_two_pow {n g Q S : ℕ} (hn : n ≤ Q) (hg : g ≤ Q) (hSizeLe26 : 8 * Q + 14 ≤ S) :
    3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) ≤ 2 ^ S := by
  calc 3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2))
      ≤ 2 ^ 2 * (2 ^ (n + 2)) ^ 5 * (2 ^ n * 2 ^ (2 * g + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (two_pow_add_two_le n) 5))
          (Nat.mul_le_mul le_rfl (two_add_sq_le_two_pow g))
    _ = 2 ^ (2 + (n + 2) * 5 + (n + (2 * g + 2))) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem real_degree_constant_le {n g Q S X : ℕ} (hX : 2 ≤ X) (hn : n ≤ Q) (hg : g ≤ Q) (hSizeLe26 : 8 * Q + 14 ≤ S) {γ : Type}
    [Fintype γ] (hγ : card γ ≤ g) (h : γ → ℝ) (hh : ∀ k, h k ≤ g * Real.log X) :
    3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k)) ≤ 2 ^ S * Real.log X := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log X :=
    (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hsum : ∑ k, h k ≤ g * (g * Real.log X) := by
    calc ∑ k, h k ≤ ∑ _k : γ, (g * Real.log X) := Finset.sum_le_sum fun k _ => hh k
      _ = card γ * (g * Real.log X) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * Real.log X) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by positivity)
  have h1 : 1 + ∑ k, h k ≤ ((2 + g ^ 2 : ℕ) : ℝ) * Real.log X := by push_cast; nlinarith
  have hEstimate20 : ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
    exact_mod_cast degree_constant_le_two_pow hn hg hSizeLe26
  calc 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (1 + ∑ k, h k))
      ≤ 3 * ((2 ^ n : ℕ) + 2 : ℝ) ^ 5 * ((2 ^ n : ℕ) * (((2 + g ^ 2 : ℕ) : ℝ) * Real.log X)) := by gcongr
    _ = ((3 * (2 ^ n + 2) ^ 5 * (2 ^ n * (2 + g ^ 2)) : ℕ) : ℝ) * Real.log X := by push_cast; ring
    _ ≤ ((2 ^ S : ℕ) : ℝ) * Real.log X := by gcongr
    _ = 2 ^ S * Real.log X := by push_cast; ring

theorem growth_iterates_le_size (hF : GrowthIterationProperties) (a L : ℕ) :
    (baseGrowth ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L + endpointCutWeight a 1 + 2 * endpointCutWeight a 2)) ≤
      size (L + endpointCutWeight a 1 + 3 * endpointCutWeight a 2) := by
  have h0 := (hF ((a + 1) ^ (a + 1))).2.1 (9 ^ 5) (size (L + endpointCutWeight a 1 + 2 * endpointCutWeight a 2))
  refine h0.trans ?_
  clear h0
  generalize hi : 9 ^ 5 = i
  have hi' : i = 59049 := by rw [← hi]; norm_num
  subst hi'
  generalize hM : L + endpointCutWeight a 1 + 2 * endpointCutWeight a 2 = M
  have hcBound3 : endpointCutWeight a 2 = 1000000 * ((a + 1) * (a + 1)) := by simp only [endpointCutWeight]; ring
  have hL2 : L + endpointCutWeight a 1 + 3 * endpointCutWeight a 2 = M + endpointCutWeight a 2 := by omega
  rw [hL2]
  generalize hb : a + 1 = b at hcBound3 ⊢
  generalize hB : b * b = B at hcBound3
  have hb1 : 1 ≤ b := by omega
  have hB1 : 1 ≤ B := by rw [← hB]; exact Nat.mul_pos hb1 hb1
  have hbSq : b ^ b ≤ 2 ^ B := by
    calc b ^ b ≤ (2 ^ b) ^ b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le b
      _ = 2 ^ B := by rw [← pow_mul, hB]
  have hCardLeM : B + 1 ≤ 2 ^ M := by
    have h4 : B + 1 ≤ M := by omega
    exact h4.trans (Nat.lt_two_pow_self (n := M)).le
  have hsize : b ^ b + 2 ≤ size M := by
    have h2 : 2 ^ B + 2 ≤ 2 ^ (B + 1) := by
      have h5 : 2 ^ 1 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB1
      rw [pow_succ]; rw [pow_one] at h5; omega
    exact (Nat.add_le_add_right hbSq 2).trans (h2.trans (Nat.pow_le_pow_right (by norm_num) hCardLeM))
  have hsum : b ^ b + size M + 2 ≤ 2 ^ 2 ^ (M + 1) := by
    have h3 : 2 ^ 2 ^ (M + 1) = size M * size M := by
      unfold size; rw [pow_succ, pow_mul, sq]
    rw [h3]
    have := two_le_size3 M
    nlinarith
  have hE : (b ^ b + 11) ^ (2 * 59049) ≤ 2 ^ ((B + 4) * (2 * 59049)) := by
    have h6 : b ^ b + 11 ≤ 2 ^ (B + 4) := by
      rw [pow_add, show (2 : ℕ) ^ 4 = 16 by norm_num]
      have := Nat.one_le_two_pow (n := B)
      omega
    exact (Nat.pow_le_pow_left h6 _).trans (by rw [← pow_mul])
  unfold size
  calc (b ^ b + 2 ^ 2 ^ M + 2) ^ (b ^ b + 11) ^ (2 * 59049)
      ≤ (2 ^ 2 ^ (M + 1)) ^ 2 ^ ((B + 4) * (2 * 59049)) :=
        (Nat.pow_le_pow_left hsum _).trans (Nat.pow_le_pow_right (by positivity) hE)
    _ = 2 ^ 2 ^ (M + 1 + (B + 4) * (2 * 59049)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ 2 ^ (M + endpointCutWeight a 2) := by
        refine Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) ?_)
        rw [hcBound3]
        omega

theorem endpoint_cut_weight_sum_le_and_one_le (a : ℕ) : endpointCutWeight a 1 + 3 * endpointCutWeight a 2 + endpointCutWeight a 3 + 2 ≤ endpointCutWeight a 4 ∧ 1 ≤ endpointCutWeight a 1 := by
  have h1 : 1000 ≤ endpointCutWeight a 1 := by simp only [endpointCutWeight, pow_one]; omega
  have hk : ∀ k, 1000 * endpointCutWeight a k ≤ endpointCutWeight a (k + 1) := fun k => by
    rw [endpointCutWeight_succ]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : 1000 * endpointCutWeight a 1 ≤ endpointCutWeight a 2 := hk 1
  have h3 : 1000 * endpointCutWeight a 2 ≤ endpointCutWeight a 3 := hk 2
  have h4 : 1000 * endpointCutWeight a 3 ≤ endpointCutWeight a 4 := hk 3
  omega

theorem locallyRealizable_of_no_small_relation {F σ : Type} [Field F] {r s : ℕ} (𝒢 : Germ F) (j : Fin s ≃ Fin 𝒢.s) (e : Fin s ↪ σ)
    (x : σ ⊕ Fin r → F) (ξ : σ ⊕ Fin r → 𝒢.K) (hEvalXi2 : 𝒢.z.val ∘ ξ = x) (hXi11 : ξ ∘ .inl ∘ e = 𝒢.T ∘ j) {X' B : ℕ}
    (hno : ¬ ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ Small2 X' (size B) H ∧ aeval (x ∘ .inl ∘ e) H = 0)
    {a Y L' k : ℕ} (hs : 𝒢.s ≤ a) (hStage9 : a ≤ L') (hY : 2 ≤ Y) (hYX : Y ≤ X') (hk : L' + endpointCutWeight a k ≤ B) :
    𝒢.Admissible4 a Y L' k := by
  refine ⟨hs, hStage9, hY, fun H hH hOff2 hRealization => hno ⟨rename j.symm H, ?_, ?_, ?_⟩⟩
  · exact fun h0 => hH (rename_injective _ j.symm.injective (by simpa using h0))
  · exact small_rename_equiv j.symm (small_mono10 (by omega) hYX (size_mono10 hk) hOff2)
  · have hFun : (x ∘ .inl ∘ e) ∘ j.symm = 𝒢.z.val ∘ 𝒢.T := by
      funext i
      have h1 := congrFun hXi11 (j.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      simp only [Function.comp_apply, ← hEvalXi2, h1]
    rw [aeval_rename, hFun]
    exact hRealization

end AtlasAssemblyStatement

open AtlasAssemblyStatement in
theorem atlas_assembly_main : AtlasAssemblyStatement := by
  intro hFoundation _ hReductionStep hDichotomy auxiliary_properties hRepr2 hRealization3 hDir hCoordinates
  intro F σ _ _ _ _ a X L r s e ρ P x V A hcard hStage9 hX hx hρ hT hA hProdLe hP S
  obtain ⟨hcFour, hc1⟩ := endpoint_cut_weight_sum_le_and_one_le a
  have hAnalytic : card σ + r ≤ a := by omega
  obtain ⟨𝒢, j, ξ, hU, hEvalXi2, hXi11, hXiSpan, hrows⟩ :=
    hReductionStep F σ a X L r s e ρ P x V A hAnalytic hStage9 hX hx (fun i => poly_bound_of_bounded hX (hρ i)) hT hA hProdLe hP
  by_cases hrel : ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ Small2 (X ^ 2 ^ S) S H ∧ aeval (x ∘ .inl ∘ e) H = 0
  · exact Or.inr (Or.inl hrel)
  have hse : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  have hss : 𝒢.s = s := by simpa using (Fintype.card_congr j).symm
  have hsa : 𝒢.s ≤ a := by omega
  have hSqLe : X ≤ X ^ 2 ^ S := Nat.le_self_pow (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos S)) X
  have hX' : 2 ≤ X ^ 2 ^ S := hX.trans hSqLe
  have ready : ∀ {Y L' k : ℕ}, a ≤ L' → 2 ≤ Y → Y ≤ X ^ 2 ^ S → L' + endpointCutWeight a k ≤ L + endpointCutWeight a 4 →
      𝒢.Admissible4 a Y L' k :=
    fun haLeProduct hY hYX hk => locallyRealizable_of_no_small_relation 𝒢 j e x ξ hEvalXi2 hXi11 hrel hsa haLeProduct hY hYX hk
  obtain ⟨L1, hLBound2⟩ : ∃ L1, L1 = L + endpointCutWeight a 1 := ⟨_, rfl⟩
  have hReadyThree : 𝒢.Admissible4 a X L 3 := ready hStage9 hX hSqLe (by omega)
  have hReadyTwo : 𝒢.Admissible4 a X L1 2 := ready (by omega) hX hSqLe (by omega)
  have hReadyPow : 𝒢.Admissible4 a (X ^ 2 ^ S) (L1 + 3 * endpointCutWeight a 2) 3 := ready (by omega) hX' le_rfl (by omega)
  have hStepLe2 : 𝒢.NonexceptionalSUnitValuationBound a X L1 ξ := by rw [hLBound2]; exact hU
  obtain ⟨γ, _, 𝒮, c, ϑ, hSizeAux5, hc, hComparisonStep, hgen, hvalid⟩ := hDichotomy F σ 𝒢 a X L1 s r e j ξ hReadyTwo hStepLe2 hXi11
  have hg2 : size (L1 + 2 * endpointCutWeight a 2) ≤ size (L1 + 3 * endpointCutWeight a 2) := size_mono10 (by omega)
  have hXRealPos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hLogXNonneg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hLogX3 : Real.log ((X ^ 2 ^ S : ℕ) : ℝ) = 2 ^ S * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hLogXLe : Real.log X ≤ Real.log ((X ^ 2 ^ S : ℕ) : ℝ) :=
    Real.log_le_log hXRealPos (by exact_mod_cast hSqLe)
  obtain ⟨hreg, hCoord, hFactor, hSpan⟩ := auxiliary_properties F γ σ 𝒢 a (X ^ 2 ^ S) (L1 + 3 * endpointCutWeight a 2) s r j ξ 𝒮 c ϑ hReadyPow
    (𝒢.nonexceptionalBound_mono le_rfl (by omega) hSqLe (by omega) hStepLe2) (scaledSize_mono hSizeAux5 hg2)
    (fun k => (hc k).trans (mul_le_mul (by exact_mod_cast hg2) hLogXLe hLogXNonneg (Nat.cast_nonneg _)))
    (𝒢.weightedSimplex_mono2 (by omega) hSqLe le_rfl hComparisonStep) hgen
  have ht' : (x ∘ .inl) ∘ e = 𝒢.z.val ∘ 𝒢.T ∘ j := by
    funext i
    rw [← hEvalXi2]
    exact congrArg 𝒢.z.val (congrFun hXi11 i)
  have hcx : 𝒮.coord2 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = x := hCoord.trans hEvalXi2
  have hgSpec : L ≤ L1 + 2 * endpointCutWeight a 2 := by omega
  have hfin : finrank ℚ F ≤ size (L1 + 2 * endpointCutWeight a 2) :=
    (by omega : finrank ℚ F ≤ L).trans ((le_size L).trans (size_mono10 hgSpec))
  have hPowBound8 : (card σ + r + 1) ^ (card σ + 1) ≤ (a + 1) ^ (a + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hRhoSize2 : 𝒮.Size2 ρ (size (L1 + 2 * endpointCutWeight a 2)) :=
    scaledSize_of_zero_relations hSizeAux5 fun i => bounded_mono43 (hρ i) (size_mono10 hgSpec)
  have hRegular9 : 𝒮.Regular2 (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) := by rw [ht']; exact hreg
  have hCoordEq4 : 𝒮.coord2 (algebraMap ℚ F ∘ c) ((x ∘ .inl) ∘ e) (𝒢.z.val ϑ) ∘ .inl = x ∘ .inl := by
    rw [ht', hcx]
  have hnLeQ2 : (baseGrowth ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * endpointCutWeight a 2)) ≤ size (L1 + 3 * endpointCutWeight a 2) := by
    rw [hLBound2]; exact growth_iterates_le_size hFoundation a L
  have hSizeLe26 : size (L1 + 3 * endpointCutWeight a 2) ≤ S := size_mono10 (by omega)
  rcases hRealization3 ((a + 1) ^ (a + 1)) F γ σ s r (size (L1 + 2 * endpointCutWeight a 2)) e 𝒮 ρ c (x ∘ .inl) (𝒢.z.val ϑ) hfin hPowBound8
    hRhoSize2 (hvalid ρ hXiSpan) hRegular9 hCoordEq4 with hex | hw
  · exact Or.inl (exceptional_mono hex (Nat.pow_le_pow_right (by norm_num) (hnLeQ2.trans hSizeLe26)))
  refine Or.inr (Or.inr ?_)
  generalize (baseGrowth ((a + 1) ^ (a + 1)))^[9 ^ 5] (size (L1 + 2 * endpointCutWeight a 2)) = n at hw hnLeQ2
  have hSum : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => ht_nonneg (c k)
  have h1 : (1 : ℝ) ≤ 2 ^ n * (1 + ∑ k, ht (c k)) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
  obtain ⟨z, hEvalZero5, hsome, hField⟩ := hDir γ σ s r _ 𝒮 ρ c _ h1 hw
  have hQ : 4 ≤ size (L1 + 3 * endpointCutWeight a 2) := by
    have := size_mono10 (show 1 ≤ L1 + 3 * endpointCutWeight a 2 by omega)
    simpa [size] using this
  have hQFourth : size (L1 + 3 * endpointCutWeight a 2) ^ 4 ≤ S := by
    have h4 : size (L1 + 3 * endpointCutWeight a 2) ^ 4 = size (L1 + 3 * endpointCutWeight a 2 + 2) := by
      generalize L1 + 3 * endpointCutWeight a 2 = M
      unfold size; rw [pow_add, ← pow_mul]; norm_num
    rw [h4]; exact size_mono10 (by omega)
  have hMulLe15 : 64 * size (L1 + 3 * endpointCutWeight a 2) ≤ size (L1 + 3 * endpointCutWeight a 2) ^ 4 := by
    calc 64 * size (L1 + 3 * endpointCutWeight a 2) = 4 ^ 3 * size (L1 + 3 * endpointCutWeight a 2) := by norm_num
      _ ≤ size (L1 + 3 * endpointCutWeight a 2) ^ 3 * size (L1 + 3 * endpointCutWeight a 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hQ 3)
      _ = size (L1 + 3 * endpointCutWeight a 2) ^ 4 := by ring
  have hLowerBound23 : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤ 2 ^ S * Real.log X := by
    have hLeS3 : 8 * size (L1 + 3 * endpointCutWeight a 2) + 14 ≤ S := by omega
    have hb := real_degree_constant_le hX hnLeQ2 hg2 hLeS3 hSizeAux5.1 (fun k => ht (c k)) hc
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb
  have hLambdaNonneg : 0 ≤ 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) :=
    mul_nonneg (by positivity) (by linarith)
  have hLambdaBound : 3 * (((2 ^ n : ℕ) : ℝ) + 2) ^ 5 * (2 ^ n * (1 + ∑ k, ht (c k))) ≤
      size (L1 + 3 * endpointCutWeight a 2) * Real.log ((X ^ 2 ^ S : ℕ) : ℝ) := by
    rw [hLogX3]
    have hQLower : (1 : ℝ) ≤ size (L1 + 3 * endpointCutWeight a 2) := by exact_mod_cast (by omega : 1 ≤ size (L1 + 3 * endpointCutWeight a 2))
    have hS0 : 0 ≤ (2 : ℝ) ^ S * Real.log X := mul_nonneg (pow_nonneg (by norm_num) _) hLogXNonneg
    calc _ ≤ (2 : ℝ) ^ S * Real.log X := hLowerBound23
      _ = 1 * ((2 : ℝ) ^ S * Real.log X) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hQLower hS0
  have hThetaSpan := hRepr2 𝒢.K γ σ s r 𝒮 c (𝒢.T ∘ j) ϑ ξ z hgen hsome
  have hMemSpan3 := hSpan z (fun b k => (hEvalZero5 b k).trans hLambdaBound) hThetaSpan
  have hC := hCoordinates F γ σ s r e 𝒮 ρ (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ)
    (fun b k => (z b k : F)) V A _ hLambdaNonneg (by rw [hcx]; exact hx) (by rw [hcx]; exact hT) hProdLe
    (fun i l => by rw [hFactor i l, hrows hReadyThree i, hcx, ← hEvalXi2]; rfl) hMemSpan3 (fun b => hField F _ _ hreg b)
  rw [hcx] at hC
  exact latticeHeightControl_mono hC hLowerBound23

end ArithmeticCore.V.AtlasAssembly
