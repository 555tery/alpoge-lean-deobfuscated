/- Reading edition
Derives the negative local logarithm sum bound for values given by bounded integer
polynomials evaluated at a bounded tuple, and then for finite sets of bounded field
elements admitting suitable lifts through restrictions.
-/

module
public import P.Arithmetic.F.FilteredWittGluingCriterion
public import P.Arithmetic.S.SmallPreimageLiftingOfChartData
public import P.Arithmetic.S.ScaledHeightSizesAndPolynomialLifts
import P.Vojta.C.ComputableGrowthJumps

@[expose] public section

noncomputable section

open AuxiliaryTheory NumberField Module StatementData ArithmeticCore.V.Vojta
open ArithmeticCore.HeightElimination (onePlusLogAbsDiscriminant)

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {Γ : ℕ → ℕ} {F φ : Type} [Field F] [NumberField F] [Finite φ] {J : ℝ}

theorem negative_log_sum_lt_of_polynomial_eval (hΓ : IsWittGluingLogBound Γ) {ι : Type} [Finite ι] {x : ι → F} {i b : ℕ}
    (hd : finrank ℚ F ≤ Γ^[i] b) (hIndexJ : 1 ≤ J) (hι : Nat.card ι ≤ Γ^[i] b) (hφ : Nat.card φ ≤ Γ^[i] b)
    (h₀ : 0 ∈ Set.range x) {Z : φ → Set (MvPolynomial ι ℤ)} {β : φ → MvPolynomial ι ℤ}
    (hDataZ : ∀ f, ∀ r ∈ Z f, (mvPolynomialSizeStructure ι).size r ≤ Γ^[i] b ∧ MvPolynomial.aeval x r ∈ Set.range x ∧
      (scaledHeightSize F J).size (MvPolynomial.aeval x r) ≤ Γ^[i] b)
    (hβ : ∀ f, (mvPolynomialSizeStructure ι).size (β f) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ∈ Set.range x ∧
      (scaledHeightSize F J).size (MvPolynomial.aeval x (β f)) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ≠ 0)
    (hCommon3 : HasFilteredCommonMultiple (Γ^[i] b)
      (fun f => Ideal.Quotient.mk (Ideal.span (boundedRelations x (Γ^[i + 2] b))) '' Z f)
      fun f => Ideal.Quotient.mk (Ideal.span (boundedRelations x (Γ^[i + 2] b))) (β f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : onePlusLogAbsDiscriminant F ≤ J / (Γ^[i + 3] b : ℕ))
    (hw : ∀ l, ∀ r ∈ Z (w l), l (MvPolynomial.aeval x r) ≤ 1)
    (hu : ∀ v, ∀ r ∈ Z (u v), v (MvPolynomial.aeval x r) ≤ Real.exp (J / (Γ^[i + 3] b : ℕ))) :
    negativeLocalLogSum (fun f => MvPolynomial.aeval x (β f)) u w < J / (Γ^[i + 2] b : ℕ) := by
  classical
  have hG := hΓ.1
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype φ := Fintype.ofFinite φ
  set I := Ideal.span (boundedRelations x (Γ^[i + 2] b))
  have hX : ∀ l r, (mvPolynomialSizeStructure ι).size r ≤ Γ^[i] b → MvPolynomial.aeval x r = x l →
      Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r :=
    fun l r hr hrAux => (isStageIndex_quotient x (Γ^[i + 2] b)).eq hG (i := i + 1) ((size_variable_le_one l).trans hG.one_le_bound3)
      (hG.up hr (by omega)) (by simp [hrAux])
  have hInvSmul : ∀ l r, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r →
      x l = MvPolynomial.aeval x r := fun l r h => by
    have h' := aeval_eq_zero_of_mem_span2 x (Γ^[i + 2] b) _ (Ideal.Quotient.eq.1 h)
    rwa [map_sub, MvPolynomial.aeval_X, sub_eq_zero] at h'
  choose β' hβ' using fun f => (hβ f).2.1
  obtain ⟨o, ho⟩ := h₀
  let z : φ → ι → ι := fun f l =>
    if ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r then l else o
  have hz4 : ∀ f l, (∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r) → z f l = l :=
    fun f l h => by simp only [z, h, ↓reduceIte]
  have hz : ∀ f l, x (z f l) = 0 ∨ ∃ r ∈ Z f, x (z f l) = MvPolynomial.aeval x r := fun f l => by
    by_cases h : ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r
    · obtain ⟨r, hr, hlr⟩ := h
      exact Or.inr ⟨r, hr, by rw [hz4 f l ⟨r, hr, hlr⟩]; exact hInvSmul l r hlr⟩
    · exact Or.inl (by simp only [z, h, ↓reduceIte, ho])
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  have hHeight : ∀ y : F, (scaledHeightSize F J).size y ≤ Γ^[i] b → ht y ≤ ((Γ^[i + 2] b : ℕ) : ℝ) * J := fun y hy => by
    rw [scaled_height_size_le_iff, max_eq_right hIndexJ] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hG.iterate_growth_le_tower (by omega) le_rfl)) hJNonneg)
  have hs : Γ (Γ^[i + 2] b) = Γ^[i + 3] b := (Function.iterate_succ_apply' Γ (i + 2) b).symm
  have hpf : WittGluingCondition I z β' (Γ^[i + 2] b) := by
    refine HasFilteredCommonMultiple.witt_gluing_of_variable_cover (Z := fun f => Ideal.Quotient.mk I '' Z f) ?_ ?_
    · intro p _ hp x₀
      obtain ⟨Φ, hPhi, hΦ⟩ := hCommon3.mono (hG.iterate_growth_le_tower (by omega) le_rfl) p hp x₀
      exact ⟨Φ, hPhi, fun f => by dsimp only; rw [hX (β' f) (β f) (hβ f).1 (hβ' f).symm]; exact hΦ f⟩
    · rintro f _ ⟨r, hr, rfl⟩
      obtain ⟨l, hl⟩ := (hDataZ f r hr).2.1
      have hlr := hX l r (hDataZ f r hr).1 hl.symm
      exact ⟨l, by dsimp only; rw [hz4 f l ⟨r, hr, hlr⟩]; exact hlr⟩
  have key := hΓ.2 ι ι φ (boundedRelations x (Γ^[i + 2] b)) z β' (Γ^[i + 2] b)
    (lt_of_lt_of_le Nat.one_pos hG.one_le_bound3) (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hφ (by omega)) (fun q hq => hq.1) hpf F
    (hG.up hd (by omega)) J x u w (by rw [hs]; exact hD) (aeval_eq_zero_of_mem_span2 x _)
    (fun f l => (hz f l).elim (fun h => hHeight _ (by rw [h]; simp))
      fun ⟨r, hr, h⟩ => hHeight _ (by rw [h]; exact (hDataZ f r hr).2.2))
    (fun f => hHeight _ (by rw [hβ' f]; exact (hβ f).2.2.1)) (fun f => by rw [hβ' f]; exact (hβ f).2.2.2)
    (fun l k => (hz (w l) k).elim (fun h => by rw [h]; simp) fun ⟨r, hr, h⟩ => by rw [h]; exact hw l r hr)
    (fun v k => (hz (u v) k).elim (fun h => by rw [h]; simpa using (Real.exp_pos _).le)
      fun ⟨r, hr, h⟩ => by rw [h, hs]; exact hu v r hr)
  have e : (fun f => MvPolynomial.aeval x (β f)) = fun f => x (β' f) := funext fun f => (hβ' f).symm
  rw [e]
  exact key

theorem negative_log_sum_lt_of_liftable (hΓ : IsWittGluingLogBound Γ) {i b : ℕ} (hb : 0 < b) (hd : finrank ℚ F ≤ Γ^[i] b)
    (hIndexJ : 1 ≤ J) (hφ : Nat.card φ ≤ Γ^[i] b) {Z : φ → Set F} {β : φ → F} {W : Set F}
    (hW : W.encard ≤ (Γ^[i] b : ℕ)) (hcard : ∀ f, (Z f).encard ≤ (Γ^[i] b : ℕ))
    (hDataZ : ∀ f, ∀ z ∈ Z f, (scaledHeightSize F J).size z ≤ Γ^[i] b) (hβ : ∀ f, (scaledHeightSize F J).size (β f) ≤ Γ^[i] b)
    (hβ₀ : ∀ f, β f ≠ 0)
    (hlift : ∀ (R : Type) [CommRing R] (ν : RingSize2 R) (ρ : R →+* F), ν.HasSmallLifts ρ W →
      ∃ (Z₀ : φ → Set R) (β₀ : φ → R), (∀ f, ρ '' Z₀ f = Z f) ∧ (∀ f, ρ (β₀ f) = β f) ∧
        (∀ f, ∀ r ∈ Z₀ f, ν.size r ≤ Γ^[i] b) ∧ (∀ f, ν.size (β₀ f) ≤ Γ^[i] b) ∧
        ∀ (A : Type) [CommRing A] (π : R →+* A), BoundedKernelInclusion ν (Γ^[i] b) π ρ →
          HasFilteredCommonMultiple (Γ^[i] b) (fun f => π '' Z₀ f) fun f => π (β₀ f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : onePlusLogAbsDiscriminant F ≤ J / jump2 Γ b) (hi : i ≤ 1000)
    (hw : ∀ l, ∀ z ∈ Z (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ Z (u v), v z ≤ Real.exp (J / jump2 Γ b)) :
    negativeLocalLogSum β u w < J / b := by
  classical
  have hG := hΓ.1
  let L : Set F := insert 0 (W ∪ (⋃ f, Z f) ∪ Set.range β)
  have hL : L.encard ≤ (Γ^[i + 4] b : ℕ) :=
    hG.encard_insert_le_iterate 0 (hG.encard_union_le_iterate (hG.encard_union_le_iterate (hG.encard_le_iterate_mono hW (by omega))
      (hG.encard_i_union_le_iterate hφ hcard)) (hG.encard_le_iterate_mono (hG.encard_range_le_iterate hφ β) (by omega)))
  have : Finite L := (Set.finite_of_encard_le_coe hL).to_subtype
  have hCardProd2 : Nat.card L ≤ Γ^[i + 4] b := by
    rw [Nat.card_coe_set_eq]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 hL).2
  have hW8 : ∀ z ∈ W, z ∈ L := fun z hz => by simp [L, hz]
  have hZLoc : ∀ f, ∀ z ∈ Z f, z ∈ L := fun f z hz => by
    simp only [L, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion]
    exact Or.inr (Or.inl (Or.inr ⟨f, hz⟩))
  have hBetaAux7 : ∀ f, β f ∈ L := fun f => by simp [L]
  have hreach : (mvPolynomialSizeStructure L).HasSmallLifts
      (MvPolynomial.aeval (Subtype.val : L → F) : MvPolynomial L ℤ →ₐ[ℤ] F).toRingHom W :=
    fun z hz => ⟨MvPolynomial.X ⟨z, hW8 z hz⟩, size_variable_le_one _, by simp⟩
  obtain ⟨Z₀, β₀, hBoundZ, hBetaLift, hSizeBound19, hBetaAux19, hCommon3⟩ := hlift (MvPolynomial L ℤ) (mvPolynomialSizeStructure L) _ hreach
  have hmem : ∀ f, ∀ r ∈ Z₀ f, MvPolynomial.aeval (Subtype.val : L → F) r ∈ Z f := fun f r hr => by
    rw [← hBoundZ f]
    exact Set.mem_image_of_mem _ hr
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  have hJump : Γ^[i + 7] b ≤ jump2 Γ b := hG.le_jump_of_billion_iterates (le_trans (by omega : i + 7 ≤ 1007) (by norm_num)) le_rfl
  have hpos : (0 : ℝ) < (Γ^[i + 7] b : ℕ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos hG.one_le_bound3)
  have hDivEq2 : J / (jump2 Γ b : ℕ) ≤ J / (Γ^[i + 7] b : ℕ) :=
    div_le_div_of_nonneg_left hJNonneg hpos (Nat.cast_le.2 hJump)
  have key := negative_log_sum_lt_of_polynomial_eval (i := i + 4) hΓ (x := (Subtype.val : L → F)) (Z := Z₀) (β := β₀)
    (hG.up hd (by omega)) hIndexJ hCardProd2 (hG.up hφ (by omega)) ⟨⟨0, Set.mem_insert _ _⟩, rfl⟩
    (fun f r hr => ⟨hG.up (hSizeBound19 f r hr) (by omega), ⟨⟨_, hZLoc f _ (hmem f r hr)⟩, rfl⟩,
      hG.up (hDataZ f _ (hmem f r hr)) (by omega)⟩)
    (fun f => by
      have e : MvPolynomial.aeval (Subtype.val : L → F) (β₀ f) = β f := hBetaLift f
      rw [e]
      exact ⟨hG.up (hBetaAux19 f) (by omega), ⟨⟨β f, hBetaAux7 f⟩, rfl⟩, hG.up (hβ f) (by omega), hβ₀ f⟩)
    ((hCommon3 _ (Ideal.Quotient.mk _) ((isStageIndex_quotient _ _).mono (hG.iterate_growth_le_tower (by omega) le_rfl))).mono
      (hG.iterate_growth_le_tower (by omega) le_rfl))
    u w (hD.trans hDivEq2) (fun l r hr => hw l _ (hmem _ r hr))
    fun v r hr => (hu v _ (hmem _ r hr)).trans (Real.exp_le_exp.2 hDivEq2)
  have e : (fun f => MvPolynomial.aeval (Subtype.val : L → F) (β₀ f)) = β := funext hBetaLift
  rw [e] at key
  exact key.trans_le (div_le_div_of_nonneg_left hJNonneg (Nat.cast_pos.2 hb) (Nat.cast_le.2 (hG.le_growth_iterate _ b)))

end ArithmeticCore.FrobeniusProjectiveFiltration
