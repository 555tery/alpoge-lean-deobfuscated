/- Reading edition
Shows that determinant-preserving linear equivalences preserve orthogonality and
dimension, then combines common Laurent expansion bounds with group averaging to construct
symmetric matrix forms.
-/

module
public import P.AdditionalResults.M.MatrixFourierDualityOnImaginaryAxis
public import P.Consequences.R.RationalPrincipalPartRealizationPart2

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace LargeGaloisImages.hKPow
noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def detPreservingGroup : Subgroup (ModMatrix p ≃ₗ[ZMod p] ModMatrix p) where
  carrier := {κ | ∀ X, (κ X).det = X.det}
  mul_mem' := fun {a b} ha hb X => (ha (b X)).trans (hb X)
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha X => by
    have := ha (a.symm X)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm

instance : Fintype (detPreservingGroup p) :=
  haveI : Finite (ModMatrix p ≃ₗ[ZMod p] ModMatrix p) := Finite.of_injective _ DFunLike.coe_injective
  Fintype.ofFinite _

def mapSubspace (κ : detPreservingGroup p) (U : Sub p) : Sub p := U.map (κ.1 : ModMatrix p →ₗ[ZMod p] ModMatrix p)

theorem det_equiv_apply (κ : detPreservingGroup p) (X : ModMatrix p) : (κ.1 X).det = X.det := κ.2 X

theorem pairing_equiv_apply (κ : detPreservingGroup p) (X Y : ModMatrix p) : traceAdjugatePairing (κ.1 X) (κ.1 Y) =
    traceAdjugatePairing X Y := by
  rw [tracePairing_eq_det_add_sub, tracePairing_eq_det_add_sub, ← map_add, det_equiv_apply, det_equiv_apply, det_equiv_apply]

theorem equiv_mem_image_iff (κ : detPreservingGroup p) (U : Sub p) (X : ModMatrix p) : κ.1 X ∈ mapSubspace κ U ↔ X ∈ U := by
  simp [mapSubspace]

theorem equiv_ortho_image_iff (κ : detPreservingGroup p) (U : Sub p) (X : ModMatrix p) : OrthogonalToSubspace
    (mapSubspace κ U) (κ.1 X) ↔ OrthogonalToSubspace U X := by
  refine ⟨fun h Y hY => ?_, fun h Y hY => ?_⟩
  · rw [← pairing_equiv_apply κ]
    exact h _ ((equiv_mem_image_iff κ U Y).2 hY)
  · obtain ⟨Z, rfl⟩ := κ.1.surjective Y
    rw [pairing_equiv_apply]
    exact h _ ((equiv_mem_image_iff κ U Z).1 hY)

theorem finrank_equiv_image (κ : detPreservingGroup p) (U : Sub p) : finrank (ZMod p) (mapSubspace κ U) = finrank (ZMod p) U :=
  LinearEquiv.finrank_map_eq _ _

theorem mapSubspace_mul (κ σ : detPreservingGroup p) (U : Sub p) : mapSubspace (κ * σ) U = mapSubspace κ (mapSubspace σ U) := by
  ext X
  obtain ⟨Z, rfl⟩ := (κ * σ).1.surjective X
  rw [equiv_mem_image_iff]
  change _ ↔ κ.1 (σ.1 Z) ∈ _
  rw [equiv_mem_image_iff, equiv_mem_image_iff]

theorem sum_equiv_action_invariant {R : Type*} [AddCommMonoid R] (σ : detPreservingGroup p) (f : Sub p →
    ModMatrix p → R) (U : Sub p) (X : ModMatrix p) :
    ∑ κ : detPreservingGroup p, f (mapSubspace κ (mapSubspace σ U)) (κ.1 (σ.1 X)) = ∑ κ : detPreservingGroup p,
        f (mapSubspace κ U) (κ.1 X) := by
  rw [← Equiv.sum_comp (Equiv.mulRight σ) fun κ : detPreservingGroup p => f (mapSubspace κ U) (κ.1 X)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← mapSubspace_mul]
  rfl

theorem exists_detPreserving_of_injective (f : ModMatrix p →ₗ[ZMod p] ModMatrix p) (hinj : Function.Injective f)
    (hf : ∀ X, (f X).det = X.det) : ∃ σ : detPreservingGroup p, (∀ X, σ.1 X = f X) ∧ ∀ U, mapSubspace σ U = U.map f :=
  ⟨⟨LinearEquiv.ofInjectiveEndo f hinj, hf⟩, fun _ => rfl, fun _ => rfl⟩

theorem exists_mul_left_right_equiv {g h : ModMatrix p} (hgh : g.det * h.det = 1) :
    ∃ σ : detPreservingGroup p, (∀ X, σ.1 X = g * X * h) ∧ ∀ U, mapSubspace σ U = conjugateSubspace g h U := by
  have hg : IsUnit g := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ hgh)
  have hh : IsUnit h := (isUnit_iff_isUnit_det h).2 (IsUnit.of_mul_eq_one_right _ hgh)
  refine exists_detPreserving_of_injective (LinearMap.mulLeftRight (ZMod p) (g, h))
    (fun X Y e => hg.mul_left_cancel (hh.mul_right_cancel e)) fun X => ?_
  rw [LinearMap.mulLeftRight_apply, det_mul, det_mul]
  linear_combination X.det * hgh

theorem exists_adjugate_equiv : ∃ σ : detPreservingGroup p, ∀ X, σ.1 X = X.adjugate := by
  have hinv : Function.Involutive fun X : ModMatrix p => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  obtain ⟨σ, h, -⟩ := exists_detPreserving_of_injective (p := p) ⟨⟨fun X => X.adjugate, fun X Y => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]⟩, fun k X => by simp [adjugate_smul]⟩
    hinv.injective fun X => by simp [det_adjugate]
  exact ⟨σ, h⟩

theorem hasSum_shift_iff {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

theorem mono_order {F : ModMatrix p → ℍ → ℂ} {A M : ℕ} {c : ℤ → ModMatrix p → ℂ} (h : HasMatrixLaurentExpansion F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : HasMatrixLaurentExpansion F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, hLow4, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (hasSum_shift_iff (a := fun m => c m X) hq M hLow4).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (hasSum_shift_iff (a := fun m => c m X) hq A fun m => hM m X).1 h1

theorem exists_scaled_coefficient_form {i M : ℕ} {a b : ℕ → ℚ} (h0 : ∀ m, M < m → a m = 0 ∧ b m = 0)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, IsBoundedDenominatorMatrixForm F ∧ HasMatrixPrincipalPart F P ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det →
        P (m, X) = (if X ∈ U then a m else 0) + if OrthogonalToSubspace U X then b m else 0) :
    ∃ (d : ℕ) (F : Sub p → ModMatrix p → ℍ → ℂ) (z : Sub p → ℤ → ModMatrix p → ℤ), 0 < d ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → HasMatrixLaurentExpansion (F U) M (fun m X => z U m X / d) ∧
        (∀ X τ, F U X (ModularGroup.S • τ) = matrixFourierTransform (fun Y => F U Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if OrthogonalToSubspace U X then (b m : ℝ) else 0) := by
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  have : Fintype (Sub p) := Fintype.ofFinite _
  have h' : ∀ U : Sub p, ∃ (d : ℕ) (F : ModMatrix p → ℍ → ℂ) (z : ℤ → ModMatrix p → ℤ), 0 < d ∧
      (finrank (ZMod p) U = i → HasMatrixLaurentExpansion F M (fun m X => z m X / d) ∧
        (∀ X τ, F X (ModularGroup.S • τ) = matrixFourierTransform (fun Y => F Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if OrthogonalToSubspace U X then (b m : ℝ) else 0)) := fun U => by
    by_cases hU : finrank (ZMod p) U = i
    swap
    · exact ⟨1, 0, 0, one_pos, fun h => absurd h hU⟩
    obtain ⟨F, P, ⟨⟨-, hS⟩, A, d, c, hd, hc, hq⟩, ⟨A', c', hc', hGenCond⟩, hP⟩ := h U hU
    obtain rfl := hc.coeffs_unique hc'
    choose z hz using hq
    obtain rfl : c = fun m X => (z m X : ℂ) / d := by funext m X; exact hz m X
    refine ⟨d, F, z, hd, fun _ => ⟨mono_order hc fun m X hm => ?_, hS, fun m X hX => ?_⟩⟩
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
      by_cases hX : (n : ZMod p) = X.det
      · have := hGenCond n X
        rw [hP n X hX, (h0 n (by omega)).1, (h0 n (by omega)).2] at this
        simpa using this
      · exact (hc X).2.2 _ (by simpa using hX)
    · have h1 := hGenCond m X
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [hP m X hX, div_eq_iff hd', mul_comm] at h1
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast, h1]
      split_ifs <;> simp
  choose d F z hd hF using h'
  refine ⟨∏ U, d U, F, fun U m X => (∏ V ∈ Finset.univ.erase U, d V : ℕ) * z U m X,
    Finset.prod_pos fun U _ => hd U, fun U hU => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF U hU
  have hpos : 0 < ∏ V ∈ Finset.univ.erase U, d V := Finset.prod_pos fun V _ => hd V
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ U)]
  beta_reduce
  generalize ∏ V ∈ Finset.univ.erase U, d V = e at hpos ⊢
  refine ⟨?_, h2, fun m X hX => ?_⟩
  · convert h1 using 3 with m X
    push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast hpos.ne')
  · push_cast
    rw [h3 m X hX, mul_assoc]

theorem averaged_matrix_form_properties {i y M d : ℕ} {a b : ℕ → ℚ} (ha : a 0 = 1) (hb : b 0 = y / p ^ (4 - i))
    (hab : ∀ m, 0 < m → m ≤ M → (haMem2 y m / 2 ≤ a m ∧ a m ≤ 2 * haMem2 y m) ∧
      dualWeight p i y m / 2 ≤ b m ∧ b m ≤ 2 * dualWeight p i y m)
    {F : Sub p → ModMatrix p → ℍ → ℂ} {z : Sub p → ℤ → ModMatrix p → ℤ} (hd : 0 < d)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → HasMatrixLaurentExpansion (F U) M (fun m X => z U m X / d) ∧
      (∀ X τ, F U X (ModularGroup.S • τ) = matrixFourierTransform (fun Y => F U Y τ) X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
        d * ((if X ∈ U then (a m : ℝ) else 0) + if OrthogonalToSubspace U X then (b m : ℝ) else 0))
    {U : Sub p} (hU : finrank (ZMod p) U = i) :
    WeightedFourierData i y (2 * p * d * Fintype.card (detPreservingGroup p)) M
      (fun U m X => (2 * p : ℤ) * ∑ κ : detPreservingGroup p, z (mapSubspace κ U) m (κ.1 X))
      (fun U X τ => 2 * p * d * ∑ κ : detPreservingGroup p, F (mapSubspace κ U) (κ.1 X) τ) U := by
  have hκ := fun κ : detPreservingGroup p => h (mapSubspace κ U) ((finrank_equiv_image κ U).trans hU)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hZero : ∀ n : ℤ, (n : ℂ) / d = 0 → n = 0 := fun n hn => by simpa [hd.ne'] using hn
  have hVal2 : ∀ (m : ℕ) X, (m : ZMod p) = X.det →
      (((2 * p : ℤ) * ∑ κ : detPreservingGroup p, z (mapSubspace κ U) (-(m : ℤ)) (κ.1 X) : ℤ) : ℝ) =
        (2 * p * d * Fintype.card (detPreservingGroup p) : ℕ) *
          ((if X ∈ U then (a m : ℝ) else 0) + if OrthogonalToSubspace U X then (b m : ℝ) else 0) := fun m X hX => by
    push_cast
    rw [Finset.sum_congr rfl fun κ _ => (hκ κ).2.2 m (κ.1 X) (by rwa [det_equiv_apply])]
    simp only [equiv_mem_image_iff, equiv_ortho_image_iff, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX hXZero => ?_, fun m X hm hmM hX => ?_,
    fun g h hgh m X => ?_, fun U' hU' m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.2 τ).mul_left (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [← Finset.sum_mul, ← Finset.sum_div]
      field_simp
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ : detPreservingGroup p, F (mapSubspace κ U) (κ.1 X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (traceAdjugatePairing X Y) * F (mapSubspace κ U) (κ.1 Y) τ) := fun κ => by
      rw [(hκ κ).2.1, matrixFourierTransform, ← Equiv.sum_comp κ.1.toEquiv, Finset.mul_sum]
      simp only [LinearEquiv.coe_toEquiv, pairing_equiv_apply]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · rw [Finset.sum_eq_zero fun κ _ => hZero _ (((hκ κ).1 (κ.1 X)).2.1 m hm), mul_zero]
  · rw [Finset.sum_eq_zero fun κ _ => hZero _ (((hκ κ).1 (κ.1 X)).2.2 m (by rwa [det_equiv_apply])), mul_zero]
  · have := hVal2 0 X (by simp [hX])
    rw [Nat.cast_zero, neg_zero] at this
    rw [this, ha, hb]
    simp [wt]
  · rw [hVal2 m X hX]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hab m hm hmM
    generalize (2 * p * d * Fintype.card (detPreservingGroup p) : ℕ) = N
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have e : wt i y U X m = (if X ∈ U then haMem2 y m else 0) + if OrthogonalToSubspace U X then dualWeight p i y m else 0 := rfl
    rw [e, mul_div_assoc, mul_comm (2 : ℝ), mul_assoc]
    constructor <;> refine mul_le_mul_of_nonneg_left ?_ hN <;> split_ifs <;> linarith
  · obtain ⟨σ, h1, h2⟩ := exists_mul_left_right_equiv hgh
    rw [← h1, ← h2, sum_equiv_action_invariant σ fun V Y => z V m Y]
  · obtain ⟨σ, h1⟩ := exists_adjugate_equiv (p := p)
    obtain rfl : U' = mapSubspace σ U := by
      ext Y
      obtain ⟨Z, rfl⟩ := σ.1.surjective Y
      rw [equiv_mem_image_iff, h1, hU']
    rw [← h1, sum_equiv_action_invariant σ fun V Y => z V m Y]

end
end LargeGaloisImages.hKPow
