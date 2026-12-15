/- Reading edition
Shows that at any absolute value on a number field, a specialization admits a maximal
coordinate and a nonvanishing log Jacobian bounding each form value, up to a bounded
integer denominator.
-/

module
public import P.Arithmetic.V.ValuationRingIntegralityOfForms
public import P.Arithmetic.S.SpecializationPlaceEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.AbcCriteria

section Values
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

private theorem val_eq_phi_of_mem22 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [RationalPoint2.val, h]

private theorem val_mul_of_mem3 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_phi_of_mem22 z (z.A.mul_mem ha hc), val_eq_phi_of_mem22 z ha, val_eq_phi_of_mem22 z hc, ← map_mul]
  rfl

private theorem val_pow_of_mem2 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [val_eq_phi_of_mem22 z (z.A.pow_mem ha n), val_eq_phi_of_mem22 z ha, ← map_pow]
  rfl

private theorem val_zero3 : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem22 z z.A.zero_mem]
  exact map_zero z.φ

end Values

private theorem component_entropy_nonneg {F : Type} [Field F] (w : AbsoluteValue F ℝ) (S : ℕ) :
    0 ≤ archimedeanFactor2 w S := by
  unfold archimedeanFactor2
  split_ifs <;> positivity

variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem exists_max_coord_jacobian_bound (hG : Good G) (auxPolyBound : HeightTransfer2.ValuationToAbsoluteValueTransfer G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : IsGaussianWitness P m k u f) (hSystem10 : Sized2 P T g₁ m k u f)
    {F : Type} [Field F] [NumberField F] (z : RationalPoint2 P.K F) (hz : ContainsAlgebraicElementsOfSize (G g₁) (P.x ∘ T) z)
    (w : AbsoluteValue F ℝ) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.logJacobian2 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, ∃ N' : ℕ, 0 < N' ∧ N' ≤ G g₁ ∧
        w (N' : F) * w (z.val (f i)) ≤
          archimedeanFactor2 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.logJacobian2 (u ∘ I))) ^ m) := by
  classical
  have hgen : ∀ {c : P.K}, AlgOfSize2 g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    mem_of_alg_of_size z hG hz hc
  obtain ⟨b, hb⟩ := Finite.exists_max (fun b' : Fin (P.M + 1) => w (z.val (P.x b')))
  have hxb := val_inv_of_bounded z hG hz (hSystem10.coord b).1 (hSystem10.coord b).2 (P.x_ne b)
  have hValPos3 : 0 < w (z.val (P.x b)) := w.pos hxb.2
  let S := {I : Fin P.n → Fin t // P.logJacobian2 (u ∘ I) ≠ 0}
  have : Nonempty S := by
    obtain ⟨I, hI⟩ := exists_jacobian_ne_zero hF
    exact ⟨⟨I, hI⟩⟩
  obtain ⟨⟨I, hI0⟩, hI⟩ := Finite.exists_max (fun I' : S => w (z.val (P.logJacobian2 (u ∘ I'.1))))
  have hIndexJ := val_inv_of_bounded z hG hz (hSystem10.jac I I).1 (hSystem10.jac I I).2.1 hI0
  have hJPos : 0 < w (z.val (P.logJacobian2 (u ∘ I))) := w.pos hIndexJ.2
  refine ⟨b, I, hI0, hb, fun i => ?_⟩
  by_cases hfi : f i = 0
  · refine ⟨1, one_pos, le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g₁), ?_⟩
    rw [hfi, val_zero3, map_zero, mul_zero]
    exact mul_nonneg (component_entropy_nonneg w _) (by positivity)
  have hf := val_inv_of_bounded z hG hz (hSystem10.sec i).1 (hSystem10.sec i).2 hfi
  have hStrictPos2 : 0 < w (z.val (f i)) := w.pos hf.2
  let E : IndependentParameterField := coordinateParameterField P T hind
  let a : Fin (P.M + 1) ⊕ S → E.K :=
    Sum.elim (fun i' => P.x i' / P.x b) (fun I' => P.logJacobian2 (u ∘ I'.1) / P.logJacobian2 (u ∘ I))
  let c : Unit → E.K := fun _ => P.x b ^ k * P.logJacobian2 (u ∘ I) ^ m / f i
  let : Fintype S := Fintype.ofFinite S
  have hCardEq : Fintype.card S ≤ t ^ P.n := by
    refine (Fintype.card_le_of_injective (Subtype.val : S → (Fin P.n → Fin t))
      Subtype.val_injective).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hcard := hSystem10.card
  have hτ : Fintype.card E.τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have hfa2 : E.StructuralData g₁ a := by
    refine ⟨hτ, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (i' | I')
      exacts [hSystem10.ratio i' b, (hSystem10.jac I I'.1).2.2]
  have hfc : E.StructuralData g₁ c := by
    refine ⟨hτ, ?_, fun _ => hSystem10.quot I b i⟩
    rw [Fintype.card_unit]
    omega
  have hVal2 : ∀ O : ValuationSubring (AlgebraicClosure E.K),
      (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → (∀ l, algebraMap E.K _ (a l) ∈ O) →
      ∃ l, 1 ≤ O.valuation (algebraMap E.K _ (c l)) := by
    intro O hQ ha
    let valSub : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hQ3 : ∀ q : ℚ, (q : P.K) ∈ valSub := fun q =>
      ValuationSubring.mem_comap.2 (by convert hQ q using 1; exact map_ratCast _ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ valSub := fun i' => ValuationSubring.mem_comap.2 (ha (Sum.inl i'))
    have hI₀ : ∀ I' : Fin P.n → Fin t, P.logJacobian2 (u ∘ I') ≠ 0 →
        P.logJacobian2 (u ∘ I') / P.logJacobian2 (u ∘ I) ∈ valSub := fun I' h =>
      ValuationSubring.mem_comap.2 (ha (Sum.inr ⟨I', h⟩))
    have hmem := ValuationSubring.mem_comap.1 (normalized_form_mem_of_max_jacobian hF valSub hQ3 b hb₀ I hI0 hI₀ i)
    refine ⟨(), one_le_valuation_of_inv_mem2 O ?_ ?_⟩
    · refine (map_ne_zero_iff _ (algebraMap P.K (AlgebraicClosure P.K)).injective).2 ?_
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi
    · change (algebraMap P.K (AlgebraicClosure P.K)
        (P.x b ^ k * P.logJacobian2 (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact hmem
  have hKey2 : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | ⟨I', hI'⟩)
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, val_mul_of_mem3 z (hgen (hSystem10.coord i').1) (hgen (hSystem10.coord b).2), hxb.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one hValPos3).2 (hb i')
    · change w (z.val (P.logJacobian2 (u ∘ I') / P.logJacobian2 (u ∘ I))) ≤ 1
      rw [div_eq_mul_inv, val_mul_of_mem3 z (hgen (hSystem10.jac I' I').1) (hgen (hSystem10.jac I I).2.1), hIndexJ.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one hJPos).2 (hI ⟨I', hI'⟩)
  obtain ⟨N', hN'le, hNPrimeCardPos, l, hN'⟩ := auxPolyBound E g₁ _ Unit a c hfa2 hfc hVal2 F z w hz hKey2
  refine ⟨N', hNPrimeCardPos, hN'le, ?_⟩
  have hxA := hgen (hSystem10.coord b).1
  have hExists5 := hgen (hSystem10.jac I I).1
  have hN2 :
      w (N' : F) ≤ archimedeanFactor2 w (G g₁) * w (z.val (P.x b ^ k * P.logJacobian2 (u ∘ I) ^ m / f i)) := hN'
  have hc : z.val (P.x b ^ k * P.logJacobian2 (u ∘ I) ^ m / f i) =
      z.val (P.x b) ^ k * z.val (P.logJacobian2 (u ∘ I)) ^ m * (z.val (f i))⁻¹ := by
    rw [div_eq_mul_inv, val_mul_of_mem3 z (z.A.mul_mem (z.A.pow_mem hxA k) (z.A.pow_mem hExists5 m))
      (hgen (hSystem10.sec i).2), val_mul_of_mem3 z (z.A.pow_mem hxA k) (z.A.pow_mem hExists5 m),
      val_pow_of_mem2 z hxA, val_pow_of_mem2 z hExists5, hf.1]
  rw [hc, map_mul, map_mul, map_pow, map_pow, map_inv₀] at hN2
  calc w (N' : F) * w (z.val (f i))
      ≤ archimedeanFactor2 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.logJacobian2 (u ∘ I))) ^ m *
          (w (z.val (f i)))⁻¹) * w (z.val (f i)) := mul_le_mul_of_nonneg_right hN2 hStrictPos2.le
    _ = archimedeanFactor2 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.logJacobian2 (u ∘ I))) ^ m) := by
      field_simp

end ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
