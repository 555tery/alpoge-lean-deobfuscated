/- Reading edition
Proves an algebra adjoined over a subring with an inverted integer is smooth, given
generators of the relation ideal satisfying an explicit integral Jacobian-type identity
scaled by a divisor of N.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework
public import P.Arithmetic.T.TaylorExpansionModuloSquareIdeal

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.CoefficientMatrix
open MvPolynomial

variable {K ι κ μ ν : Type} [Field K] [CharZero K] [Finite ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem smooth_of_jacobian_relation (w : ι → K) (z : κ → K) (F : μ → MvPolynomial (κ ⊕ ι) ℤ)
    (h : ν → MvPolynomial ι ℤ) (N n₁ N₀ : ℕ) (hN : N ≠ 0) (hn₁ : n₁ ∣ N) (hN₀ : N₀ ∣ N)
    (hF : ∀ j, F j ∈ differenceChartEquations (Sum.elim z w))
    (hSaturate : ∀ Q ∈ differenceChartEquations (Sum.elim z w), ∃ a : ℕ, n₁ ^ a • Q ∈ Ideal.span (Set.range F))
    (hh : ∀ i, h i ∈ differenceChartEquations w) (e : κ → μ → MvPolynomial (κ ⊕ ι) ℤ) (c : μ → μ → μ → MvPolynomial (κ ⊕ ι) ℤ)
    (d : μ → ν → MvPolynomial (κ ⊕ ι) ℤ)
    (hRelation41 : ∀ j, N₀ • F j = ∑ t, pderiv (Sum.inl t) (F j) * ∑ k, e t k * F k +
      ∑ l, ∑ k, c j l k * (F l * F k) + ∑ i, d j i * rename Sum.inr (h i)) :
    Algebra.Smooth (adjoinWithInverse N w) (Algebra.adjoin (adjoinWithInverse N w) (Set.range z)) := by
  classical
  set A := adjoinWithInverse N w with hADef
  have hN3 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hInverse : (N : K)⁻¹ ∈ A := Subring.subset_closure (Set.mem_insert _ _)
  have hw : ∀ i, w i ∈ A := fun i => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  let wLift2 : ι → A := fun i => ⟨w i, hw i⟩
  have hNUnit2 : IsUnit (N : A) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(N : K)⁻¹, hInverse⟩, ?_⟩
    ext
    simp [hN3]
  have hunit : ∀ m : ℕ, m ∣ N → IsUnit (m : A) := fun m hm =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast hm) hNUnit2
  have hUnitDiv : ∀ m : ℕ, m ∣ N → IsUnit (m : MvPolynomial κ A) := fun m hm => by
    rw [← map_natCast (C : A →+* MvPolynomial κ A)]
    exact (hunit m hm).map _
  set B := Algebra.adjoin A (Set.range z) with hBDef
  let zGen : κ → B := fun t => ⟨z t, Algebra.subset_adjoin ⟨t, rfl⟩⟩
  let f : MvPolynomial κ A →ₐ[A] B := aeval zGen
  have hValEq17 : ∀ Q, ((f Q : B) : K) = aeval z Q := fun Q =>
    AlgHom.congr_fun (MvPolynomial.comp_aeval (f := zGen) B.val) Q
  set I := RingHom.ker f.toRingHom with hI3
  have hMemIdeal : ∀ Q, Q ∈ I ↔ aeval z Q = 0 := by
    intro Q
    rw [RingHom.mem_ker, ← hValEq17]
    exact ⟨fun h' => congrArg Subtype.val h', fun h' => Subtype.ext h'⟩
  let evalPowerSeries : MvPolynomial ι ℤ →+* A := eval₂Hom (Int.castRingHom A) wLift2
  have hMapEq6 : ∀ P, (evalPowerSeries P : K) = aeval w P := by
    intro P
    have : A.subtype.comp evalPowerSeries = (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [evalPowerSeries]
      · intro i; simp [evalPowerSeries, wLift2]
    exact RingHom.congr_fun this P
  let ψ : MvPolynomial (κ ⊕ ι) ℤ →+* MvPolynomial κ A :=
    eval₂Hom (C.comp (Int.castRingHom A)) (Sum.elim X fun i => C (wLift2 i))
  have hPsiX : ∀ s, ψ (X (Sum.inl s)) = X s := fun s => by simp [ψ]
  have hRenameInr : ∀ P, ψ (rename Sum.inr P) = C (evalPowerSeries P) := by
    intro P
    have : ψ.comp (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom = C.comp evalPowerSeries := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ, evalPowerSeries]
      · intro i; simp [ψ, evalPowerSeries]
    exact RingHom.congr_fun this P
  have hSumCoord : ∀ Q, aeval z (ψ Q) = aeval (Sum.elim z w) Q := by
    intro Q
    have : (aeval z : MvPolynomial κ A →ₐ[A] K).toRingHom.comp ψ =
        (aeval (Sum.elim z w) : MvPolynomial (κ ⊕ ι) ℤ →ₐ[ℤ] K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ]
      · intro i
        cases i with
        | inl s => simp [ψ]
        | inr i =>
          simp [ψ, wLift2]
          rfl
    exact RingHom.congr_fun this Q
  have hPderiv : ∀ t Q, ψ (pderiv (Sum.inl t) Q) = pderiv t (ψ Q) := fun t Q =>
    ArithmeticCore.HeightUnderFieldExtension.eval_partial_pderiv_comm (Int.castRingHom A) wLift2 t Q
  have hPsiZero : ∀ i, ψ (rename Sum.inr (h i)) = 0 := by
    intro i
    rw [hRenameInr]
    have : evalPowerSeries (h i) = 0 := Subtype.ext (by rw [hMapEq6]; exact hh i)
    rw [this, map_zero]
  have hFI : ∀ j, ψ (F j) ∈ I := fun j => (hMemIdeal _).mpr ((hSumCoord _).trans (hF j))
  have hEvalFamily : ∀ x ∈ adjoinWithInverse N w, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : K) ^ k * x = aeval w P := by
    intro x hx
    change x ∈ Subring.closure _ at hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · exact ⟨1, 1, by simp [hN3]⟩
      · exact ⟨0, X i, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, (N : MvPolynomial ι ℤ) ^ l * P + (N : MvPolynomial ι ℤ) ^ k * Q, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | neg x _ hx =>
      obtain ⟨k, P, hP⟩ := hx
      exact ⟨k, -P, by simp only [map_neg, ← hP]; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, P * Q, ?_⟩
      simp only [map_mul, ← hP, ← hQ]
      ring
  have hlift : ∀ Q : MvPolynomial κ A, ∃ (k : ℕ) (Q' : MvPolynomial (κ ⊕ ι) ℤ),
      (N : MvPolynomial κ A) ^ k * Q = ψ Q' := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨k, P, hP⟩ := hEvalFamily a a.2
      refine ⟨k, rename Sum.inr P, ?_⟩
      have ha : (N : A) ^ k * a = evalPowerSeries P := Subtype.ext (by simp [hMapEq6, ← hP])
      rw [hRenameInr, ← ha, map_mul, map_pow, map_natCast]
    | add p q hp hq =>
      obtain ⟨k, P, hP⟩ := hp
      obtain ⟨l, Q, hQ⟩ := hq
      refine ⟨k + l, (N : MvPolynomial (κ ⊕ ι) ℤ) ^ l * P + (N : MvPolynomial (κ ⊕ ι) ℤ) ^ k * Q, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | mul_X p s hp =>
      obtain ⟨k, P, hP⟩ := hp
      refine ⟨k, P * X (Sum.inl s), ?_⟩
      rw [map_mul, ← hP, hPsiX, mul_assoc]
  have hIdealLe2 : I ≤ Ideal.span (Set.range fun j => ψ (F j)) := by
    intro Q hQ
    obtain ⟨k, Q', hQ'⟩ := hlift Q
    have hrel : Q' ∈ differenceChartEquations (Sum.elim z w) := by
      refine RingHom.mem_ker.mpr ?_
      rw [← hSumCoord, ← hQ', map_mul, (hMemIdeal Q).mp hQ, mul_zero]
    obtain ⟨a, ha⟩ := hSaturate Q' hrel
    have h1 : ψ (n₁ ^ a • Q') ∈ Ideal.span (Set.range fun j => ψ (F j)) := by
      have := Ideal.mem_map_of_mem ψ ha
      rwa [Ideal.map_span, ← Set.range_comp] at this
    rw [nsmul_eq_mul, Nat.cast_pow, map_mul, map_pow, map_natCast, ← hQ', ← mul_assoc] at h1
    have hu : IsUnit ((n₁ : MvPolynomial κ A) ^ a * (N : MvPolynomial κ A) ^ k) :=
      ((hUnitDiv n₁ hn₁).pow a).mul ((hUnitDiv N dvd_rfl).pow k)
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp h1
  let u₀ : A := ↑(hunit N₀ hN₀).unit⁻¹
  have hAux4 : u₀ * (N₀ : A) = 1 := (hunit N₀ hN₀).val_inv_mul
  let U : κ → MvPolynomial κ A := fun t => C u₀ * ∑ k, ψ (e t k) * ψ (F k)
  have hUI : ∀ t, U t ∈ I := fun t =>
    Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hFI k))
  have hsq : ∀ j, ψ (F j) - ∑ t, pderiv t (ψ (F j)) * U t ∈ I ^ 2 := by
    intro j
    have hj := congrArg ψ (hRelation41 j)
    simp only [nsmul_eq_mul, map_mul, map_natCast, map_add, map_sum, hPsiZero, mul_zero,
      Finset.sum_const_zero, add_zero, hPderiv] at hj
    have hR : ∑ l, ∑ k, ψ (c j l k) * (ψ (F l) * ψ (F k)) ∈ I ^ 2 :=
      Ideal.sum_mem _ fun l _ => Ideal.sum_mem _ fun k _ =>
        Ideal.mul_mem_left _ _ (by rw [pow_two]; exact Ideal.mul_mem_mul (hFI l) (hFI k))
    have h1 : ∑ t, pderiv t (ψ (F j)) * U t =
        C u₀ * ∑ t, pderiv t (ψ (F j)) * ∑ k, ψ (e t k) * ψ (F k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by simp only [U]; ring
    have h2 : C u₀ * (N₀ : MvPolynomial κ A) = 1 := by
      rw [← map_natCast (C : A →+* MvPolynomial κ A), ← map_mul, hAux4, map_one]
    have h3 : ψ (F j) - ∑ t, pderiv t (ψ (F j)) * U t =
        C u₀ * ∑ l, ∑ k, ψ (c j l k) * (ψ (F l) * ψ (F k)) := by
      rw [h1]
      linear_combination (C u₀) * hj - ψ (F j) * h2
    rw [h3]
    exact Ideal.mul_mem_left _ _ hR
  have hUle : Ideal.span (Set.range U) ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr hUI)
  have hSqLe13 : Ideal.span (Set.range U) ^ 2 ≤ I ^ 2 := by
    rw [pow_two, pow_two]; exact Ideal.mul_mono hUle hUle
  have hIndexMap : ∀ j, aeval (fun t => X t - U t) (ψ (F j)) ∈ I ^ 2 := by
    intro j
    have := add_mem (hSqLe13 (ArithmeticCore.HeightUnderFieldExtension.aeval_sub_taylor_mem_span_sq U (ψ (F j)))) (hsq j)
    rwa [sub_add_cancel] at this
  let s₀ : MvPolynomial κ A →ₐ[A] MvPolynomial κ A ⧸ I ^ 2 :=
    (Ideal.Quotient.mkₐ A (I ^ 2)).comp (aeval fun t => X t - U t)
  have hKer : I ≤ RingHom.ker s₀ := by
    refine le_trans hIdealLe2 (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [s₀, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hIndexMap j
  have hFrameEstimate : Function.Surjective f := by
    rintro ⟨b, hb⟩
    have hb' : b ∈ (aeval z : MvPolynomial κ A →ₐ[A] K).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact hb
    obtain ⟨Q, hQ⟩ := hb'
    exact ⟨Q, Subtype.ext ((hValEq17 Q).trans hQ)⟩
  let eB : (MvPolynomial κ A ⧸ I) ≃ₐ[A] B :=
    (Ideal.quotientEquivAlgOfEq A (rfl : I = RingHom.ker f)).trans (Ideal.quotientKerAlgEquivOfSurjective hFrameEstimate)
  let g : B →ₐ[A] MvPolynomial κ A ⧸ I ^ 2 :=
    (Ideal.Quotient.liftₐ I s₀ fun Q hQ => RingHom.mem_ker.mp (hKer hQ)).comp (eB.symm : B →ₐ[A] MvPolynomial κ A ⧸ I)
  have hfU : ∀ t, f (X t - U t) = zGen t := by
    intro t
    have : f (U t) = 0 := RingHom.mem_ker.mp (hUI t)
    rw [map_sub, this, sub_zero]
    simp [f]
  have hg : f.kerSquareLift.comp g = AlgHom.id A B := by
    apply AlgHom.ext
    intro b
    obtain ⟨Q, rfl⟩ := hFrameEstimate b
    have he : eB.symm (f Q) = Ideal.Quotient.mk _ Q := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    have hUnitEval : g (f Q) = Ideal.Quotient.mk (I ^ 2) (aeval (fun t => X t - U t) Q) := by
      change Ideal.Quotient.liftₐ I s₀ (fun Q hQ => RingHom.mem_ker.mp (hKer hQ)) (eB.symm (f Q)) = _
      rw [he]
      rfl
    rw [AlgHom.comp_apply, hUnitEval, AlgHom.kerSquareLift_mk, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [hfU, AlgHom.id_apply]
    rfl
  have : IsNoetherianRing A := by
    let φ : MvPolynomial (Option ι) ℤ →+* A :=
      eval₂Hom (Int.castRingHom A) fun o => o.elim ⟨(N : K)⁻¹, hInverse⟩ wLift2
    refine isNoetherianRing_of_surjective _ _ φ ?_
    rintro ⟨y, hy⟩
    have hle : adjoinWithInverse N w ≤ (φ.range).map A.subtype := by
      refine (Subring.closure_le (t := (φ.range).map A.subtype)).mpr ?_
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨(N : K)⁻¹, hInverse⟩, ⟨X none, by simp [φ]⟩, rfl⟩
      · exact ⟨wLift2 i, ⟨X (some i), by simp [φ]⟩, rfl⟩
    obtain ⟨x, ⟨P, rfl⟩, hx⟩ := hle hy
    exact ⟨P, Subtype.ext hx⟩
  have hOff2 : Algebra.FormallySmooth A B := Algebra.FormallySmooth.of_split f g hg
  have hft : Algebra.FiniteType A B := Algebra.FiniteType.of_surjective f hFrameEstimate
  exact ⟨hOff2, Algebra.FinitePresentation.of_finiteType.mp hft⟩

end ArithmeticCore.Specialization12.CoefficientMatrix
