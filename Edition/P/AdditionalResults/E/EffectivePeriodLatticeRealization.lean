/- Reading edition
Combines bounded idempotent factorizations, positive semidefinite alternating-form
constructions, and lattice retractions to obtain a period matrix realization with
computable factorial bounds.
-/

import P.Periods.I.IsogenyCorrespondenceStatements
import P.Periods.P.PolarizationsOnPeriodLatticeRetracts
import P.Periods.C.ComputableEndomorphismIdempotentBound

namespace Independence4

open RealInnerProductSpace Module Matrix

private theorem le_of_sq_le_mul {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b * a) : a ≤ b := by
  by_contra! c
  nlinarith

namespace AdjointEmbedding

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : AdjointEmbedding R V} {t : ℕ}
  [FiniteDimensional ℝ V]

theorem GeneratedByShort.exists_bounded_idempotent_adjoint_sum (h : F.GeneratedByShort t) (ht : finrank ℝ V ≤ t) {e : R} (he : e * e = e) :
    ∃ (r : ℕ) (x : Fin r → R) (w : R), r ≤ t ∧ (∀ k, x k * e = x k) ∧
      w * ∑ k, F.adjoint (x k) * x k = (finalCoordinateBound t).factorial • e := by
  let M : Submodule R R := LinearMap.eqLocus (LinearMap.toSpanSingleton R R e) LinearMap.id
  let u : M := ⟨e, he⟩
  have hu : ∀ m : M, (m : R) • u = m := fun m => Subtype.ext m.2
  obtain ⟨r, n, x, c, hr, n₀, hc, c1, c2⟩ := h.exists_bounded_coordinates2 ht M
  choose χ hχ using fun l => h.exists_inner_eq_smul_functional ht
    (((Pi.evalAddMonoidHom _ l).comp c).comp (LinearMap.toSpanSingleton R M u).toAddMonoidHom)
  replace hχ : ∀ l (m : M), ⟪F.embed m, F.embed (χ l)⟫ = factorialPowerFactorial t * c m l := fun l m =>
    (hχ l m).trans (congrArg (fun y => (factorialPowerFactorial t : ℝ) * c y l) (hu m))
  set s : M := ∑ k, F.adjoint (x k) • x k with hs
  have expand : ∀ a : R, a • s = ∑ k, (a * F.adjoint (x k)) • x k := fun a => by
    simp only [hs, Finset.smul_sum, mul_smul]
  have linear : ∀ z : Fin r → ℤ, c ((∑ l, z l • χ l) • s) = z ᵥ* of fun l => c (χ l • s) := fun z => by
    simp only [Finset.sum_smul, smul_assoc, map_sum, map_zsmul, vecMul_eq_sum]
    rfl
  have short : ∀ l k, ‖F.embed (χ l * F.adjoint (x k))‖ ≤ factorialPowerFactorial t * (approximationBound t * (t + 2) ^ t) :=
    fun l k => by
      refine le_of_sq_le_mul (by positivity) ?_
      rw [← real_inner_self_eq_norm_sq, ← F.inner_embed_mul_adjoint, mul_assoc (factorialPowerFactorial t : ℝ)]
      exact (hχ l (_ • x k)).trans_le (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (c2 _ k l)) (Nat.cast_nonneg _))
  obtain ⟨G, hG⟩ := exists_mul_eq_factorial_smul_one (G := of fun l => c (χ l • s))
    (X := approximationBound t * (t * (factorialPowerFactorial t * (approximationBound t * (t + 2) ^ t) * (t + 2) ^ t))) (t := t)
    (fun e => by
      obtain ⟨z, z₀, hz⟩ := exists_vecMul_eq_zero_iff.2 e
      have pair : ∀ m : M, ⟪F.embed m, F.embed (∑ l, z l • χ l)⟫ = factorialPowerFactorial t * (z ⬝ᵥ c m : ℤ) := fun m => by
        rw [map_sum, inner_sum, dotProduct, Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hχ, Int.cast_mul, mul_left_comm]
      have p := pair ((∑ l, z l • χ l) • s)
      rw [linear, hz, dotProduct_zero, Int.cast_zero, mul_zero, expand, Submodule.coe_sum, map_sum, sum_inner] at p
      simp only [Submodule.coe_smul, smul_eq_mul, F.inner_embed_mul_adjoint (_ * _)] at p
      refine z₀ (funext fun k => ?_)
      have q := pair (x k)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => real_inner_self_nonneg] at p
      rw [← one_mul (x k : R), F.inner_embed_mul_adjoint, inner_self_eq_zero.1 (p k (Finset.mem_univ k)), inner_zero_right, c1,
        dotProduct_single] at q
      simpa [factorialPowerFactorial, Nat.factorial_ne_zero, n₀] using q)
    (fun l k => by
      rw [← Int.cast_le (R := ℝ), of_apply, expand, map_sum, Finset.sum_apply]
      push_cast
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (c2 _ i k).trans (mul_le_mul_of_nonneg_left (short l i) (by positivity)))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)).trans_eq ?_
      ring)
    ((Fintype.card_fin r).trans_le hr)
  refine ⟨r, fun k => x k, ∑ l, (c u ᵥ* G) l • χ l, hr, fun k => (x k).2, ?_⟩
  have key : (∑ l, (c u ᵥ* G) l • χ l) • s = (finalCoordinateBound t).factorial • u := hc <| by
    rw [linear, vecMul_vecMul, hG, vecMul_smul, vecMul_one, map_nsmul, finalCoordinateBound]
  simpa only [hs, Submodule.coe_smul, Submodule.coe_sum, smul_eq_mul, AddSubmonoidClass.coe_nsmul]
    using congrArg Subtype.val key

end AdjointEmbedding

end Independence4

namespace PeriodLatticeRealization

open Matrix Independence4 Computable2

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {t k g : ℕ}

private theorem computable_bound3 : Computable finalCoordinateBound := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := tailComplementSum.pow (tailComplementSum.add .id (.const 2)) .id
  have hd : Computable factorialPowerFactorial :=
    tailComplementSum.factorial2 (tailComplementSum.mul (tailComplementSum.factorial2 .id) (tailComplementSum.pow (tailComplementSum.add (tailComplementSum.mul .id .id) (.const 1)) .id))
  have hi : Computable shortBasisBound := tailComplementSum.pow (tailComplementSum.add (tailComplementSum.mul (tailComplementSum.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable approximationBound := tailComplementSum.mul (tailComplementSum.mul (.const 2) hi) (tailComplementSum.factorial2 hi)
  exact tailComplementSum.mul (tailComplementSum.factorial2 .id)
    (tailComplementSum.pow (tailComplementSum.add (tailComplementSum.mul hc (tailComplementSum.mul .id (tailComplementSum.mul (tailComplementSum.mul hd (tailComplementSum.mul hc hρ)) hρ))) (.const 1)) .id)

private theorem le_combined_bound_factorial (t : ℕ) : t ≤ (finalCoordinateBound t).factorial :=
  ((Nat.self_le_factorial t).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans (Nat.self_le_factorial _)

theorem IsPrincipalPolarization.exists_bounded_idempotent_form_sum (hE : IsPrincipalPolarization j E) (hκ : Fintype.card κ ≤ t) (hS : GeneratedBySmallTrace j E t)
    (he : e ∈ endomorphismRing j) (hIdem4 : e * e = e) : ∃ r ≤ t * t, ∃ (x : Fin r → Matrix κ κ ℤ) (w : Matrix κ κ ℤ),
      (∀ i, x i ∈ endomorphismRing j) ∧ (∀ i, x i * e = x i) ∧
        w * ∑ i, (x i)ᵀ * E * x i = (finalCoordinateBound (t * t)).factorial • e := by
  obtain ⟨F, adjoint, norm⟩ := hE.exists_adjoint_embedding2
  have homogeneousImage : F.GeneratedByShort (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (endomorphismRing j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hr, hx, hw⟩ := homogeneousImage.exists_bounded_idempotent_adjoint_sum
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext hIdem4)
  refine ⟨r, hr, fun i => x i, w * E⁻¹, fun i => (x i).2, fun i => congrArg Subtype.val (hx i), ?_⟩
  rw [mul_assoc, Finset.mul_sum]
  simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, adjoint, mul_assoc]
    using congrArg Subtype.val hw

theorem IsPrincipalPolarization.posSemidef_sum_pullback_forms (hE : IsPrincipalPolarization j E) {r : ℕ} {x : Fin r → Matrix κ κ ℤ}
    (hx : ∀ i, x i ∈ endomorphismRing j) : (jᵀ * (∑ i, (x i)ᵀ * E * x i).map ((↑) : ℤ → ℝ)).PosSemidef := by
  change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
  rw [map_sum, Finset.mul_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  have c : j * _ = _ * j := hx i j rfl
  convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix (x i)) using 1
  rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← transpose_mul, c, transpose_mul]
  rfl

theorem IsComplexStructure.exists_linear_period_map {P : Matrix (Fin g) κ ℂ} (p : IsComplexStructure P j) (he : e ∈ endomorphismRing j) :
    ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P * e.map ((↑) : ℤ → ℂ) := by
  choose x hx using fun a : Fin g => p.2.2 (Pi.single a 1)
  obtain ⟨X, hX⟩ : ∃ X : Matrix κ (Fin g) ℝ, P * X.map ((↑) : ℝ → ℂ) = 1 := ⟨of fun i a => x a i, by
    ext b a
    have := congrFun (hx a) b
    simpa [mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, one_apply] using this⟩
  have split : (P.map Complex.re).map ((↑) : ℝ → ℂ) + Complex.I • (P.map Complex.im).map ((↑) : ℝ → ℂ) = P := by
    ext a b
    simp [mul_comm Complex.I]
  have key : ∀ Y : Matrix (Fin g) κ ℂ, Y * j.map ((↑) : ℝ → ℂ) = Complex.I • Y →
      Y * (X * P.map Complex.re + j * (X * P.map Complex.im)).map ((↑) : ℝ → ℂ) = Y * X.map ((↑) : ℝ → ℂ) * P := fun Y hY => by
    rw [Matrix.map_add _ Complex.ofReal_add, Matrix.mul_add, map_ofReal_mul5, map_ofReal_mul5, map_ofReal_mul5,
      ← Matrix.mul_assoc Y (j.map _), hY, Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
      ← Matrix.mul_add, split, Matrix.mul_assoc]
  have one : X * P.map Complex.re + j * (X * P.map Complex.im) = 1 := p.real_matrix_eq_of_mul_eq (by
    rw [key P p.1, hX, Matrix.one_mul, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one])
  have c : j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j := he j rfl
  refine ⟨P * e.map ((↑) : ℤ → ℂ) * X.map ((↑) : ℝ → ℂ), ?_⟩
  rw [← key, one, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]
  rw [← ofReal_map_intCast_matrix, Matrix.mul_assoc, ← map_ofReal_mul5, ← c, map_ofReal_mul5, ← Matrix.mul_assoc, p.1,
    Matrix.smul_mul]

theorem IsComplexStructure.exists_normalized_period_factorization {P : Matrix (Fin g) κ ℂ} (p : IsComplexStructure P j) (alt : Eᵀ = -E)
    (hPosSemidef2 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosSemidef) (k₀ : k ≠ 0) {S : Matrix κ κ ℤ} (hS : S * E = k • 1) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      Transcendence.K.CellAssignment Ω ∧ N.det ≠ 0 ∧ N * (periodMatrix Ω * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = k • 1 := by
  have scale : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ),
      (k • (1 : Matrix ι ι ℤ)).map ((↑) : ℤ → ℝ) *ᵥ x = k • x := fun x => by
    change (Int.castRingHom ℝ).mapMatrix _ *ᵥ x = _
    rw [map_nsmul, map_one, smul_mulVec, one_mulVec]
  obtain ⟨Ω, N, C, hPos22, hN, hP, hE⟩ := exists_polarized_period_normal_form p alt (posDef_of_semidef_of_integral_bound p.mul_self_eq_neg_one k₀ hPosSemidef2 fun x y hy =>
    ⟨S *ᵥ y, by rw [← intCast_matrix_mulVec, ← hy, mulVec_mulVec, ← map_intCast_mul5, hS, scale]⟩)
  refine ⟨Ω, N, C, S * (Cᵀ * -J (Fin g) ℤ), hPos22, hN, hP, hE, ?_⟩
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  obtain ⟨j', p', -⟩ := exists_polarized_complex_structure hPos22
  refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (Matrix.ext_iff_mulVec.2 fun m => ?_)
  obtain ⟨x, hx⟩ := p.2.2 (N *ᵥ periodMatrix Ω *ᵥ fun i => (m i : ℂ))
  have hx' : P *ᵥ (fun i => (x i : ℂ)) = N *ᵥ periodMatrix Ω *ᵥ fun i => (m i : ℂ) := hx
  rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, intCast_mulVec_ofReal] at hx'
  obtain rfl : C.map ((↑) : ℤ → ℝ) *ᵥ x = m := p'.2.1 (inj hx')
  change Matrix.map _ _ *ᵥ _ = Matrix.map _ _ *ᵥ _
  rw [scale, mulVec_mulVec, ← map_intCast_mul5, Matrix.mul_assoc C, Matrix.mul_assoc S, hE, hS, map_intCast_mul5,
    ← mulVec_mulVec, scale, mulVec_smul]

theorem exists_retract_period_basis {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (hLeftInv10 : Q * M = 1)
    (hQ : ∀ z ∈ periodLattice3 Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ periodLattice3 Ω) {j}
    (p : IsComplexStructure (periodMatrix Ω) j) : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin h ⊕ Fin h) ℤ)
      (B : Matrix (Fin h ⊕ Fin h) (Fin r) ℤ) (P : Matrix (Fin g) (Fin r) ℂ), B * A ∈ endomorphismRing j ∧ A * B = 1 ∧
        IsComplexStructure P (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) ∧
          M * P = periodMatrix Ω * B.map ((↑) : ℤ → ℂ) ∧ ∀ z, z ∈ Λ ↔ ∃ m : Fin r → ℤ, P *ᵥ ((↑) ∘ m) = z := by
  obtain ⟨e, hIdem4, he⟩ := p.exists_integral_lift_of_lattice_map (T := M * Q) fun z hz => by
    rw [← mulVec_mulVec]; exact (hM _).1 (hQ z hz)
  set P := periodMatrix Ω with hP
  have heAux9 : Q * P * e.map ((↑) : ℤ → ℂ) = Q * P := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLeftInv10, Matrix.one_mul]
  have idem : e * e = e := by
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.real_matrix_eq_of_mul_eq ?_)
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rw [ofReal_map_intCast_matrix, ofReal_map_intCast_matrix, map_intCast_mul5, ← Matrix.mul_assoc, he, Matrix.mul_assoc M,
      Matrix.mul_assoc M, heAux9]
  obtain ⟨r, A, B, mem_top_of_mem_bot, AB⟩ := exists_integral_idempotent_splitting idem
  have eB : e * B = B := by rw [← mem_top_of_mem_bot, Matrix.mul_assoc, AB, Matrix.mul_one]
  have hABLeftInv : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← map_intCast_mul5, AB, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  have remaining_condition : IsComplexStructure (Q * P * B.map ((↑) : ℤ → ℂ)) (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ → ℝ)) := by
    refine ⟨?_, fun x y hxy => ?_, fun z => ?_⟩
    · rw [map_ofReal_mul5, map_ofReal_mul5, ofReal_map_intCast_matrix, ofReal_map_intCast_matrix, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Q * P), ← map_intCast_mul5, mem_top_of_mem_bot, heAux9, Matrix.mul_assoc Q, p.1,
        Matrix.mul_smul, Matrix.smul_mul]
    · have key : ∀ x : Fin r → ℝ, M *ᵥ (Q * P * B.map ((↑) : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ)) =
          P *ᵥ fun i => ((B.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := fun x => by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← map_intCast_mul5, eB,
          ← mulVec_mulVec, intCast_mulVec_ofReal]
      have := congrArg (M *ᵥ ·) hxy
      simp only [key] at this
      rw [← hABLeftInv x, ← hABLeftInv y, p.2.1 this]
    · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
      refine ⟨A.map ((↑) : ℤ → ℝ) *ᵥ y, ?_⟩
      have hy' : P *ᵥ (fun i => (y i : ℂ)) = M *ᵥ z := hy
      change _ *ᵥ (fun i => ((A.map ((↑) : ℤ → ℝ) *ᵥ y) i : ℂ)) = z
      rw [← intCast_mulVec_ofReal, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← map_intCast_mul5, mem_top_of_mem_bot, heAux9,
        ← mulVec_mulVec, hy', mulVec_mulVec, hLeftInv10, one_mulVec]
  refine ⟨r, A, B, _, mem_top_of_mem_bot ▸ hIdem4, AB, remaining_condition, ?_, fun z => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← map_intCast_mul5, eB]
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := mem_periodLattice_iff5.1 ((hM z).1 hz)
      refine ⟨A *ᵥ m, ?_⟩
      rw [← intCast_matrix_mulVec, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← map_intCast_mul5, mem_top_of_mem_bot, heAux9,
        ← mulVec_mulVec]
      exact (congrArg (Q *ᵥ ·) hm).trans (by simp only [mulVec_mulVec, hLeftInv10, one_mulVec])
    · rintro ⟨m, rfl⟩
      rw [← mulVec_mulVec, ← mulVec_mulVec, intCast_matrix_mulVec]
      exact hQ _ (mem_periodLattice_iff5.2 ⟨_, rfl⟩)

theorem effective_period_lattice_realization : ComputableLatticeNormalization := by
  refine ⟨fun t => finalCoordinateBound (t * t), computable_bound3.comp (tailComplementSum.mul .id .id),
    fun g h t Λ W j ht ⟨hW, M, Q, hLeftInv10, hQ, hM⟩ p hS => ?_⟩
  obtain ⟨j', p', hE⟩ := exists_polarized_complex_structure hW
  obtain rfl : j = j' := p.real_matrix_eq_of_mul_eq (p.1.trans p'.1.symm)
  obtain ⟨n, A, B, P, hIdem4, AB, remaining_condition, hPrimeData, localShiftPoint⟩ := exists_retract_period_basis hLeftInv10 hQ hM p
  obtain ⟨r, hr, x, w, hx, phaseExponent, hw⟩ := hE.exists_bounded_idempotent_form_sum (by simpa [two_mul] using ht) hS hIdem4
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, AB, Matrix.one_mul])
  replace hr := hr.trans (le_combined_bound_factorial _)
  have hPosSemidef2 := hE.posSemidef_sum_pullback_forms hx
  have k₀ := (finalCoordinateBound (t * t)).factorial_ne_zero
  generalize (finalCoordinateBound (t * t)).factorial = k at hr hw k₀ ⊢
  obtain ⟨G, hG⟩ : ∃ G, ∑ i, (x i)ᵀ * -J (Fin h) ℤ * x i = G := ⟨_, rfl⟩
  have alt : Gᵀ = -G := by simp [← hG, transpose_sum, mul_assoc]
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← hG, Finset.mul_sum]
    simp only [← mul_assoc, ← transpose_mul, phaseExponent]
  rw [hG] at hw hPosSemidef2
  obtain ⟨Ω, N, C, D, hPos22, hN, hP, hC, IsCurveDerivation⟩ := remaining_condition.exists_normalized_period_factorization (E := Bᵀ * G * B) (S := A * w * Aᵀ)
    (by rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc])
    (by
      have := hPosSemidef2.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
      rw [conjTranspose_eq_transpose_of_trivial] at this
      rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A),
        ← map_intCast_mul5, AE, map_intCast_mul5, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]) k₀
    (by rw [Matrix.mul_assoc, AE, Matrix.mul_assoc, ← Matrix.mul_assoc w, hw, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, AB, Matrix.mul_one, AB])
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hN))
  have PD : P * D.map ((↑) : ℤ → ℂ) = k • (N * periodMatrix Ω) := by
    rw [← hP, Matrix.mul_assoc, Matrix.mul_assoc, ← map_intCast_mul5, IsCurveDerivation]
    change N * (_ * (Int.castRingHom ℂ).mapMatrix _) = _
    rw [map_nsmul, map_one, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  choose T hT using fun i => p.exists_linear_period_map (hx i)
  refine ⟨Ω, N, hPos22, hN, fun z hz => ?_, fun z hz => ?_, r, hr, fun i => k • (T i * M * N), fun i => x i * B * D,
    fun i => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (localShiftPoint _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, intCast_matrix_mulVec] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := mem_periodLattice_iff5.1 hz
    refine (localShiftPoint _).2 ⟨D *ᵥ m, ?_⟩
    rw [← intCast_matrix_mulVec, mulVec_mulVec, PD, mulVec_mulVec, smul_mulVec]
    rfl
  · rw [map_intCast_mul5, map_intCast_mul5, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hT, Matrix.mul_assoc (T i) _ (B.map _),
      ← hPrimeData, Matrix.mul_assoc (T i) _ (D.map _), Matrix.mul_assoc M, PD]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  · have sum : ∑ i, (x i * B * D)ᵀ * -J (Fin h) ℤ * (x i * B * D) = Dᵀ * (Bᵀ * G * B) * D := by
      simp only [← hG, Matrix.mul_sum, Matrix.sum_mul, transpose_mul, Matrix.mul_assoc]
    rw [← hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, IsCurveDerivation, transpose_smul,
      transpose_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, ← pow_two] at sum
    refine neg_injective ?_
    simpa only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, smul_neg] using sum

end PeriodLatticeRealization
