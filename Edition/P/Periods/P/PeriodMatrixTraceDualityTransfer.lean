/- Reading edition
Studies period matrices with a complex structure, proving integer intertwiners exist for
compatible lattice maps and transferring trace duality and integral polarizations along
retracts and lattice coverings.
-/

import P.Periods.S.SymplecticPeriodNormalForm
import P.Periods.C.ComputableIdempotentBound
import P.Periods.P.PolarizationActionsAndCongruenceRigidity

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds
namespace Reduction24

open Matrix

section
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
    {j' : Matrix κ' κ' ℝ}
  {E : Matrix κ κ ℤ} {g h d k t : ℕ} {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}

omit [DecidableEq κ] in
theorem IsComplexStructure.mul_cast_injective (p : IsComplexStructure P j) {ι : Type} {X Y : Matrix κ ι ℤ}
    (e : P * X.map ((↑) : ℤ → ℂ) = P * Y.map ((↑) : ℤ → ℂ)) : X = Y :=
  Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.real_matrix_eq_of_mul_eq (by
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rwa [ofReal_map_intCast_matrix, ofReal_map_intCast_matrix]))

omit [DecidableEq κ'] in
theorem IsComplexStructure.exists_intertwining_matrix (p : IsComplexStructure P j) (p' : IsComplexStructure P' j')
    {T : Matrix (Fin h) (Fin g) ℂ}
    (hT : ∀ m : κ → ℤ, ∃ m' : κ' → ℤ, P' *ᵥ (fun i => (m' i : ℂ)) = T *ᵥ P *ᵥ fun i => (m i : ℂ)) :
    ∃ a : Matrix κ' κ ℤ, P' * a.map ((↑) : ℤ → ℂ) = T * P ∧
      a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) := by
  choose m hm using fun a => hT (Pi.single a 1)
  have he : P' * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * P := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  refine ⟨_, he, p'.real_matrix_eq_of_mul_eq ?_⟩
  rw [map_ofReal_mul5, map_ofReal_mul5, ofReal_map_intCast_matrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    he, p'.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

theorem IsPrincipalPolarization.hasTraceDuality (hE : IsPrincipalPolarization j E) (hκ : Fintype.card κ ≤ t)
    (hS : GeneratedBySmallTrace j E t) :
    HasTraceDuality j (ExplicitArithmeticBounds.factorialPowerFactorial (t * t)) := fun φ => by
  obtain ⟨F, adjoint, norm⟩ := hE.exists_adjoint_embedding2
  have homogeneousImage : F.GeneratedByShort (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀,
      (AddSubgroup.mem_map_iff_mem (f := (endomorphismRing j).subtype.toAddMonoidHom)
      Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_),
      rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans
      (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨χ, hχ⟩ :=
    homogeneousImage.exists_inner_eq_smul_functional2 (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) φ
  refine ⟨F.adjoint χ, fun a => ?_⟩
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, hE.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hE.detIsUnit])
  have symm : ((χ : Matrix κ κ ℤ) * (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E)).trace =
      ((a : Matrix κ κ ℤ) * (E⁻¹ * (χ : Matrix κ κ ℤ)ᵀ * E)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, inv,
      hE.alternating,
      mul_neg, neg_mul_neg, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have polar := norm_add_sq_real (F.embed a) (F.embed χ)
  rw [← map_add, norm, norm, norm, hχ] at polar
  simp only [rosatiTrace, Subring.coe_add, transpose_add, mul_add, add_mul, trace_add, symm] at polar
  rw [adjoint]
  refine Int.cast_injective (α := ℝ) ?_
  push_cast at polar ⊢
  linarith

private theorem HasTraceDuality.trace_duality_of_retract (H : HasTraceDuality j' d) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ}
    (AB : A * B = 1)
    (hA : A.map ((↑) : ℤ → ℝ) * j' = j * A.map ((↑) : ℤ → ℝ)) (hB : B.map ((↑) : ℤ →
      ℝ) * j = j' * B.map ((↑) : ℤ → ℝ)) :
    HasTraceDuality j d := fun φ => by
  have down : ∀ x : endomorphismRing j', A * x.1 * B ∈ endomorphismRing j := fun x => intertwines_self_iff_mem.1 <| by
    rw [IntertwinesComplex, map_intCast_mul7, map_intCast_mul7, Matrix.mul_assoc, hB, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ j',
      intertwines_self_iff_mem.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
    simp only [Matrix.mul_assoc]
  have up : ∀ x : endomorphismRing j, B * x.1 * A ∈ endomorphismRing j' := fun x => intertwines_self_iff_mem.1 <| by
    rw [IntertwinesComplex, map_intCast_mul7, map_intCast_mul7, Matrix.mul_assoc, hA, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ j,
      intertwines_self_iff_mem.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
    simp only [Matrix.mul_assoc]
  obtain ⟨b, hb⟩ := H (φ.comp (AddMonoidHom.mk' (fun x => ⟨_, down x⟩) fun x y =>
    Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])))
  refine ⟨⟨_, down b⟩, fun a => ?_⟩
  have e : (⟨_, down ⟨_, up a⟩⟩ : endomorphismRing j) = a := Subtype.ext <| by
    simp only [Matrix.mul_assoc, AB, Matrix.mul_one]
    rw [← Matrix.mul_assoc, AB, Matrix.one_mul]
  refine Eq.trans ?_ ((hb ⟨_, up a⟩).trans (congrArg (fun x => (d : ℤ) * φ x) e))
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm B]
  simp only [Matrix.mul_assoc]

private theorem IsPrincipalPolarization.isPolarizationForm_pullback {j' : Matrix κ κ ℝ} (hE : IsPrincipalPolarization j' E)
    {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0)
    (hDC2 : D * C = k • 1) (IsCurveDerivation : C * D = k • 1) (hC : C.map (↑) * j = j' * C.map (↑)) :
    IsPolarizationForm j (Cᵀ * E * C) (k * k) := by
  refine ⟨?_, ?_, D * E⁻¹ * Dᵀ, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hE.alternating, neg_mul, mul_neg,
      mul_assoc]
  · have inj : Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      have e' := congrArg (D.map ((↑) : ℤ → ℝ) *ᵥ ·) e
      have c : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
        (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
      simp only [mulVec_mulVec, ← map_intCast_mul7, hDC2, c, smul_mulVec, one_mulVec] at e'
      exact nsmul_right_injective k₀ e'
    have := hE.positive.conjTranspose_mul_mul_same inj
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← hC, transpose_mul,
      ← transpose_map,
      mul_assoc, mul_assoc, ← map_intCast_mul7, ← map_intCast_mul7, ← mul_assoc] at this
  · rw [mul_assoc Cᵀ, mul_assoc _ Dᵀ, ← mul_assoc Dᵀ, ← transpose_mul, IsCurveDerivation, transpose_smul,
      transpose_one, smul_one_mul,
      mul_smul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ hE.detIsUnit, hDC2, smul_smul]

theorem IsPeriodLatticeRetract2.hasTraceDuality {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    (f : IsPeriodLatticeRetract2 Λ Ω)
    (p : IsComplexStructure P j) (hLatticeMem4 : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, z = P *ᵥ fun i => (m i : ℂ)) {j'}
    (p' : IsComplexStructure (periodMatrix Ω) j') (H : HasTraceDuality j' d) : HasTraceDuality j d := by
  obtain ⟨-, N, Q, hNQ2, hQ, hN⟩ := f
  obtain ⟨A, hA, lA2⟩ := p'.exists_intertwining_matrix p (T := Q) fun m =>
    ((hLatticeMem4 _).1 (hQ _ (mem_periodLattice_iff3.2 ⟨m, rfl⟩))).imp fun _ => Eq.symm
  obtain ⟨B, hB, hBoundAux2⟩ :=
    p.exists_intertwining_matrix p' (T := N) fun m => mem_periodLattice_iff3.1 ((hN _).1 ((hLatticeMem4 _).2 ⟨m, rfl⟩))
  refine H.trace_duality_of_retract (p.mul_cast_injective ?_) lA2 hBoundAux2
  rw [map_intCast_mul7, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hNQ2,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul, Matrix.mul_one]

theorem IsIsogenousToPeriodLattice.exists_polarization {Λ : AddSubgroup (Fin g → ℂ)} (c : IsIsogenousToPeriodLattice Λ k)
    (k₀ : k ≠ 0)
    {P : Matrix (Fin g) (symplecticIndex g) ℂ} {j} (p : IsComplexStructure P j)
    (hLatticeMem4 : ∀ z, z ∈ Λ ↔ ∃ m : symplecticIndex g → ℤ, z = P *ᵥ fun i => (m i : ℂ)) :
      ∃ E, IsPolarizationForm j E (k * k) := by
  obtain ⟨Ω, N, hOmegaPos, N₀, h₁, h₂⟩ := c
  obtain ⟨j', p', pr⟩ := exists_principal_complexStructure hOmegaPos
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨C, hC, hDC⟩ := p.exists_intertwining_matrix p' (T := N⁻¹) fun m => mem_periodLattice_iff3.1 (h₁ _ ((hLatticeMem4 _).2
    ⟨m, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩))
  obtain ⟨D, hD, -⟩ := p'.exists_intertwining_matrix p (T := k • N) fun m =>
    ((hLatticeMem4 _).1 (h₂ _ (mem_periodLattice_iff3.2 ⟨m, rfl⟩))).imp fun _ e =>
      e.symm.trans (smul_mulVec _ _ _).symm
  have c : (k • (1 : Matrix (symplecticIndex g) (symplecticIndex g) ℤ)).map ((↑) : ℤ → ℂ) = k • 1 :=
    (map_nsmul (Int.castRingHom ℂ).mapMatrix k 1).trans (by rw [map_one])
  refine ⟨_, pr.isPolarizationForm_pullback (D := D) k₀ (p.mul_cast_injective ?_) (p'.mul_cast_injective ?_) hDC⟩
  · rw [map_intCast_mul7, ← Matrix.mul_assoc, hD, Matrix.mul_assoc, hC, c, Matrix.smul_mul,
      mul_nonsing_inv_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]
  · rw [map_intCast_mul7, ← Matrix.mul_assoc, hC, Matrix.mul_assoc, hD, c, Matrix.smul_mul,
      Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]

end

end Reduction24
