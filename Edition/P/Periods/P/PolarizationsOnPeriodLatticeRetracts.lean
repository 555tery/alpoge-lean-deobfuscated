/- Reading edition
Splits integral idempotents and lifts lattice endomorphisms to integral matrices to
transfer polarization bounds to retracts of period lattices.
-/

import P.Periods.P.PolarizedPeriodMatrixNormalForm
import Mathlib.Analysis.Complex.Cardinality

namespace PeriodLatticeRealization

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

theorem exists_integral_idempotent_splitting (he : e * e = e) :
    ∃ (r : ℕ) (A : Matrix (Fin r) κ ℤ) (B : Matrix κ (Fin r) ℤ), B * A = e ∧ A * B = 1 := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ κ) (LinearMap.range e.mulVecLin)
  let a : (κ → ℤ) →ₗ[ℤ] (Fin r → ℤ) := b.equivFun.toLinearMap ∘ₗ e.mulVecLin.rangeRestrict
  let c : (Fin r → ℤ) →ₗ[ℤ] (κ → ℤ) := (LinearMap.range e.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap
  refine ⟨r, LinearMap.toMatrix' a, LinearMap.toMatrix' c, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : c ∘ₗ a = Matrix.toLin' e := by
      refine LinearMap.ext fun x => ?_
      simp [a, c, Matrix.toLin'_apply]
    rw [this, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    have : e.mulVecLin.rangeRestrict (c x) = b.equivFun.symm x := by
      obtain ⟨y, hy⟩ := (b.equivFun.symm x).2
      refine Subtype.ext ?_
      change e *ᵥ (b.equivFun.symm x).1 = _
      rw [← hy, mulVecLin_apply, mulVec_mulVec, he]
    change b.equivFun (e.mulVecLin.rangeRestrict (c x)) = x
    rw [this, LinearEquiv.apply_symm_apply]

theorem mem_periodLattice_iff5 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ periodLattice3 Ω ↔ ∃ m : Fin g ⊕ Fin g → ℤ, periodMatrix Ω *ᵥ (fun i => (m i : ℂ)) = z := Iff.rfl

omit [DecidableEq κ] in
theorem IsComplexStructure.real_matrix_eq_of_mul_eq {P : Matrix (Fin g) κ ℂ} (p : IsComplexStructure P j) {ι : Type} {X Y : Matrix κ ι ℝ}
    (h : P * X.map ((↑) : ℝ → ℂ) = P * Y.map ((↑) : ℝ → ℂ)) : X = Y := by
  ext a b
  refine congrFun (p.2.1 (a₁ := fun i => X i b) (a₂ := fun i => Y i b) ?_) a
  funext c
  exact congrFun (congrFun h c) b

theorem IsComplexStructure.mul_self_eq_neg_one {P : Matrix (Fin g) κ ℂ} (p : IsComplexStructure P j) : j * j = -1 := by
  refine p.real_matrix_eq_of_mul_eq ?_
  have h1 : (j * j).map ((↑) : ℝ → ℂ) = j.map ((↑) : ℝ → ℂ) * j.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have h2 : (-1 : Matrix κ κ ℝ).map ((↑) : ℝ → ℂ) = -1 := by
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [h1, h2, ← Matrix.mul_assoc, p.1, Matrix.smul_mul, p.1, smul_smul]
  simp

theorem eq_one_of_sub_mem_countable {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g → ℂ)).Countable)
    {T : Matrix (Fin g) (Fin g) ℂ} (h : ∀ z, T *ᵥ z - z ∈ Λ) : T = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun z => ?_
  by_contra hz
  rw [one_mulVec, ← sub_eq_zero] at hz
  have inj : Function.Injective fun s : ℂ => s • (T *ᵥ z - z) := smul_left_injective ℂ hz
  have : (Set.univ : Set ℂ).Countable := by
    refine (c.preimage_of_injOn (f := fun s : ℂ => s • (T *ᵥ z - z)) inj.injOn).mono fun s _ => ?_
    have := h (s • z)
    rwa [mulVec_smul, ← smul_sub] at this
  exact not_countable_complex this

theorem mul_eq_one_of_sub_mem_countable {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g → ℂ)).Countable)
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (H : ∀ z, Q *ᵥ M *ᵥ z - z ∈ Λ) : Q * M = 1 :=
  eq_one_of_sub_mem_countable c fun z => mulVec_mulVec z Q M ▸ H z

section MatrixInverses

variable {α β γ : Type} [Fintype β]

theorem map_intCast_mul5 (R : Type) [Ring R] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
    (X * Y).map ((↑) : ℤ → R) = X.map ((↑) : ℤ → R) * Y.map ((↑) : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem map_ofReal_mul5 (X : Matrix α β ℝ) (Y : Matrix β γ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype β] in
theorem ofReal_map_intCast_matrix (X : Matrix α β ℤ) : (X.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = X.map (↑) := by
  ext; simp

theorem intCast_mulVec_ofReal (X : Matrix α β ℤ) (x : β → ℝ) :
    X.map ((↑) : ℤ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := by
  ext; simp [mulVec, dotProduct]

theorem intCast_matrix_mulVec (R : Type) [Ring R] (X : Matrix α β ℤ) (x : β → ℤ) :
    X.map ((↑) : ℤ → R) *ᵥ ((↑) ∘ x) = (↑) ∘ (X *ᵥ x) := by
  ext; simp [mulVec, dotProduct]

end MatrixInverses

theorem IsComplexStructure.exists_bounded_period_realization {P : Matrix (Fin g) κ ℂ} {Λ : AddSubgroup (Fin g → ℂ)} (p : IsComplexStructure P j)
    (alt : Eᵀ = -E) (pos : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) (localShiftPoint : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, P *ᵥ ((↑) ∘ m) = z)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    IsogenousToSiegelLattice Λ k := by
  obtain ⟨Ω, M, C, hOmegaPos, hM, hP, hE⟩ := exists_polarized_period_normal_form p alt pos
  have inj : Function.Injective M.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hM))
  refine ⟨Ω, M, hOmegaPos, hM, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨m, hm⟩ := (localShiftPoint _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, intCast_matrix_mulVec] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := mem_periodLattice_iff5.1 hz
    obtain ⟨x, hx⟩ := p.2.2 (M *ᵥ periodMatrix Ω *ᵥ fun i => (m i : ℂ))
    obtain ⟨j', p', -⟩ := exists_polarized_complex_structure hOmegaPos
    have hx' : P *ᵥ (fun i => (x i : ℂ)) = M *ᵥ periodMatrix Ω *ᵥ fun i => (m i : ℂ) := hx
    have hC : C.map ((↑) : ℤ → ℝ) *ᵥ x = (↑) ∘ m := by
      rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, intCast_mulVec_ofReal] at hx'
      refine p'.2.1 ?_
      simpa using inj hx'
    obtain ⟨w, hw⟩ := ker x ((Cᵀ * -J (Fin g) ℤ) *ᵥ m) (by
      rw [← hE, map_intCast_mul5, ← mulVec_mulVec x, hC, intCast_matrix_mulVec])
    refine (localShiftPoint _).2 ⟨w, ?_⟩
    rw [← hx', ← mulVec_smul]
    congr 1
    funext i
    have := congrFun hw i
    simp only [Pi.smul_apply, nsmul_eq_mul, Function.comp_apply] at this ⊢
    exact_mod_cast this.symm

theorem IsComplexStructure.exists_integral_lift_of_lattice_map {Ω T : Matrix (Fin g) (Fin g) ℂ} {j} (p : IsComplexStructure (periodMatrix Ω) j)
    (hT : ∀ z ∈ periodLattice3 Ω, T *ᵥ z ∈ periodLattice3 Ω) :
    ∃ e ∈ endomorphismRing j, periodMatrix Ω * e.map ((↑) : ℤ → ℂ) = T * periodMatrix Ω := by
  choose m hm using fun a => mem_periodLattice_iff5.1 (hT _ (mem_periodLattice_iff5.2 ⟨Pi.single a 1, rfl⟩))
  have he : periodMatrix Ω * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * periodMatrix Ω := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  generalize (Matrix.of fun a b => m b a) = e at he
  refine ⟨e, Subring.mem_comap.2 (Subring.mem_centralizer_iff.2 fun x hx => ?_), he⟩
  obtain rfl : j = x := hx.symm
  change j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j
  refine p.real_matrix_eq_of_mul_eq ?_
  rw [map_ofReal_mul5, map_ofReal_mul5, ofReal_map_intCast_matrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, p.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

theorem posDef_of_semidef_of_integral_bound (sq : j * j = -1) (k₀ : k ≠ 0) (hPosSemidef2 : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosSemidef)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
  refine hPosSemidef2.posDef_iff_isUnit.2 (IsUnit.mul ?_ (mulVec_injective_iff_isUnit.1 ?_))
  · rw [isUnit_transpose]
    exact isUnit_of_mul_isUnit_left (sq ▸ isUnit_one.neg)
  · refine (injective_iff_map_eq_zero (E.map ((↑) : ℤ → ℝ)).mulVecLin).2 fun x hx => ?_
    funext i
    by_contra hi
    have hi' : x i ≠ 0 := hi
    have k' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    obtain ⟨z, hz⟩ := ker ((2 * k * x i)⁻¹ • x) 0 (by
      rw [mulVec_smul, ← mulVecLin_apply, hx]; ext; simp)
    have h := congrFun hz i
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Function.comp_apply] at h
    have : (1 : ℝ) = 2 * z i := by rw [← h]; field_simp
    have : (1 : ℤ) = 2 * z i := by exact_mod_cast this
    omega

theorem bounded_period_of_split_lattice {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (hLeftInv10 : Q * M = 1)
    (hQ : ∀ z ∈ periodLattice3 Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ periodLattice3 Ω) {j}
    (p : IsComplexStructure (periodMatrix Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ endomorphismRing j, e * e = e → HasBoundedSplitting j e k) : IsogenousToSiegelLattice Λ k := by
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
  obtain ⟨G, alt, DominatesIterates, hPosSemidef2, ker⟩ := all e hIdem4 idem
  obtain ⟨r, A, B, mem_top_of_mem_bot, AB⟩ := exists_integral_idempotent_splitting idem
  have eB : e * B = B := by rw [← mem_top_of_mem_bot, Matrix.mul_assoc, AB, Matrix.mul_one]
  have hGEq : eᵀ * G = G := by
    have := congrArg transpose DominatesIterates
    rwa [transpose_mul, alt, Matrix.mul_neg, neg_inj] at this
  have hABLeftInv : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← map_intCast_mul5, AB, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  have heFixB : ∀ x : Fin r → ℝ, e.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = B.map ((↑) : ℤ → ℝ) *ᵥ x :=
    fun x => by rw [mulVec_mulVec, ← map_intCast_mul5, eB]
  have hGBIntegral : ∀ (x : Fin r → ℝ) (y : _ → ℤ), G.map (↑) *ᵥ B.map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => by
    obtain ⟨z, hz⟩ := ker _ y hy
    refine ⟨A *ᵥ z, ?_⟩
    rw [← intCast_matrix_mulVec, ← hz, heFixB, mulVec_smul, hABLeftInv]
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
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, mem_top_of_mem_bot, hGEq]
  have hGramIntegral4 : ∀ (x : Fin r → ℝ) (y : Fin r → ℤ), (Bᵀ * G * B).map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => hGBIntegral x (Aᵀ *ᵥ y) (by
    rw [mulVec_mulVec, ← map_intCast_mul5, ← AE, map_intCast_mul5, ← mulVec_mulVec x, hy, intCast_matrix_mulVec])
  refine remaining_condition.exists_bounded_period_realization (E := Bᵀ * G * B) ?_ (posDef_of_semidef_of_integral_bound remaining_condition.mul_self_eq_neg_one k₀ ?_ hGramIntegral4) (fun z => ?_) hGramIntegral4
  · rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := hPosSemidef2.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A), ← map_intCast_mul5, AE,
      map_intCast_mul5, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]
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

theorem IsSiegelLatticeEmbedding.exists_bounded_period_realization {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    (f : IsSiegelLatticeEmbedding Λ Ω) {j} (p : IsComplexStructure (periodMatrix Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ endomorphismRing j, e * e = e → HasBoundedSplitting j e k) : IsogenousToSiegelLattice Λ k := by
  obtain ⟨-, M, Q, hLeftInv10, hQ, hM⟩ := f
  exact bounded_period_of_split_lattice hLeftInv10 hQ hM p k₀ all

end PeriodLatticeRealization
