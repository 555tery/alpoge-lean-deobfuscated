/- Reading edition
Realizes the range of a symplectic projection satisfying a lattice denominator condition
as the image of an integral symplectic embedding.
-/

import P.Periods.S.SymplecticProjectionsAndThetaZeroSets
import P.Periods.S.ScaledIdempotentPeriodFactorization

namespace PeriodLatticeRealization

open Transcendence.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem complex_cast_mul_vec {α β : Type} [Fintype β] (X : Matrix α β ℝ) (x : β → ℝ) :
    X.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X *ᵥ x) i : ℂ) := by
  ext; simp [mulVec, dotProduct]

private theorem exists_symplectic_basis_of_projection (hPos22 : CellAssignment Ω) (δ₀ : δ ≠ 0) {E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    {F : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} {L : Matrix (Fin g) (Fin g) ℂ}
    (hF : F.map ((↑) : ℤ → ℝ) = (δ : ℝ) • E) (hIdem15 : E * E = E)
    (lin : periodMatrix Ω * E.map ((↑) : ℝ → ℂ) = L * periodMatrix Ω) :
    ∃ c ≤ g, ∃ (W : Matrix (Fin c) (Fin c) ℂ) (A : Matrix (Fin g) (Fin c) ℂ)
      (U : Matrix (Fin g ⊕ Fin g) (Fin c ⊕ Fin c) ℝ) (S : Matrix (Fin c ⊕ Fin c) (Fin g ⊕ Fin g) ℝ), CellAssignment W ∧
      periodMatrix Ω * U.map ((↑) : ℝ → ℂ) = A * periodMatrix W ∧ Uᵀ * -J (Fin g) ℝ * U = -J (Fin c) ℝ ∧
      (∀ x (m : _ → ℤ), U *ᵥ x = (↑) ∘ m → ∃ m' : _ → ℤ, x = (↑) ∘ m') ∧ E * U = U ∧ U * S = E := by
  obtain ⟨c, hc, W, A, U, S, hW, hA, form, US, hSpec2, int⟩ := exists_symplectic_period_factor Complex.ofRealHom hPos22
    (Int.natCast_ne_zero.2 δ₀) (e := F) (N := L)
    (Matrix.map_injective (Int.cast_injective (α := ℝ)) (by
      have e : ((δ : ℤ) • F).map ((↑) : ℤ → ℝ) = (δ : ℝ) • F.map (↑) := by
        ext
        simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      beta_reduce
      rw [map_intCast_mul5, e, hF, Matrix.smul_mul, Matrix.mul_smul, hIdem15]))
    (by
      rw [← lin, ← Matrix.mul_smul, ← ofReal_map_intCast_matrix, hF]
      congr 1
      ext; simp)
  replace US : U * S = E := smul_right_injective _ (Nat.cast_ne_zero.2 δ₀ : (δ : ℝ) ≠ 0) (by
    simpa using US.trans hF)
  exact ⟨c, hc, W, A, U, S, hW, hA, form, int, by rw [← US, Matrix.mul_assoc, hSpec2, Matrix.mul_one], US⟩

private theorem coords_eq_periodMatrix_mulVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : V (Fin n)) :
    remaining_condition W a = periodMatrix W *ᵥ fun i => (Sum.elim a.1 a.2 i : ℝ) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem sym_eq_dotProduct_J {n : ℕ} (a b : V (Fin n)) :
    sym a b = Sum.elim a.1 a.2 ⬝ᵥ -J (Fin n) ℝ *ᵥ Sum.elim b.1 b.2 := by
  simp [sym, J, fromBlocks_neg, fromBlocks_mulVec, sub_eq_add_neg, neg_mulVec]

theorem IsSymplecticProjection.exists_subvariety_of_projection (hPos22 : CellAssignment Ω) (h : IsSymplecticProjection Ω e) (δ₀ : δ ≠ 0)
    (hLattice10 : ∀ l, ∃ l', δ • e (localShiftPoint l) = localShiftPoint l') : ∃ c ≤ g, ∃ (Ω' : Matrix (Fin c) (Fin c) ℂ)
      (T : V (Fin c) →ₗ[ℝ] V (Fin g)), IsIntegralSymplecticEmbedding Ω Ω' T ∧ LinearMap.range T = LinearMap.range e := by
  let s (n : ℕ) := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℝ ℝ
  have elim {n} (x) : Sum.elim (s n x).1 (s n x).2 = x := Sum.elim_comp_inl_inr x
  have hMulVecEq {n} (W) (x) : remaining_condition W (s n x) = periodMatrix W *ᵥ fun i => (x i : ℝ) := by rw [coords_eq_periodMatrix_mulVec, elim]
  have hSymEq {n} (x y) : sym (s n x) (s n y) = x ⬝ᵥ -J (Fin n) ℝ *ᵥ y := by rw [sym_eq_dotProduct_J, elim, elim]
  have hShiftEq {n} (m : Fin n ⊕ Fin n → ℤ) : s n ((↑) ∘ m) = localShiftPoint (m ∘ .inl, m ∘ .inr) := rfl
  have hShiftDef {n} (l) : localShiftPoint l = s n ((↑) ∘ Sum.elim l.1 l.2) := rfl
  let E := LinearMap.toMatrix' ((s g).symm.toLinearMap ∘ₗ e ∘ₗ (s g).toLinearMap)
  have hE (x) : e (s g x) = s g (E *ᵥ x) := by
    rw [LinearMap.toMatrix'_mulVec]
    exact ((s g).apply_symm_apply _).symm
  choose f hf using fun i : Fin g ⊕ Fin g => hLattice10 (Pi.single i 1 ∘ .inl, Pi.single i 1 ∘ .inr)
  obtain ⟨L, hL⟩ := h.linear
  obtain ⟨c, hc, W, A, U, S, hW, hA, form, int, hSpec, US⟩ := exists_symplectic_basis_of_projection hPos22 δ₀ (E := E) (L := L)
    (F := of fun k i => Sum.elim (f i).1 (f i).2 k)
    (by
      ext k i
      have := hf i
      rw [← hShiftEq, hE, hShiftDef, ← map_nsmul] at this
      simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun ((s g).injective this) k).symm)
    (ext_iff_mulVec.2 fun x => (s g).injective (by rw [← mulVec_mulVec, ← hE, ← hE, h.idempotent]))
    (by
      ext k i
      have := hL (s g (Pi.single i 1))
      rw [hE, hMulVecEq, hMulVecEq, ← complex_cast_mul_vec, mulVec_mulVec, mulVec_mulVec] at this
      simpa [mulVec, dotProduct, Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)] using congrFun this k)
  have hT (x) : ((s g).toLinearMap ∘ₗ toLin' U ∘ₗ (s c).symm.toLinearMap) (s c x) = s g (U *ᵥ x) := by simp
  generalize (s g).toLinearMap ∘ₗ toLin' U ∘ₗ (s c).symm.toLinearMap = T at hT
  refine ⟨c, hc, W, T, ⟨hW, ⟨A, (s c).surjective.forall.2 fun x => ?_⟩, (s c).surjective.forall₂.2 fun x y => ?_,
    (s c).surjective.forall.2 fun x l k => ?_⟩, le_antisymm ?_ ?_⟩
  · rw [hT, hMulVecEq, hMulVecEq, ← complex_cast_mul_vec, mulVec_mulVec, mulVec_mulVec, hA]
  · rw [hT, hT, hSymEq, hSymEq, ← vecMul_transpose U, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, form]
  · rw [hT, hShiftDef] at k
    obtain ⟨m, rfl⟩ := int x _ ((s g).injective k)
    exact ⟨_, hShiftEq m⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (s c).surjective a
    exact ⟨s g (U *ᵥ x), by rw [hE, hT, mulVec_mulVec, hSpec]⟩
  · rintro _ ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (s g).surjective a
    exact ⟨s c (S *ᵥ x), by rw [hE, hT, mulVec_mulVec, US]⟩

end PeriodLatticeRealization
