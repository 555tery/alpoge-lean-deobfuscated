/- Reading edition
Shows a Galois automorphism fixes a point over the algebraic closure exactly when it fixes
its coordinates, and that a matrix fixing every vector is the identity, toward a torsion
representation result.
-/

module

public import P.Consequences.T.TorsionDescentAndDenominatorInputs

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped MatrixGroups

variable {F : Type} [Field F]

private def pointCoordinates (W : WeierstrassCurve F) : GeometricPoints W → Set (AlgebraicClosure F)
  | 0 => ∅
  | .some x y _ => {x, y}

private lemma pointCoords_finite (W : WeierstrassCurve F) (T : GeometricPoints W) :
    (pointCoordinates W T).Finite := by
  cases T <;> simp [pointCoordinates]

private lemma galois_fixes_point_iff (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (T : GeometricPoints W) :
    galoisAction W σ T = T ↔ ∀ x ∈ pointCoordinates W T, σ x = x := by
  cases T with
  | zero => exact iff_of_true rfl (by simp [pointCoordinates])
  | some h => simp [pointCoordinates, galoisAction, Affine.Point.map_some]

private lemma eq_one_of_fixes_all {p : ℕ} (g : GL (Fin 2) (ZMod p))
    (hg : ∀ v, (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = v) : g = 1 := by
  ext i j
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm]
    using congrFun (hg (Pi.single j 1)) i

theorem torsion_representation_result : RepresentationInputsImplyCasesBound := by
  classical
  intro hrep hKer hbasis hOrderGap hSAux hprime
  obtain ⟨C₁, hC₁⟩ := hSAux
  obtain ⟨C₂, hC₂⟩ := hprime
  refine ⟨max C₁ C₂, fun F _ _ W p hΔ hp h3 hPowLe ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := hbasis F W p hΔ h3
  obtain ⟨r, hr⟩ := hrep F W p e he
  by_cases hG : p ∣ Nat.card r.range
  · rcases hOrderGap p r.range hG with ⟨v, hWitness, hfix⟩ | hsAux7
    · have hT : addOrderOf (e v) = p := by
        refine addOrderOf_eq_prime ?_ fun h ↦ hWitness (he.1 (h.trans (map_zero e).symm))
        rw [← map_nsmul]
        convert map_zero e
        ext i
        simp
      refine (hC₁ F W p (e v) hΔ hp h3 hT fun σ ↦ ?_).trans (by linarith [le_max_left C₁ C₂])
      obtain ⟨c, hc⟩ := hfix (r σ) (MonoidHom.mem_range.mpr ⟨σ, rfl⟩)
      rw [hr, hc, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
      exact nsmul_mem (AddSubgroup.mem_zmultiples _) _
    · refine absurd ⟨e, he, fun g ↦ ?_⟩ hPowLe
      obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (hsAux7 g)
      exact ⟨σ, fun v ↦ by rw [hr, hσ]; rfl⟩
  · set S := ⋃ v, pointCoordinates W (e v)
    have hS : S.Finite := Set.finite_iUnion fun v ↦ pointCoords_finite W (e v)
    have hFixed39 : ∀ σ, r σ = 1 ↔ ∀ x ∈ S, σ x = x := by
      intro σ
      simp only [S, Set.mem_iUnion, forall_exists_index]
      rw [forall_comm]
      simp_rw [← galois_fixes_point_iff]
      refine ⟨fun h v ↦ by simp [hr, h], fun h ↦ ?_⟩
      exact eq_one_of_fixes_all _ fun v ↦ he.1 ((hr σ v).symm.trans (h v))
    obtain ⟨L, hfd, hGalois2, hdeg, hL⟩ := hKer F _ r S hS hFixed39
    have hbound := hC₂ F W p L hΔ hp h3 hfd hGalois2 (hdeg ▸ hG) fun σ hσ T hT ↦ by
      obtain ⟨v, rfl⟩ := he.2 T hT
      rw [hL] at hσ
      simp [hr, MonoidHom.mem_ker.mp hσ]
    have hh : 0 ≤ ht (jInv2 W) := by unfold ht; positivity
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have hpq : 1 / (p : ℝ) ≤ 2 / (p + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [mul_le_mul_of_nonneg_right hpq hh, le_max_right C₁ C₂]

end ArithmeticResults
