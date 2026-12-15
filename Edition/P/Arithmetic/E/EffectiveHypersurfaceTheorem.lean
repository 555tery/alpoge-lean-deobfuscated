/- Reading edition
Defines the effective hypersurface statement for bounded-degree bounded-discriminant
points on projective varieties, proves auxiliary generic-coordinate and discriminant-log
bounds, and derives the Ackermann-bounded instance from an imported scheme-setting
theorem.
-/

import P.Arithmetic.A.AssembledExplicitInequalities
import P.Arithmetic.B.BoundedPolynomialVanishingForms

namespace ArithmeticCore.ProofSteps
open NumberField Module MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2

def importedOneHypersurface (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ImportedProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionField2),
    let w := indeterminateValues2 V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize2 g t (w o)) →
      (∀ i, QuotOfSize2 g w (f i)) → BigDivisorial2 k m t f → 0 < n →
      ∀ d D : ℕ, ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
        Vojta.Bounded2 (2 ^ (G g + 3) ^ (g + 2) + 2 ^ (20 * (d + 1) ^ 2 * (d * G (g + d) * (Nat.log 2 D + 2) + 1))) Ψ ∧
        MvPolynomial.map (Int.castRingHom k) Ψ ∉ V.ideal ∧
        ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F ≤ d → (discr F).natAbs ≤ D →
          ∀ x : Fin (V.M + 1) → F, V.IsPoint2 x → aeval x Ψ = 0

namespace importedOneHypersurface

theorem mem_ideal_iff_aeval_genericCoord {k : Type} [Field k] (V : ImportedProjVariety k) (Q : MvPolynomial (Fin (V.M + 1)) k) :
    Q ∈ V.ideal ↔ aeval V.coord2 Q = 0 := by
  have h : aeval V.coord2 Q = algebraMap _ V.FracField2 (Ideal.Quotient.mk V.ideal Q) := by
    let φ : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.FracField2 :=
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField2).comp
        (Ideal.Quotient.mkₐ k V.ideal)
    have h1 : φ (aeval X Q) = aeval (fun i => φ (X i)) Q := by
      rw [MvPolynomial.comp_aeval_apply]
    rw [aeval_X_left_apply] at h1
    exact h1.symm
  rw [h, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem aeval_map_ne_zero_of_homogenized {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra ℚ K] (φ : K →+* L)
    {M n e : ℕ} {b : Fin (M + 1)} {T : Fin n → Fin (M + 1)} {x : Fin (M + 1) → L} (hx : x b ≠ 0) {t : Fin n → K}
    (ht : AlgebraicIndependent ℚ t) (hφ : ∀ l, φ (t l) = x (T l) / x b) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0)
    {Ψ : MvPolynomial (Fin (M + 1)) ℤ} (hΨ : aeval x Ψ = x b ^ e * aeval (fun l => x (T l) / x b) H) :
    aeval x (MvPolynomial.map (Int.castRingHom k) Ψ) ≠ 0 := by
  rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap, hΨ]
  refine mul_ne_zero (pow_ne_zero _ hx) fun h0 => hH ?_
  have h1 : φ.toIntAlgHom (aeval t H) = aeval (fun l => φ.toIntAlgHom (t l)) H := by
    rw [MvPolynomial.comp_aeval_apply]
  have h2 : (fun l => φ.toIntAlgHom (t l)) = fun l => x (T l) / x b := funext hφ
  rw [h2, h0] at h1
  have h3 : aeval t (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact φ.injective (h1.trans (map_zero φ).symm)
  refine MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_
  rw [algebraicIndependent_iff.1 ht _ h3, map_zero]

theorem log_height_ratio_le {F : Type} [Field F] [NumberField F] {M : ℕ} (x : Fin (M + 1) → F) (i b : Fin (M + 1)) :
    Height.logHeight₁ (x i / x b) ≤ Height.logHeight x := by
  rw [Height.logHeight₁_div_eq_logHeight]
  have h : ![x i, x b] = x ∘ ![i, b] := by
    ext j
    fin_cases j <;> rfl
  rw [h]
  exact Height.logHeight_comp_le _ _

theorem one_add_log_abs_discr_bounds {F : Type} [Field F] [NumberField F] {D : ℕ} (hD : (discr F).natAbs ≤ D) :
    0 ≤ 1 + Real.log |(discr F : ℝ)| ∧ 1 + Real.log |(discr F : ℝ)| ≤ ((Nat.log 2 D + 2 : ℕ) : ℝ) := by
  have h0 : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hpos : (0 : ℝ) < (discr F).natAbs := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have h1 : ((discr F).natAbs : ℝ) ≤ 2 ^ (Nat.log 2 D + 1) := by
    exact_mod_cast hD.trans (Nat.lt_pow_succ_log_self (by norm_num) D).le
  have h2 := Real.log_le_log hpos h1
  rw [Real.log_pow] at h2
  have h3 : ((Nat.log 2 D + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 D + 1 : ℕ) : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num)) (Nat.cast_nonneg _)
  rw [h0]
  refine ⟨add_nonneg zero_le_one (Real.log_natCast_nonneg _), ?_⟩
  push_cast at h2 h3 ⊢
  linarith

end importedOneHypersurface

theorem of_imported_bombieri_lang {G : ℕ → ℕ} (hG : Monotone G) (h : SchemeSetting2.ImportedBombieriLangWith G) :
    importedOneHypersurface G := by
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hPowLe hn d D
  obtain ⟨H, Ψ, e, hH, hhom, hsize, hRealization, hZeroTerm⟩ :=
    PolynomialSizeBounds.exists_uniform_vanishing_form V.M n (G g) d (d * G (g + d) * (Nat.log 2 D + 2)) b T hn
  have hT : Function.Injective T := fun i j hij => ht.injective (congrArg (fun a => w (some a)) hij)
  have hMBound7 : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T hT
  refine ⟨Ψ, e + 1, hhom, hsize.mono (Nat.add_le_add_right (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right (by omega) (by omega))) _), ?_, fun F _ _ _ hd hD x hx => ?_⟩
  · have hcb : V.coord2 b ≠ 0 := fun h0 => hb ((importedOneHypersurface.mem_ideal_iff_aeval_genericCoord V
      (X b)).2 (by rw [aeval_X]; exact h0))
    rw [importedOneHypersurface.mem_ideal_iff_aeval_genericCoord]
    exact importedOneHypersurface.aeval_map_ne_zero_of_homogenized V.functionField2.val.toRingHom hcb ht (fun _ => rfl) hH
      ((hRealization V.FracField2 V.coord2).2 hcb)
  · by_cases hxb : x b = 0
    · exact (hRealization F x).1 hxb
    rw [(hRealization F x).2 hxb]
    refine mul_eq_zero_of_right _ (hZeroTerm F hd _ ?_)
    refine (h g k θ V b hb n m T f hθ hg ht hw hf hPowLe F x hx hxb).imp id fun hC => ?_
    have hr : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rw [div_le_iff₀' hr] at hC
    obtain ⟨h0, h1⟩ := importedOneHypersurface.one_add_log_abs_discr_bounds hD
    refine (importedOneHypersurface.log_height_ratio_le x _ b).trans (hC.trans ?_)
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul (Nat.cast_le.2 hd) (mul_le_mul (Nat.cast_le.2 (hG (Nat.add_le_add_left hd g))) h1 h0
      (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) h0) (Nat.cast_nonneg _)

theorem importedDivisorialHypersurfaceTheorem : importedOneHypersurface fun g => ack 17 (g + 5) :=
  of_imported_bombieri_lang (fun _ _ h => ack_mono_right 17 (Nat.add_le_add_right h 5)) importedQuantitativeBombieriLangProof

end ArithmeticCore.ProofSteps
