/- Reading edition
Shows that a height bound for polynomial presentations at non-exceptional points yields
the specialization height bound for a suitable finitely generated model of the function
field.
-/

module
public import P.Arithmetic.S.SpecializationModelExistence

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.HeightBoundSpecialization

open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

theorem specialization_bound_of_height_bound (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K)
    (T : Fin P.n → Fin (P.M + 1)) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ)
    (hq : aeval P.x q ≠ 0) (hp : ∀ i, aeval P.x q * f i = aeval P.x (p i)) (e : ℕ) :
    ∃ U : P.SpecializationModel f, ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ),
      (∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), finrank ℚ F = d →
        Specialises2 P.x y → ¬ Exceptional2 e (y ∘ T) → logHeight (fun i => aeval y (p i)) / d ≤
          m * P.truncCount2 y + (k + ε) * (logHeight y / d) + err (Real.log |(discr F : ℝ)|)) →
      P.SpecializationHeightBound m k U d ε err := by
  classical
  obtain ⟨U, hSizeEstimate, hU⟩ := exists_model_avoiding_exceptional P f T hT e hq
  refine ⟨U, fun d ε err H F _ _ hd φ => ?_⟩
  let g : Fin (P.M + 1) → U.A := fun i => ⟨P.x i, U.mapped_mem_singleton_field i⟩
  have hVal2 (r : MvPolynomial (Fin (P.M + 1)) ℤ) : ((aeval g r : U.A) : P.K) = aeval P.x r := by
    simpa [g] using
      DFunLike.congr_fun (comp_aeval g (U.A.val : U.A →ₐ[ℚ] P.K).toRingHom.toIntAlgHom) r
  have hφ (r : MvPolynomial (Fin (P.M + 1)) ℤ) : aeval (fun i => φ (g i)) r = φ (aeval g r) := by
    simpa using (DFunLike.congr_fun (comp_aeval g (φ : U.A →+* F).toIntAlgHom) r).symm
  have hSmulCompat : (fun i => aeval (fun j => φ (g j)) (p i)) =
      φ ⟨aeval P.x q, hSizeEstimate⟩ • fun i => φ ⟨f i, U.adjoinMem i⟩ := by
    funext i
    rw [hφ, Pi.smul_apply, smul_eq_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [hVal2, ← hp]
    rfl
  have hy := H F (fun j => φ (g j)) hd (specialises_of_model_hom P U φ) (hU F φ).2
  rwa [hSmulCompat, logHeight_smul_eq_logHeight _ (hU F φ).1] at hy

end ArithmeticCore.EffectiveHeights.HeightBoundSpecialization
