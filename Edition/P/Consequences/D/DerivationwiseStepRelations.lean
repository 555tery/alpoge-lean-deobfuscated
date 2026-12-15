/- Reading edition
Defines the step condition for a single derivation, proves closure under group operations,
and shows that field automorphisms preserve the full condition.
-/

module
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.L.LogFormConjugationDescent

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PointRelationConstruction
open MvPolynomial

variable (S : ProductCompatibility) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

def UsesStepsAt (Y : S.G.RationalPoint2 K) (D : Derivation S.E K₀ K₀) (δ : S.G.RationalPoint2 K₀) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D', S.logDerivative D' Y = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∑ a, lam a • S.logDerivative D δ a = 0


theorem uses_steps_iff_forall_derivations {Y : S.G.RationalPoint2 K} {δ : S.G.RationalPoint2 K₀} : S.UsesStepsOf Y δ ↔
    ∀ D, UsesStepsAt S Y D δ :=
  ⟨fun h D lam hLamLowerBound => h lam hLamLowerBound D, fun h lam hLamLowerBound D => h D lam hLamLowerBound⟩

theorem log_derivative_add (D : Derivation S.E K₀ K₀) (A B : S.G.RationalPoint2 K₀) :
    S.logDerivative D (A + B) = S.logDerivative D A + S.logDerivative D B := by
  funext a
  simp only [ProductCompatibility.logDerivative, map_add, Pi.add_apply]

theorem log_deriv_neg (D : Derivation S.E K₀ K₀) (A : S.G.RationalPoint2 K₀) : S.logDerivative D (-A) = -S.logDerivative D A := by
  funext a
  simp only [ProductCompatibility.logDerivative, map_neg, Pi.neg_apply]

namespace UsesStepsAt
variable {S} {Y : S.G.RationalPoint2 K} {D : Derivation S.E K₀ K₀}

theorem add {A B : S.G.RationalPoint2 K₀} (hA : UsesStepsAt S Y D A) (hB : UsesStepsAt S Y D B) : UsesStepsAt S Y D (A + B) := by
  intro lam hLamLowerBound
  rw [log_derivative_add]
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hA lam hLamLowerBound, hB lam hLamLowerBound, add_zero]

theorem neg2 {A : S.G.RationalPoint2 K₀} (hA : UsesStepsAt S Y D A) : UsesStepsAt S Y D (-A) := by
  intro lam hLamLowerBound
  rw [log_deriv_neg]
  simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hA lam hLamLowerBound, neg_zero]

theorem sub2 {A B : S.G.RationalPoint2 K₀} (hA : UsesStepsAt S Y D A) (hB : UsesStepsAt S Y D B) : UsesStepsAt S Y D (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg2

theorem const (c : S.G.RationalPoint2 S.E) : UsesStepsAt S Y D (S.const K₀ c) := by
  intro lam _
  simp [S.log_derivative_const]

end UsesStepsAt

theorem uses_steps_map_aut {Y : S.G.RationalPoint2 K} {δ : S.G.RationalPoint2 K₀} (h : S.UsesStepsOf Y δ) (f : K₀ ≃ₐ[S.E] K₀) :
    S.UsesStepsOf Y (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) := by
  rw [uses_steps_iff_forall_derivations] at h ⊢
  intro D lam hLamLowerBound
  have hWitness : ∀ a, S.logDerivative D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a =
      f (S.logDerivative (DifferentialDescentStatement.conjDeriv f D) δ a) := fun a => by
    simp only [ProductCompatibility.logDerivative]
    refine S.G.invariant_form_map S.homogeneous _ a _ _ (fun t => ?_) δ
    simp [DifferentialDescentStatement.conjDeriv_apply]
  have h0 := h (DifferentialDescentStatement.conjDeriv f D) lam hLamLowerBound
  calc ∑ a, lam a • S.logDerivative D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a
      = f (∑ a, lam a • S.logDerivative (DifferentialDescentStatement.conjDeriv f D) δ a) := by
        simp only [hWitness, map_sum, map_smul]
    _ = 0 := by rw [h0, map_zero]

theorem map_aut_const (f : K₀ ≃ₐ[S.E] K₀) (c : S.G.RationalPoint2 S.E) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (S.const K₀ c) = S.const K₀ c := by
  simp only [ProductCompatibility.const]
  rw [importedLogForms.importedGroupLaw.map_map2]
  have h : ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
      IsScalarTower.toAlgHom S.k S.E K₀ := AlgHom.ext fun t => f.commutes t
  rw [h]

theorem map_aut_trans (f g : K₀ ≃ₐ[S.E] K₀) (P : S.G.RationalPoint2 K₀) :
    S.G.map S.homogeneous (((f.trans g : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P =
      S.G.map S.homogeneous ((g : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
        (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) := by
  rw [importedLogForms.importedGroupLaw.map_map2]
  rfl

theorem map_symm_map_point (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.RationalPoint2 K₀) :
    S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  rw [importedLogForms.importedGroupLaw.map_map2]
  exact importedLogForms.RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _
      (importedLogForms.RationalPoint2.has_rep P)) (by simpa using importedLogForms.RationalPoint2.has_rep P)

theorem map_map_symm (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.RationalPoint2 K₀) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  simpa using map_symm_map_point S f.symm P

end ArithmeticResults.LogCotangent2.PointRelationConstruction
