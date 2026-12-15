/- Reading edition
Proves the logarithmic derivative of points is additive, linear over the field and
compatible with brackets, builds a combined linear map, and derives transcendence
information from derivation identities.
-/

module
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Consequences.I.InvariantDifferentialDecomposition
public import P.Consequences.V.VanishingOfExactLogarithmicCombinations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace InvariantDifferentialDecomposition
variable (S : ProductCompatibility) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem logDeriv_eq_value_of_chart (D : Derivation S.E L L) {P : S.G.RationalPoint2 L} {o x} (h : P.Has2 x) (ho : S.ω.InChart2 o x)
    (a : Fin S.ω.g) : S.logDerivative D P a = S.ω.value2 a o x D :=
  importedLogForms.importedGroupLaw.sum_term_eq_triple_form S.G S.homogeneous a _ h ho

theorem logDeriv_add (D D' : Derivation S.E L L) (P : S.G.RationalPoint2 L) (a : Fin S.ω.g) :
    S.logDerivative (D + D') P a = S.logDerivative D P a + S.logDerivative D' P a := by
  obtain ⟨o, x, ho, hx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous P
  simp only [logDeriv_eq_value_of_chart S _ hx ho, importedLogForms.value2, Derivation.coe_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem logDeriv_smul (f : L) (D : Derivation S.E L L) (P : S.G.RationalPoint2 L) (a : Fin S.ω.g) :
    S.logDerivative (f • D) P a = f * S.logDerivative D P a := by
  obtain ⟨o, x, ho, hx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous P
  simp only [logDeriv_eq_value_of_chart S _ hx ho, importedLogForms.value2, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem logDeriv_bracket (t u : Derivation S.E L L) (P : S.G.RationalPoint2 L) (a : Fin S.ω.g) :
    t (S.logDerivative u P a) - u (S.logDerivative t P a) = S.logDerivative ⁅t, u⁆ P a := by
  obtain ⟨o, x, ho, hx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous P
  have hb : (⇑(⁅t.restrictScalars S.k, u.restrictScalars S.k⁆ : Derivation S.k L L)) =
      ⇑(⁅t, u⁆ : Derivation S.E L L) := by
    funext y
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have h := S.closed L o x ho a (t.restrictScalars S.k) (u.restrictScalars S.k)
  rw [hb] at h
  rw [logDeriv_eq_value_of_chart S _ hx ho, logDeriv_eq_value_of_chart S _ hx ho, logDeriv_eq_value_of_chart S _ hx ho]
  exact h

def combinedLogDeriv (n p : ℕ) (η : Fin n → S.G.RationalPoint2 L) (lam : Fin p → Fin S.ω.g → S.E) :
    Derivation S.E L L →ₗ[L] (Fin (n * p) → L) where
  toFun D i := ∑ a, lam (finProdFinEquiv.symm i).2 a • S.logDerivative D (η (finProdFinEquiv.symm i).1) a
  map_add' D D' := by
    funext i
    simp only [logDeriv_add, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' f D := by
    funext i
    simp only [logDeriv_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring

theorem combinedLogDeriv_bracket (n p : ℕ) (η : Fin n → S.G.RationalPoint2 L) (lam : Fin p → Fin S.ω.g → S.E)
    (t u : Derivation S.E L L) (i : Fin (n * p)) :
    t (combinedLogDeriv S n p η lam u i) - u (combinedLogDeriv S n p η lam t i) = combinedLogDeriv S n p η lam ⁅t, u⁆ i := by
  simp only [combinedLogDeriv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Derivation.map_smul, ← Finset.sum_sub_distrib,
    ← smul_sub, logDeriv_bracket]

theorem derivation_eq_zero_of_combination (n p : ℕ) (η : Fin n → S.G.RationalPoint2 L) (lam : Fin p → Fin S.ω.g → S.E)
    (C : IntermediateField S.E L) (s : L) (μ : Fin (n * p) → C)
    (hs : ∀ v : Derivation C L L, v s = ∑ i, μ i • combinedLogDeriv S n p η lam (v.restrictScalars S.E) i)
    (v : Derivation C L L) : v s = 0 := by
  classical
  haveI : IsScalarTower S.k C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose o x hx hXEta using fun j => importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous (η j)
  refine derivation_eq_zero_of_exact_log_forms S.homogeneous S.ω (E := C) o x hx s
    (fun j a => ∑ b, μ (finProdFinEquiv (j, b)) * algebraMap S.E C (lam b a)) (fun v' => ?_) v
  rw [hs v']
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [combinedLogDeriv, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    logDeriv_eq_value_of_chart S _ (hXEta j) (hx j), Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply S.E C L, map_mul]
  rw [mul_assoc]
  rfl

end InvariantDifferentialDecomposition

theorem transcendence_of_logDeriv_holds : InvariantDifferentialDecomposition := by
  intro S L _ _ _ _ n p η lam w
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨Y, hYBound, hYAux⟩ := InvariantDifferentialDecomposition.exists_invariant_differential_decomp
      (InvariantDifferentialDecomposition.combinedLogDeriv S n p η lam)
    (InvariantDifferentialDecomposition.combinedLogDeriv_bracket S n p η lam)
        (InvariantDifferentialDecomposition.derivation_eq_zero_of_combination S n p η lam)
  have hT : ∀ D i, InvariantDifferentialDecomposition.combinedLogDeriv S n p η lam D i = w D (finProdFinEquiv.symm i) := fun _ _ => rfl
  refine ⟨Y, fun s hs => hYBound s fun D => ?_, fun μ hμ => ?_⟩
  · obtain ⟨D', hD'⟩ := hs D
    exact ⟨D', funext fun i => by rw [hT, hT]; exact congrFun hD' _⟩
  · obtain ⟨N, t, y, halg, hrep⟩ := hYAux (fun i => μ (finProdFinEquiv.symm i)) fun v' ⟨D, hD⟩ => by
      have hWitness : w D = fun termIndex => algebraMap S.E L (v' (finProdFinEquiv termIndex)) := funext fun termIndex => by
        have := congrFun hD (finProdFinEquiv termIndex)
        rw [hT, Equiv.symm_apply_apply] at this
        exact this
      have h := hμ _ ⟨D, hWitness⟩
      rw [← h]
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => by simp only [Equiv.apply_symm_apply]
    refine ⟨N, t, y, halg, fun D => ?_⟩
    rw [← hrep D]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun termIndex => by simp only [hT, Equiv.symm_apply_apply]

end ArithmeticResults.LogCotangent2
