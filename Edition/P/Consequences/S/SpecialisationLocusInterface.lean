/- Reading edition
Collects the main interface results about specialisation loci, generating models,
stabilizers, Galois actions on points, derivation value spans, periodicity of the
arithmetic action, and integrality via chart coordinates.
-/

module
public import P.Consequences.P.ProductCompatibilitySetup
public import P.Consequences.S.SpecialisationAffineCombinations
public import P.Consequences.T.TranslationStabilizerLifts
public import P.Consequences.L.LogDerivativeBaseChange
public import P.Consequences.A.ArithmeticActionProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ProductCompatibility
open NumberField MvPolynomial
variable (S : ProductCompatibility) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

instance : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
instance : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective

theorem exists_coupling {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.RationalPoint2 K × S.G.RationalPoint2 L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.Has2 (fun l => i (z l)) ∧ p.Has2 fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  exact SpecialisationLemmas.exists_coupling S i hi φ

theorem specialises_zsmul {P : S.G.RationalPoint2 K} {p : S.G.RationalPoint2 L} (h : P.Specialises2 S.E p) (n : ℤ) :
    (n • P).Specialises2 S.E (n • p) := by
  exact SpecialisationLemmas.specialises_zsmul S h n

theorem locus_vanishing_iff_specialises (P : S.G.RationalPoint2 K) (δ : S.G.RationalPoint2 L) :
    S.zariskiDominated (S.specialisations P) δ ↔ P.Specialises2 S.E δ := by
  exact SpecialisationLemmas.locus_vanishing_iff_specialises S P δ

theorem exists_generating_model (P : S.G.RationalPoint2 K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.RationalPoint2 K₀),
    S.Generates2 P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  exact SpecialisationLemmas.exists_generating_model S P

theorem Generates2.adjoin_eq_top2 {P : S.G.RationalPoint2 K} (h : S.Generates2 P) {ξ b} (hξ : P.Has2 ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  exact SpecialisationLemmas.Generates2.adjoin_eq_top2 S h hξ

theorem locus_map_eq (f : K →ₐ[S.E] L) (P : S.G.RationalPoint2 K) :
    S.specialisations (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.specialisations P := by
  exact SpecialisationLemmas.locus_map_eq S f P

theorem Generates2.exists_algHom_of_mutual_specialisation {P : S.G.RationalPoint2 K} (h : S.Generates2 P) {Q :
    S.G.RationalPoint2 L} (hPQ : P.Specialises2 S.E Q)
    (hQP : Q.Specialises2 S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  exact SpecialisationLemmas.Generates2.exists_algHom_of_mutual_specialisation S h hPQ hQP

theorem mem_stabilizer_iff2 (P : S.G.RationalPoint2 K) (b : S.G.RationalPoint2 S.E) :
    b ∈ S.specialisationStabilizer P ↔ ∀ p ∈ S.specialisations P, p + b ∈ S.specialisations P := by
  exact TranslationStabilizer.mem_stabilizer_iff2 S P b

theorem Generates2.exists_stabilizer_galois_action {P : S.G.RationalPoint2 K} (h : S.Generates2 P) :
    ∃ τ : Multiplicative (S.specialisationStabilizer P) →* (K ≃ₐ[S.E] K), ∀ b : S.specialisationStabilizer P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  exact TranslationStabilizer.Generates2.exists_stabilizer_galois_action S h

theorem _root_.ArithmeticResults.LogCotangent2.isDivisibleSubgroup.fixed_of_finite_orbit {A M X : Type}
    [AddCommGroup A] [Group M] [MulAction M X]
    {H : AddSubgroup A} (hH : isDivisibleSubgroup H) (τ : Multiplicative H →* M) {x : X}
    (hx : (Set.range fun b => τ b • x).Finite) (b : Multiplicative H) : τ b • x = x := by
  exact ArithmeticAction.fixed_of_finite_orbit2 hH τ hx b

theorem log_derivative_const (D : Derivation S.E K K) (c : S.G.RationalPoint2 S.E) : S.logDerivative D (S.const K c) = 0 := by
  exact LogDerivativeBaseChange.log_derivative_const S D c

theorem derivation_values_span_iff (f : K →ₐ[S.E] L) {n : Type} [Finite n] (P : n → S.G.RationalPoint2 K) (v : n → Fin S.ω.g → L) :
    (∃ D : Derivation S.E L L, ∀ i, S.logDerivative D (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) = v i) ↔
      v ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) i a => f (S.logDerivative D (P i) a)) := by
  exact LogDerivativeBaseChange.derivation_values_span_iff S f P v

theorem exists_derivation_map_iff (f : K →ₐ[S.E] L) (P : S.G.RationalPoint2 K) (v : Fin S.ω.g → S.E) :
    (∃ D : Derivation S.E L L, S.logDerivative D (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
      fun a => algebraMap S.E L (v a)) ↔ ∃ D : Derivation S.E K K, S.logDerivative D P = fun a => algebraMap S.E K (v a) := by
  exact LogDerivativeBaseChange.exists_derivation_map_iff S f P v

theorem exists_derivation_value_basis (P : S.G.RationalPoint2 K) : ∃ (m p : ℕ) (e : Fin m → Fin S.ω.g → S.E)
    (lam : Fin p → Fin S.ω.g → S.E), LinearIndependent S.E e ∧
      (∀ v, (∃ D, S.logDerivative D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e)) ∧
      ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
        v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
  exact LogDerivativeBaseChange.exists_derivation_value_basis S P

theorem arithmeticAction_mul_apply (σ τ : S.E ≃ₐ[S.k] S.E) : S.act2 (σ * τ) = S.act2 σ * S.act2 τ := by
  exact ArithmeticAction.arithmeticAction_mul_apply S σ τ

theorem arithmeticAction_one_apply : S.act2 1 = 1 := by
  exact ArithmeticAction.arithmeticAction_one_apply S

theorem exists_periodic_power (σ : S.E ≃ₐ[S.k] S.E) (p : S.G.RationalPoint2 S.E) : ∃ j : ℕ, j ≠ 0 ∧ (S.act2 σ ^ j) p = p := by
  exact ArithmeticAction.exists_periodic_power S σ p

theorem integral_iff_integralAt (O : ValuationSubring S.E) {p : S.G.RationalPoint2 S.E} {x} (h : p.Has2 x) :
    S.Integral O p ↔ HasIntegralChartWithEmptyBoundary S.ω.Λ O x := by
  exact ArithmeticAction.integral_iff_integralAt S O h

theorem isGenericDivisibleSubgroup.exists_smul_mem_of_finiteIndex {H₀ H : AddSubgroup (S.G.RationalPoint2 S.E)}
    (h : S.isGenericDivisibleSubgroup H₀ H) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ p ∈ H, n • p ∈ H₀ := by
  exact ArithmeticAction.isGenericDivisibleSubgroup.exists_smul_mem_of_finiteIndex S h

end ArithmeticResults.LogCotangent2.ProductCompatibility
