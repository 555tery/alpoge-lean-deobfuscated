/- Reading edition
Transfers coefficient derivative identities from a smaller field to obtain a matrix
relating parameter derivatives to transformed coefficient derivatives with a determinant
valuation bound.
-/

import P.Hypersurfaces.E.EnergyAndLogarithmicChartStatements
import P.Hypersurfaces.V.ValuationRestrictionAndFieldDescent
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces2

namespace CoefficientDerivativeDescent

theorem map_augmented_parameter {p : ℕ} {E L : Type} [Field E] [Field L] (f : E →+* L) (τ : Fin p → E) (i : Fin (p + 1)) :
    f (one2 τ i) = one2 (fun a => f (τ a)) i := by
  refine Fin.cases ?_ (fun a => ?_) i
  · exact map_one f
  · rfl

theorem reduction_main (elimination3 : EliminationExists) (specializeParams4 : SubstitutionLaws) (gi : GoodReductionCriterion) (derivation6 : DerivationCriteria) (co : Core) (n d p : ℕ) (k E L J : Type)
    [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [Finite J] (τ : Fin p → L) (F : MvPolynomial (Fin n) L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : MvPolynomial (Fin n) E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField k E).FG) (hd : 3 ≤ d) (hp : 0 < p) (hIndep71 : AlgebraicIndependent k τ)
    (ho : F.IsHomogeneous d) (hFGood : IsSmoothForm2 F)
    (hDerivZero9 : ∀ (D : Derivation k L L) Y, coeffDerivation2 D F = act2 Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (s : L), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (s * one2 τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, GoodReduction3 O (subst (h j).val F) → ∃ (α : Fin p → MultiIndex n) (M : Matrix (Fin p) (Fin p) L),
        O.valuation (s * one2 τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((subst (h j).val F).coeff (α b)) := by
  haveI : CharZero k := (algebraMap k ℂ).charZero
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have hdNeZero : d ≠ 0 := by omega
  obtain ⟨e⟩ := elimination3 n d
  obtain ⟨ext, rep⟩ := (derivation6 k L).2.2 E
  have kill : ∀ D : Derivation k E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have hIndep : AlgebraicIndependent k τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k E L) (by
    have : (IsScalarTower.toAlgHom k E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis k τ₀ := isTranscendenceBasis_of_isAlgebraic_adjoin hIndep fun y => ((derivation6 k E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (derivation6 k E).2.1 p τ₀ hIndep
  have hHomog : F₀.IsHomogeneous d := IsHomogeneous.of_map inj (by rwa [hF])
  have mp := fun P : MvPolynomial (Fin n) E => (specializeParams4 n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : MvPolynomial (Fin n) E), Over k O → P.IsHomogeneous d →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (val (map (algebraMap E L) P) (e.φ l)) = 1) → GoodReduction3 (O.comap (algebraMap E L)) P := by
    intro O P hO hP h1 ⟨l, hl⟩
    refine (gi n d e E _ P hP (valuation_natCast_eq_one2 (k := k) _ (fun a => ?_) hdNeZero)).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hO a
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact comap_valuation_eq_one2 O _ _ hl
  have hF0Prop : IsSmoothForm2 F₀ := by
    have hdCastNeZero : (d : L) ≠ 0 := by
      rw [← map_natCast (algebraMap k L)]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hdNeZero)
    obtain ⟨l, hl⟩ := e.ne L F hdCastNeZero ho hFGood
    obtain ⟨G, hG, hs⟩ := down ⊤ F₀ (fun _ => ValuationSubring.mem_top _) hHomog (fun _ => ValuationSubring.mem_top _)
      ⟨l, by
        rw [hF]
        exact (valuation_eq_one_iff2 ⊤ _).2 ⟨hl, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩⟩
    rw [← hG]
    exact ((specializeParams4 n _ G).2.2.2.2.2.1 E _).2.2.2.2 hs
  have hDerivZero : ∀ (D : Derivation k E E) Y, coeffDerivation2 D F₀ = act2 Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : coeffDerivation2 D' F = map (algebraMap E L) (coeffDerivation2 D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((specializeParams4 n L F).2.2.2.2.2.2.2.2.2 k D').1, coeff_map, ((specializeParams4 n E F₀).2.2.2.2.2.2.2.2.2 k D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, hDerivZero9 D' _ e1 a, map_zero]
  obtain ⟨m, s, hm, hs, H⟩ := co n d p k E J τ₀ δ F₀ h₀ hd hp fg tb hδ hHomog hF0Prop hDerivZero
  refine ⟨m, algebraMap E L s, hm, (map_ne_zero _).2 hs, fun O hO i => ?_⟩
  have hOver : Over k (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, hz⟩, H2⟩ := H _ hOver i
  have e1 : algebraMap E L (s * one2 τ₀ i) = algebraMap E L s * one2 τ i := by
    rw [map_mul, map_augmented_parameter, funext hτ]
  refine ⟨⟨fun b => algebraMap E L (z b), (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a (z b) / z b), ?_,
    fun D b => ?_⟩, fun j hj => ?_⟩
  · rw [← e1, ← RingHom.map_det]
    exact valuation_map_le_pow_of_comap O _ _ _ _ hz
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (subst (h₀ j).val F₀) = subst (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (gi n d e L O _ ((specializeParams4 n L F).2.2.1 (h j).val d ho) (valuation_natCast_eq_one2 (k := k) _ hO hdNeZero)).1 hj
    rw [← e2] at g1
    obtain ⟨α, hα⟩ := H2 j (down O _ hO ((specializeParams4 n E F₀).2.2.1 (h₀ j).val d hHomog) g1.1 g1.2)
    refine ⟨α, (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a ((subst (h₀ j).val F₀).coeff (α b))), ?_,
      fun D b => ?_⟩
    · rw [← e1, ← RingHom.map_det]
      exact valuation_map_le_pow_of_comap O _ _ _ _ hα
    · rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hτ]

end CoefficientDerivativeDescent

theorem coefficient_derivative_matrix_of_core : EliminationExists → SubstitutionLaws → GoodReductionCriterion → DerivationCriteria → Core → RelativeDerivativeDeterminantBounds := by
  intro elimination3 specializeParams4 gi derivation6 co n d p k L J _ _ _ _ _ τ F h hd hp hIndep71 ho hFGood hDerivZero9 gen
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := CoefficientDerivativeDescent.exists_fg_field_of_definition (k := k) τ F h
  refine CoefficientDerivativeDescent.reduction_main elimination3 specializeParams4 gi derivation6 co n d p k E L J τ F h τ₀ F₀ h₀ hτ hF hh fg hd hp hIndep71 ho hFGood hDerivZero9 fun D hD y => ?_
  refine kill D hD (fun α => ?_) (gen D hD).2 y
  rw [← ((specializeParams4 n L F).2.2.2.2.2.2.2.2.2 k D).1, (gen D hD).1]
  simp

end SmoothHypersurfaces2
