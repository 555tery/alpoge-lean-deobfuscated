/- Reading edition
Shows that derivations vanishing on selected coordinates of a bounded pair vanish
identically and proves the corresponding logarithmic Jacobian is nonzero.
-/

module
public import P.Vojta.A.ArithmeticHeightConjectureForms

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.LangVojtaReduction
open StatementData ArithmeticCore.V ArithmeticCore.V.Vojta MvPolynomial

variable {K : Type} [Field K] [CharZero K]

def derivationOverIntermediateField2 (L : IntermediateField ℚ K) (D : Derivation ℚ K K) (hD : ∀ l : L, D l = 0) :
    Derivation L K K where
  toFun := D
  map_add' := D.map_add
  map_smul' l a := by
    simp only [Algebra.smul_def, RingHom.id_apply, IntermediateField.algebraMap_apply,
      D.leibniz, hD l, Algebra.algebraMap_self, mul_zero, add_zero]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem derivation_eq_zero_of_is_algebraic4 (L : IntermediateField ℚ K) (D : Derivation ℚ K K)
    (hD : ∀ l : L, D l = 0) {a : K} (ha : IsAlgebraic L a) : D a = 0 := by
  set D' := derivationOverIntermediateField2 L D hD
  have h0 : Polynomial.aeval a (minpoly L a) = 0 := minpoly.aeval L a
  have hD' := D'.map_aeval (minpoly L a) a
  rw [h0, map_zero, smul_eq_mul] at hD'
  have hNonzero := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero h0
  exact (mul_eq_zero.mp hD'.symm).resolve_left hNonzero

theorem derivation_zero_on_adjoin {ι : Type} (x : ι → K) (D : Derivation ℚ K K)
    (hD : ∀ i, D (x i) = 0) :
    ∀ l : IntermediateField.adjoin ℚ (Set.range x), D l = 0 := by
  let ker : IntermediateField ℚ K :=
    { carrier := {a | D a = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a * b) = 0
        rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := D.map_one_eq_zero
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero D
      algebraMap_mem' := fun r => D.map_algebraMap r
      inv_mem' := fun a (ha : D a = 0) => by
        change D a⁻¹ = 0
        rw [Derivation.leibniz_inv, ha, smul_zero] }
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ ker :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hD i)
  exact fun l => hle l.2

theorem is_algebraic_of_exceptional_cons {ι : Type} {x : ι → K} (hx : AlgebraicIndependent ℚ x) {a : K}
    {e : ℕ} (ha : Exceptional2 e fun o : Option ι => o.elim a x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) a := by
  obtain ⟨H, hHNonneg, -, hH⟩ := ha
  have hOneLe : ¬ AlgebraicIndependent ℚ fun o : Option ι => o.elim a x := by
    intro hind
    have hMapEq12 : map (Int.castRingHom ℚ) H ≠ 0 := by
      intro h
      exact hHNonneg (map_injective _ (Int.castRingHom ℚ).injective_int (h.trans (map_zero _).symm))
    refine hMapEq12 (hind.eq_zero_of_aeval_eq_zero _ ?_)
    change aeval _ (map (algebraMap ℤ ℚ) H) = 0
    rw [aeval_map_algebraMap]
    exact hH
  rw [hx.option_iff_transcendental, Transcendental, not_not] at hOneLe
  exact hOneLe.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)

theorem derivation_eq_zero_of_vanish_on_coordinates {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T)
    (D : Derivation ℚ P.K P.K) (hD : ∀ i, D (P.x (T i)) = 0) : D = 0 := by
  have hL := derivation_zero_on_adjoin (P.x ∘ T) D hD
  have hx : ∀ b, D (P.x b) = 0 := fun b =>
    derivation_eq_zero_of_is_algebraic4 _ D hL (is_algebraic_of_exceptional_cons hP.2.1 (hP.2.2.1 b))
  have hK := derivation_zero_on_adjoin P.x D hx
  ext a
  have ha : a ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by rw [P.auxProof]; trivial
  exact hK ⟨a, ha⟩

theorem log_jacobian_ne_zero_of_pair_bounded {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : PairBounded2 g P T) :
    P.logJacobian2 (P.x ∘ T) ≠ 0 := by
  classical
  intro h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  set D : Derivation ℚ P.K P.K := ∑ j, c j • P.shiftDerivation j
  have hDerivDef : ∀ a, D a = ∑ j, c j * P.shiftDerivation j a := by
    intro a
    let ev : Derivation ℚ P.K P.K →+ P.K :=
      { toFun := fun d => d a, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev D = _
    simp only [D, map_sum]
    rfl
  have hD : D = 0 := by
    refine derivation_eq_zero_of_vanish_on_coordinates hP D fun i => ?_
    have hi := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply] at hi
    have hx := P.x_ne (T i)
    rw [hDerivDef]
    have : ∑ j, c j * P.shiftDerivation j (P.x (T i)) =
        P.x (T i) * ∑ j, P.shiftDerivation j (P.x (T i)) / P.x (T i) * c j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    rw [this, hi, mul_zero]
  exact hc0 (funext (Fintype.linearIndependent_iff.mp P.shiftDerivation.linearIndependent c hD))

end ArithmeticCore.EffectiveHeights.LangVojtaReduction
