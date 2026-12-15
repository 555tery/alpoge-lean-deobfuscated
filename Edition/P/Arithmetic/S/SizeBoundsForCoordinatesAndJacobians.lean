/- Reading edition
Combines product, inverse and integer cast closure of the size predicate to show
coordinates, ratios, unit elements, Jacobians and form values all have bounded size after
six growth iterations.
-/

module
public import P.Arithmetic.B.BoundedSizePairPackage

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.AbcCriteria

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem le_growth22 (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem bounded_mono155 {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded2 e Q)
    (he : e ≤ e') : Bounded2 e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {e e' : ℕ}
    (h : AlgOfSize2 e y a) (he : e ≤ e') : AlgOfSize2 e' y a := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono155 hb he, hz⟩

private theorem bounded_one {σ : Type} (e : ℕ) : Bounded2 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem alg_of_size_mul (hS : Size2.BoxEstimates G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a b : P.K} (ha : AlgOfSize2 e (P.x ∘ T) a) (hb : AlgOfSize2 e (P.x ∘ T) b) :
    AlgOfSize2 (G e) (P.x ∘ T) (a * b) :=
  (hS.1 (coordinateParameterField P T hind) e a b ha hb).2.1

private theorem alg_of_size_inv (hS : Size2.BoxEstimates G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : AlgOfSize2 e (P.x ∘ T) a) : AlgOfSize2 (G e) (P.x ∘ T) a⁻¹ :=
  (hS.1 (coordinateParameterField P T hind) e a a ha ha).2.2.2.1

private theorem alg_of_size_int_cast (hS : Size2.BoxEstimates G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : AlgOfSize2 e (P.x ∘ T) a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ e) :
    AlgOfSize2 (G e) (P.x ∘ T) (m : P.K) :=
  (hS.1 (coordinateParameterField P T hind) e a a ha ha).2.2.2.2.2 m hm

theorem log_jacobian_eq_inv_prod_of_dual (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) :
    P.logJacobian2 (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := by
  classical
  have hM : (Matrix.of fun i j => P.shiftDerivation j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hD i i]
    · simp [hD i j, h]
  rw [Pair.logJacobian2, hM, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem alg_of_size_coordinates_jacobians (hG : Good G) (hS : Size2.BoxEstimates G) (hP : PairBounded2 g P T)
    (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) {t : ℕ} (u : Fin t → P.K) (hu : ∀ l, QuotOfSize2 g P.x (u l)) :
    (∀ b, AlgOfSize2 (G^[6] g) (P.x ∘ T) (P.x b) ∧ AlgOfSize2 (G^[6] g) (P.x ∘ T) (P.x b)⁻¹) ∧
    (∀ i b, AlgOfSize2 (G^[6] g) (P.x ∘ T) (P.x i / P.x b)) ∧
    (∀ l, AlgOfSize2 (G^[6] g) (P.x ∘ T) (u l) ∧ AlgOfSize2 (G^[6] g) (P.x ∘ T) (u l)⁻¹) ∧
    (∀ I I' : Fin P.n → Fin t, AlgOfSize2 (G^[6] g) (P.x ∘ T) (P.logJacobian2 (u ∘ I)) ∧
      AlgOfSize2 (G^[6] g) (P.x ∘ T) (P.logJacobian2 (u ∘ I))⁻¹ ∧
      AlgOfSize2 (G^[6] g) (P.x ∘ T) (P.logJacobian2 (u ∘ I') / P.logJacobian2 (u ∘ I))) ∧
    ∀ j b, AlgOfSize2 (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
      AlgOfSize2 (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ := by
  classical
  obtain ⟨hMr, hind, hx, hg⟩ := hP
  have hT : Function.Injective T := Function.Injective.of_comp hind.injective
  have hMBound7 : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hT
  have hr : 0 < P.r := by obtain ⟨j, -⟩ := P.proper; exact Fin.pos j
  have h0 : g ≤ G g := le_growth22 hG g
  have h1 : G g ≤ G^[2] g := le_growth22 hG _
  have h2 : G^[2] g ≤ G^[3] g := le_growth22 hG _
  have h3 : G^[3] g ≤ G^[4] g := le_growth22 hG _
  have h4 : G^[4] g ≤ G^[5] g := le_growth22 hG _
  have h5 : G^[5] g ≤ G^[6] g := le_growth22 hG _
  have hn : P.n ≤ G g := by omega
  have hx1 : ∀ b, AlgOfSize2 (G g) (P.x ∘ T) (P.x b) := fun b => alg_of_size_mono2 (hx b) h0
  have hxi : ∀ b, AlgOfSize2 (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => alg_of_size_inv hS hind (hx b)
  have hwAux7 : ∀ i b, AlgOfSize2 (G^[2] g) (P.x ∘ T) (P.x i / P.x b) := fun i b => by
    rw [div_eq_mul_inv]; exact alg_of_size_mul hS hind (hx1 i) (hxi b)
  have hu1 : ∀ l, AlgOfSize2 (G g) (P.x ∘ T) (u l) := fun l =>
    (hS.2.1 (coordinateParameterField P T hind) g (Fin (P.M + 1))).1 P.x (u l) hx (hu l)
  have hui : ∀ l, AlgOfSize2 (G^[2] g) (P.x ∘ T) (u l)⁻¹ := fun l => alg_of_size_inv hS hind (hu1 l)
  have hFrameCond :
      ∀ j, (coordinateParameterField P T hind).StructuralData (G g) (fun i => P.shiftDerivation j ((coordinateParameterField P T hind).y i)) := by
    intro j
    refine ⟨?_, (Fintype.card_fin P.n).le.trans hn, fun l => ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      rw [Fintype.card_fin]; exact hn
    change AlgOfSize2 (G g) (P.x ∘ T) (P.shiftDerivation j (P.x (T l)))
    rw [hD l j]
    split_ifs
    · simpa using alg_of_size_int_cast hS hind (hx 0) 1 (by simpa using Nat.one_le_two_pow)
    · simpa using alg_of_size_int_cast hS hind (hx 0) 0 (by simp)
  have hdu : ∀ j l, AlgOfSize2 (G^[2] g) (P.x ∘ T) (P.shiftDerivation j (u l)) := fun j l =>
    hS.2.2.2.2.2.2.2.1 (coordinateParameterField P T hind) (G g) (P.shiftDerivation j) (u l) (hFrameCond j) (hu1 l)
  have hEntryBound : ∀ (I : Fin P.n → Fin t) i j,
      AlgOfSize2 (G^[3] g) (P.x ∘ T) (P.shiftDerivation j ((u ∘ I) i) / (u ∘ I) i) := fun I i j => by
    rw [div_eq_mul_inv]; exact alg_of_size_mul hS hind (hdu j _) (hui _)
  have hJac : ∀ I : Fin P.n → Fin t, AlgOfSize2 (G^[4] g) (P.x ∘ T) (P.logJacobian2 (u ∘ I)) :=
    fun I => (hS.2.1 (coordinateParameterField P T hind) (G^[3] g) (Fin P.n)).2 _
      (by rw [Fintype.card_fin]; omega) (fun i j => hEntryBound I i j)
  have hInvJacobianAlg : ∀ I : Fin P.n → Fin t, AlgOfSize2 (G^[5] g) (P.x ∘ T) (P.logJacobian2 (u ∘ I))⁻¹ :=
    fun I => alg_of_size_inv hS hind (hJac I)
  have hEvalEq6 : ∀ j b, AlgOfSize2 (G^[3] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) :=
    fun j b => (hS.2.1 (coordinateParameterField P T hind) (G^[2] g) (Fin (P.M + 1))).1 (fun i => P.x i / P.x b) _
      (fun i => hwAux7 i b)
      ⟨P.g j, 1, bounded_mono155 (hg j) (by omega), bounded_one _, by simp,
        by rw [map_one]; exact one_mul _⟩
  have hInvEvalAlg : ∀ j b, AlgOfSize2 (G^[4] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ :=
    fun j b => alg_of_size_inv hS hind (hEvalEq6 j b)
  refine ⟨fun b => ⟨alg_of_size_mono2 (hx b) (by omega), alg_of_size_mono2 (hxi b) (by omega)⟩,
    fun i b => alg_of_size_mono2 (hwAux7 i b) (by omega),
    fun l => ⟨alg_of_size_mono2 (hu1 l) (by omega), alg_of_size_mono2 (hui l) (by omega)⟩,
    fun I I' => ⟨alg_of_size_mono2 (hJac I) (by omega), alg_of_size_mono2 (hInvJacobianAlg I) (by omega), ?_⟩,
    fun j b => ⟨alg_of_size_mono2 (hEvalEq6 j b) (by omega),
      alg_of_size_mono2 (hInvEvalAlg j b) (by omega)⟩⟩
  rw [div_eq_mul_inv]
  exact alg_of_size_mul hS hind (alg_of_size_mono2 (hJac I') h4) (hInvJacobianAlg I)

end ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
