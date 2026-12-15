/- Reading edition
Proves congruence of place-indexed cutoff sums, evaluation of a coefficient polynomial and
its derivative, specialization of tangent minors, and assembles these into the large
tangent score exceptionality statement.
-/

module
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.P.PolynomialNormAndCoefficientBounds
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Arithmetic.T.TangentMinorsOverGeneratedFields
public import P.Arithmetic.T.TangentSpecializationByUniqueness
public import P.Arithmetic.T.TangentUniquenessFromJacobian
public import P.Arithmetic.J.JacobianNonvanishingUnderSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Compatibility
namespace ExceptionalOfLargePlaceLogJacobianSum
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
open Fintype (card)

section Point
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

theorem mem_and_val_mul {p q : K} (hp : p ∈ z.A) (hq : q ∈ z.A) : z.val (p * q) = z.val p * z.val q := by
  rw [TangentSpecialization.val_eq_phi_of_mem15 z hp, TangentSpecialization.val_eq_phi_of_mem15 z hq,
    TangentSpecialization.val_eq_phi_of_mem15 z (z.A.mul_mem hp hq)]
  exact z.φ.map_mul ⟨p, hp⟩ ⟨q, hq⟩

theorem val_one2 : z.val 1 = 1 := by
  rw [TangentSpecialization.val_eq_phi_of_mem15 z z.A.one_mem]
  exact z.φ.map_one

theorem eq_zero_of_val_eq_zero_of_inv_mem {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) (h : z.val p = 0) : p = 0 := by
  by_contra hNonzero
  have := mem_and_val_mul z hp hi
  rw [mul_inv_cancel₀ hNonzero, val_one2, h, zero_mul] at this
  exact one_ne_zero this

theorem val_inv_of_inv_mem {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) : z.val p⁻¹ = (z.val p)⁻¹ := by
  by_cases h0 : p = 0
  · subst h0
    have h0 : z.val (0 : K) = 0 := by
      rw [TangentSpecialization.val_eq_phi_of_mem15 z z.A.zero_mem]
      exact z.φ.map_zero
    rw [inv_zero, h0, inv_zero]
  · have := mem_and_val_mul z hp hi
    rw [mul_inv_cancel₀ h0, val_one2] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)


theorem val_zero2 : z.val 0 = 0 := by
  rw [TangentSpecialization.val_eq_phi_of_mem15 z z.A.zero_mem]
  exact z.φ.map_zero

end Point

theorem cutoffSum_congr {F B B' ι ι' : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (j' : B' → F) (u' : B' → ι' → F)
    (a' : InfinitePlace F → B') (b' : FinitePlace F → B') (ha : ∀ w, j (a w) = j' (a' w))
    (hb : ∀ w, j (b w) = j' (b' w)) (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    placeLogSum j u a b = placeLogSum j' u' a' b' := by
  unfold placeLogSum
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha w]
  · refine finsum_congr fun w => ?_
    rw [hb w]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hu w).1 h1) h2
    · exact absurd ((hu w).2 h2) h1
    · rfl


theorem bounded_mono2 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded2 e P) : Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem alg_of_size_mono3 {τ K : Type} [CommRing K] {y : τ → K} {p : K} {e e' : ℕ} (h : e ≤ e')
    (hp : AlgOfSize2 e y p) : AlgOfSize2 e' y p := by
  obtain ⟨P, hP0, hPb, hPe⟩ := hp
  exact ⟨P, hP0, bounded_mono2 h hPb, hPe⟩

theorem ht_nonneg {F : Type} [Field F] [NumberField F] (p : F) : 0 ≤ ht p :=
  div_nonneg (Height.zero_le_logHeight₁ p) (Nat.cast_nonneg _)

def coordinateGeneratingPolynomial {ι : Type} (n : ℕ) (α : Fin n → ι) : MvPolynomial (ι ⊕ Unit) ℤ :=
  ∑ k : Fin n, X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)

theorem bounded_coordinate_generating_polynomial {ι : Type} (n : ℕ) (α : Fin n → ι) : Bounded2 (n + n) (coordinateGeneratingPolynomial n α) := by
  obtain ⟨-, -, hX, -⟩ := polynomial_bound_properties2 (ι ⊕ Unit) (Fin n) 0 0 0 0
  have hPointwise : ∀ k : Fin n, Bounded2 n (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ) : MvPolynomial (ι ⊕ Unit) ℤ) := by
    intro k
    obtain ⟨-, -, -, -, -, -, -, hPowBound8, -⟩ := polynomial_bound_properties2 (ι ⊕ Unit) (Fin n) 1 0 (X (.inr ())) 0
    obtain ⟨-, -, -, -, -, -, hmul, -⟩ :=
      polynomial_bound_properties2 (ι ⊕ Unit) (Fin n) 1 ((k : ℕ) * 1) (X (.inl (α k))) (X (.inr ()) ^ (k : ℕ))
    obtain ⟨hmono, -⟩ := polynomial_bound_properties2 (ι ⊕ Unit) (Fin n) (1 + (k : ℕ) * 1) n
      (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)) 0
    exact hmono (by have := k.2; omega) (hmul (hX _) (hPowBound8 (hX _) k))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := polynomial_bound_properties2 (ι ⊕ Unit) (Fin n) n 0 0 0
  have := (hsum Finset.univ _ fun k _ => hPointwise k).1
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem coeffPoly_eval_and_derivative {ι F : Type} [Field F] [CharZero F] (P : Polynomial ℚ) (n : ℕ) (hn : P.natDegree < n)
    (α : Fin n → ι)
    (c : ι → F) (hc : ∀ k, c (α k) = (P.coeff k : F)) (t : F) :
    aeval (Sum.elim c fun _ : Unit => t) (coordinateGeneratingPolynomial n α) = Polynomial.aeval t P ∧
      aeval (Sum.elim c fun _ : Unit => t) (pderiv (.inr ()) (coordinateGeneratingPolynomial n α)) =
        Polynomial.aeval t (Polynomial.derivative P) := by
  constructor
  · rw [Polynomial.aeval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • t ^ i)]
    simp [coordinateGeneratingPolynomial, hc, Algebra.smul_def]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) n
        ((Polynomial.natDegree_map_le).trans_lt hn),
      ← Fin.sum_univ_eq_sum_range (fun i => (P.map (algebraMap ℚ F)).coeff i * (i : F) * t ^ (i - 1))]
    simp [coordinateGeneratingPolynomial, hc, mul_assoc]

theorem tangentLogMinor_specialize {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : RationalPoint2 K F)
    (x' : ι → K) (v' : σ → ι → K) (x : ι → F) (v : σ → ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hxi : ∀ l, (x' l)⁻¹ ∈ z.A) (hWitness : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l) (I : σ → ι) :
    tangentLogMinor x' v' I ∈ z.A ∧ z.val (tangentLogMinor x' v' I) = tangentLogMinor x v I := by
  set W : σ × σ → K := fun p => v' p.1 (I p.2) / x' (I p.2)
  have hW : ∀ p, W p ∈ z.A ∧ z.val (W p) = v p.1 (I p.2) / x (I p.2) := fun p => by
    simp only [W, div_eq_mul_inv]
    refine ⟨z.A.mul_mem (hWitness _ _).1 (hxi _), ?_⟩
    rw [mem_and_val_mul z (hWitness _ _).1 (hxi _), val_inv_of_inv_mem z (hx _).1 (hxi _), (hWitness _ _).2, (hx _).2]
  have h := TangentSpecialization.aeval_mem_and_val_eq2 z W _ hW
    (Matrix.of fun s t => (X (s, t) : MvPolynomial (σ × σ) ℤ)).det
  rw [JacobianSpecialization.aeval_det3, JacobianSpecialization.aeval_det3] at h
  simpa [tangentLogMinor, W] using h

theorem exists_tangent_basis_of_jacobian_ne_zero (hTB : Field.CharZeroFieldReduction) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K)
    (hzero' : ∀ i, aeval x' (ρ i) = 0) (hdet' : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x' ∘ .inl)) :
    ∃ (v' : σ → σ ⊕ ν → K) (shiftDerivation : Basis (Fin (card σ)) (gen x') (Derivation ℚ (gen x') (gen x'))),
      IsTangentData ρ x' v' ∧ ∀ I : σ → σ ⊕ ν, algebraMap (gen x') K
        (logJacobianDet shiftDerivation (GeneratedFieldTangentMinors.restrict2 x' ∘ I ∘ (Fintype.equivFin σ).symm)) = tangentLogMinor x' v' I := by
  open GeneratedFieldTangentMinors in
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := restrict2 x'
  have hcomp : ι ∘ x₀ = x' := algebraMap_comp_restrict x'
  have hRealization : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [map_aeval_int, hcomp]
  have hZeroTerm : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [hRealization, hzero', map_zero])
  have hDetAux4 : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [hRealization]
  have hAlgIndep10 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨shiftDerivation, hDerivative⟩ := hTB σ ν (gen x') ρ x₀ (gen_restrict_eq_top x') hZeroTerm hDetAux4 hAlgIndep10
  obtain ⟨-, -, hδ, hsum⟩ := hDerivative
  refine ⟨fun s l => ι (shiftDerivation s (x₀ l)), shiftDerivation.reindex (Fintype.equivFin σ), ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩,
    fun I => ?_⟩
  · have h := hδ s t
    simp only at h ⊢
    rw [h]
    split_ifs <;> simp
  · have := congrArg ι (hsum s i)
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hRealization]
  · rw [logJacobianDet, RingHom.map_det, tangentLogMinor, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Basis.reindex_apply, Function.comp_apply, map_div₀]
    rfl

end ExceptionalOfLargePlaceLogJacobianSum

open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep ExceptionalOfLargePlaceLogJacobianSum
open Fintype (card)

theorem exceptional_of_large_tangent_score_holds : TangentExceptionalnessOfCutoff := by
  classical
  intro hDAux6 hBase2 hMin hTB G G₁ H G' hALe additionLawsExistIff hPowLeT hTE hFieldRestriction hAdjoin4 g σ ν _ _ _ _ ρ hcard hρ F _ _ hdeg x v a b hT
    hS hajNe hJ6 hNoPair
  obtain ⟨hLBound2, hGH, hL2⟩ := hALe
  have hG : Good G := hLBound2.1
  have hH : Good H := hL2.1
  have hGHAux : ∀ k c, G^[k] c ≤ H^[k] c := fun k c =>
    hG.1.iterate_le_of_le (fun c => (hG.iterate_growth_le_tower (i := 1) (j := 99) (by norm_num) le_rfl).trans
      ((hLBound2.2 c).trans (hGH c))) k c
  set g₀ := 2 * (g + 1) * (g + 1) with hGZeroEq
  have hg₀ : g₀ ≤ H^[3] g := by
    have h1 : g + 1 ≤ H^[1] g := hH.lowerTail g
    have h2 : 2 ≤ H^[1] g := le_trans (by omega) (hH.add_two_le_growth g)
    exact hH.val_prod_le_add (hH.val_prod_le_add h2 h1) (hH.up h1 (by norm_num))
  have hGZeroImageLe : H g₀ ≤ H^[4] g := hH.growth_le_step hg₀
  set S : ℝ := ∑ l, ht (x l) with hSDef
  have hCompat3 : (H g₀ : ℝ) ≤ S :=
    le_trans (by exact_mod_cast (hH.up hGZeroImageLe (by norm_num : 4 ≤ 99)).trans (hL2.2 g)) hS
  have hS1 : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast (by have := hH.add_two_le_growth g₀; omega : 1 ≤ H g₀)) hCompat3
  have hxS : ∀ l, ht (x l) ≤ S := fun l =>
    Finset.single_le_sum (f := fun l => ht (x l)) (fun l _ => ht_nonneg _) (Finset.mem_univ l)
  have hMapEq15 : card σ ≤ g := by have := hcard; rw [Fintype.card_sum] at this; omega
  let ω : (σ ⊕ ν) × Fin (g + 1) → ℚ := fun t => (minpoly ℚ (x t.1)).coeff t.2
  have hτ : card ((σ ⊕ ν) × Fin (g + 1)) ≤ g₀ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_right (g + 1) hcard
    nlinarith
  have hω : ∀ t, ht (ω t) ≤ g₀ * S := by
    intro t
    have h := hMin F (x t.1) t.2
    have hd : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hdeg
    have hx0 := ht_nonneg (x t.1)
    have hxt := hxS t.1
    have hGZeroCast : (g₀ : ℝ) = 2 * (g + 1) * (g + 1) := by push_cast [hGZeroEq]; ring
    have hgr : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    calc ht (ω t) ≤ finrank ℚ F * (ht (x t.1) + 1) := h
      _ ≤ g * (S + 1) := mul_le_mul hd (by linarith) (by linarith) hgr
      _ ≤ g * (2 * S) := mul_le_mul_of_nonneg_left (by linarith) hgr
      _ ≤ g₀ * S := by
        have h2 : (g : ℝ) * 2 ≤ 2 * (g + 1) * (g + 1) := by nlinarith
        rw [hGZeroCast]
        nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ S)]
  obtain ⟨X₀, hXZero2⟩ := hBase2
  obtain ⟨X, -, g₁, ⟨α, hα, -⟩, hAdjoinSpec2, hg₁, hX⟩ := hAdjoin4 X₀ g₀ S _ ω hτ hω (hXZero2 H g₀ S hCompat3)
  have hgLeG1 : g ≤ g₁ := le_trans (by nlinarith) hAdjoinSpec2
  have hGOneLe : g₁ ≤ H^[4] g := hg₁.trans hGZeroImageLe
  have hbound : ∀ k ≤ 95, G^[k] g₁ ≤ G' g := fun k hk =>
    (hGHAux k g₁).trans ((hH.1.iterate k hGOneLe).trans (by
      rw [← Function.iterate_add_apply]
      exact (hH.iterate_growth_le_tower (by omega) le_rfl).trans (hL2.2 g)))
  have hXs : X.Size2 g₁ := hX.1
  have hxDegree : ∀ l, (minpoly ℚ (x l)).natDegree < g + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx := fun l => coeffPoly_eval_and_derivative (minpoly ℚ (x l)) (g + 1) (hxDegree l) (fun k => α (l, k))
    (fun k => ((X.z.val (X.w k) : ℚ) : F)) (fun k => by rw [hα]) (x l)
  obtain ⟨K₁, _, _, _, 𝒯, x', z, hOver, hD, hx', hVal2, hgen⟩ := hTE X g₁ (σ ⊕ ν) F x
    (fun l => coordinateGeneratingPolynomial (g + 1) fun k => α (l, k)) hXs
    (fun l => bounded_mono2 (by nlinarith) (bounded_coordinate_generating_polynomial _ _))
    (fun l => ⟨(hfx l).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l).2]
      exact Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l))
        (minpoly.aeval ℚ (x l))⟩) (hcard.trans hgLeG1)
  set g₂ := G^[3] g₁
  have hEvent : ∀ k, k ≤ 96 → X.StronglyAdmissible G (G^[k] g₁) S := fun k hk =>
    hDAux6 G G₁ X g₁ (G^[k] g₁) k S hG (hG.le_growth_iterate k g₁) le_rfl
      (fun c _ => (hG.iterate_growth_le_tower (by omega) le_rfl).trans (hLBound2.2 c)) hX
  have hX₂ : X.StronglyAdmissible G g₂ S := hEvent 3 (by norm_num)
  have hNonzero : ¬ Exceptional2 (G (G g₂)) (X.z.val ∘ X.y) := by
    obtain ⟨-, -, g', -, -, hExit⟩ := hEvent 4 (by norm_num)
    exact fun h => hExit (Or.inl h)
  have hRepr2 : ContainsAlgebraicElementsOfSize (G g₂) (algebraMap X.K K₁ ∘ X.y) z :=
    (hgen (G g₂) (hG.le_growth_iterate 4 g₁)).resolve_left hNonzero
  have hyAlgIndep : AlgebraicIndependent ℚ (algebraMap X.K K₁ ∘ X.y) :=
    hXs.indep.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective
  let E : IndependentParameterField := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y, hyAlgIndep⟩
  have hECard2 : card E.τ ≤ g₁ := by have := hXs.card_le; change card (Fin X.m ⊕ Fin X.s) ≤ g₁; omega
  have hsx : ∀ l, AlgOfSize2 (G g₁) E.y (x' l) := fun l => (hx' l).1
  have hInvSpec2 : ∀ l, AlgOfSize2 (G (G g₁)) E.y (x' l)⁻¹ := fun l =>
    (additionLawsExistIff.1 E (G g₁) _ _ (hsx l) (hsx l)).2.2.2.1
  have hBase4 : Bounded2 (G g₁) (1 : MvPolynomial (σ ⊕ ν) ℤ) := by
    have := (polynomial_bound_properties2 (σ ⊕ ν) Unit (G g₁) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
    rwa [map_one] at this
  have hr : ∀ i, AlgOfSize2 (G (G g₁)) E.y (aeval x' (ρ i)) := fun i =>
    (additionLawsExistIff.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx
      ⟨ρ i, 1, bounded_mono2 (hgLeG1.trans (hG.le_growth_iterate 1 g₁)) (hρ i), hBase4, by simp, by simp⟩
  have hri : ∀ i, AlgOfSize2 (G (G (G g₁))) E.y (aeval x' (ρ i))⁻¹ := fun i =>
    (additionLawsExistIff.1 E _ _ _ (hr i) (hr i)).2.2.2.1
  have hmem : ∀ (k : ℕ) (p : K₁), k ≤ 4 → AlgOfSize2 (G^[k] g₁) E.y p → p ∈ z.A := fun k p hk hp =>
    hRepr2 p (alg_of_size_mono3 (hG.iterate_growth_le_tower (i := k) (j := 4) hk le_rfl) hp)
  have hxA : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l := fun l => ⟨hmem 1 _ (by norm_num) (hsx l), (hx' l).2⟩
  have hXInvMem : ∀ l, (x' l)⁻¹ ∈ z.A := fun l => hmem 2 _ (by norm_num) (hInvSpec2 l)
  have hzero' : ∀ i, aeval x' (ρ i) = 0 := fun i =>
    eq_zero_of_val_eq_zero_of_inv_mem z (TangentSpecialization.aeval_mem_and_val_eq2 z x' x hxA (ρ i)).1 (hmem 3 _ (by norm_num) (hri i))
      (by rw [(TangentSpecialization.aeval_mem_and_val_eq2 z x' x hxA (ρ i)).2, hT.1 i])
  have hspec : Specialises2 x' x := fun p hp => by
    rw [← (TangentSpecialization.aeval_mem_and_val_eq2 z x' x hxA p).2, hp, val_zero2]
  have hdet' := jacobian_ne_zero_of_specialization σ ν K₁ F ρ x' x hspec hT.2.1
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · obtain ⟨P, hP0, hPb, hPx⟩ := additionLawsExistIff.2.2.1 E (G g₁) σ (x' ∘ .inl)
      ⟨hECard2.trans (hG.le_growth_iterate 1 g₁), hMapEq15.trans (hgLeG1.trans (hG.le_growth_iterate 1 g₁)), fun l => hsx _⟩ hind
    refine ⟨P, hP0, bounded_mono2 (hbound 2 (by norm_num)) hPb, ?_⟩
    have := (TangentSpecialization.aeval_mem_and_val_eq2 z (x' ∘ .inl) (x ∘ .inl) (fun l => hxA _) P).2
    rw [hPx, val_zero2] at this
    exact this.symm
  exfalso
  obtain ⟨v', shiftDerivation, hTangent3, hlog⟩ := exists_tangent_basis_of_jacobian_ne_zero hTB ρ x' hzero' hdet' hind
  obtain ⟨-, hvAux, hjValLeOne⟩ := hPowLeT g₁ σ ν K₁ ρ x' v' (hcard.trans hgLeG1) (fun i => bounded_mono2 hgLeG1 (hρ i)) hTangent3
  have hSqrtPos : ∀ s l, AlgOfSize2 (G (G g₁)) E.y (v' s l) := fun s l =>
    (additionLawsExistIff.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (hvAux s l)
  have hsj : ∀ I, AlgOfSize2 (G (G g₁)) E.y (tangentLogMinor x' v' I) := fun I =>
    (additionLawsExistIff.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (hjValLeOne I)
  have hvAux7 : ∀ s l, v' s l ∈ z.A := fun s l => hmem 2 _ (by norm_num) (hSqrtPos s l)
  have hVEq := tangent_specialization_of_uniqueness tangent_uniqueness σ ν K₁ F ρ z x' v' x v hTangent3 hT hxA hvAux7
  have hIndexJ := fun I => tangentLogMinor_specialize z x' v' x v hxA hXInvMem (fun s l => ⟨hvAux7 s l, hVEq s l⟩) I
  let B := {I : σ → σ ⊕ ν // tangentLogMinor x v I ≠ 0}
  let u : B → Fin (card σ) → gen x' := fun β => GeneratedFieldTangentMinors.restrict2 x' ∘ β.1 ∘ (Fintype.equivFin σ).symm
  have hCard9 : card σ + card (σ ⊕ ν) + card B ≤ g₂ := by
    have hB : card B ≤ G^[1] g₁ := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_fun]
      calc card (σ ⊕ ν) ^ card σ ≤ (g + 2) ^ (g + 2) :=
            (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ G g₁ := hG.1 hgLeG1
    have h2 : card σ + card (σ ⊕ ν) ≤ G^[1] g₁ :=
      hG.val_add_le (i := 0) (hMapEq15.trans hgLeG1) (hcard.trans hgLeG1)
    exact hG.up (hG.val_add_le h2 hB) (by norm_num)
  have hle : ∀ {k p}, k ≤ 3 → AlgOfSize2 (G^[k] g₁) E.y p → AlgOfSize2 g₂ E.y p := fun hk hp =>
    alg_of_size_mono3 (hG.iterate_growth_le_tower hk le_rfl) hp
  have hfr := hFieldRestriction X g₂ S K₁ 𝒯 (gen x') (σ ⊕ ν) (algebraMap (gen x') K₁) (GeneratedFieldTangentMinors.restrict2 x')
    (card σ) shiftDerivation B u hX₂ hOver hD (GeneratedFieldTangentMinors.gen_restrict_eq_top x') hCard9
    (fun l => hle (k := 1) (by norm_num) (hsx l)) (fun β k => hle (k := 1) (by norm_num) (hsx _))
    (fun β => ⟨fun h0 => β.2 (by
        have h := (hIndexJ β.1).2
        rw [← hlog β.1] at h
        change z.val (algebraMap (gen x') K₁ (logJacobianDet shiftDerivation (u β))) = _ at h
        rw [h0, map_zero, val_zero2] at h
        exact h.symm), by
      change AlgOfSize2 g₂ E.y (algebraMap (gen x') K₁ (logJacobianDet shiftDerivation (GeneratedFieldTangentMinors.restrict2 x' ∘ β.1 ∘ _)))
      rw [hlog β.1]
      exact hle (k := 2) (by norm_num) (hsj _)⟩)
    F z hRepr2 (fun y hy => (hVal2 y hy).2) (fun w => ⟨a w, hajNe w⟩) (fun w => ⟨b w, hJ6 w⟩)
  have heq : placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b =
      placeLogSum (fun β => z.val (algebraMap (gen x') K₁ (logJacobianDet shiftDerivation (u β))))
        (fun β k => z.val (algebraMap (gen x') K₁ (u β k))) (fun w => ⟨a w, hajNe w⟩) (fun w => ⟨b w, hJ6 w⟩) := by
    refine cutoffSum_congr _ _ _ _ _ _ _ _ (fun w => ?_) (fun w => ?_) (fun w => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩)
    · change _ = z.val (algebraMap (gen x') K₁ (logJacobianDet shiftDerivation (GeneratedFieldTangentMinors.restrict2 x' ∘ a w ∘ _)))
      rw [hlog, (hIndexJ _).2]
    · change _ = z.val (algebraMap (gen x') K₁ (logJacobianDet shiftDerivation (GeneratedFieldTangentMinors.restrict2 x' ∘ b w ∘ _)))
      rw [hlog, (hIndexJ _).2]
    · refine ⟨Fintype.equivFin σ i, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm (Fintype.equivFin σ i))))) ≠ 1
      rwa [Equiv.symm_apply_apply, (hx' _).2]
    · refine ⟨(Fintype.equivFin σ).symm k, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm k)))) ≠ 1 at hk
      rwa [(hx' _).2] at hk
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ l, logHeight₁ (x l) = finrank ℚ F * S := by
    rw [hSDef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ht, mul_div_cancel₀ _ hd.ne']
  have hg₂ : (g : ℝ) ≤ g₂ := by exact_mod_cast hgLeG1.trans (hG.le_growth_iterate 3 g₁)
  have h1 : (1 : ℝ) / ((g₂ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hDLe4 : 0 ≤ (finrank ℚ F : ℝ) * S := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hDLe4
  rw [heq, hsum] at hNoPair
  have h3 : (finrank ℚ F : ℝ) * (S / ((g₂ : ℝ) + 1)) = finrank ℚ F * S * (1 / ((g₂ : ℝ) + 1)) := by ring
  nlinarith

end ArithmeticCore.V.Main7.Compatibility
