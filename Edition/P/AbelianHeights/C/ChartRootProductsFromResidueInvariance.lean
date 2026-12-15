/- Reading edition
Combines invariance under changing Witt roots with equal residues and a determinant
construction to obtain uniform chart root product representations for sufficiently large
primes.
-/

module
public import P.AbelianHeights.W.WeightedWittComponentsForRootProducts
public import P.AbelianHeights.W.WittCoordinateReductionIdentities
public import P.AbelianHeights.A.AuxiliaryWittPolynomialDegreeBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AtlasAssembly

variable {𝒞 : Cone} {d₀ d' : ℕ}

private theorem chart_var_not_other_chart {c c' : Bool} {t : AtlasAssembly 𝒞 d₀ d'}
    (h : isCopyCoord c t) (hc : c' ≠ c) : ¬ isCopyCoord c' t := by
  rcases t with ⟨c'', _ | _⟩ | _ <;> (simp_all [isCopyCoord]; try exact fun h' => hc h'.symm)

private def zerothWittCoordIndex (t : AtlasAssembly 𝒞 d₀ d') : CoordIndex (constantDepthTwo 𝒞 d₀ d') :=
  ⟨(t, 0), by simp [constantDepthTwo]⟩

private def homogenizedMonicPoly (K : Type) [CommRing K] (c : Bool) :
    Polynomial (CoordPolynomial K (constantDepthTwo 𝒞 d₀ d')) :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (zerothWittCoordIndex (extMinpolyCoeffCoord c k)) *
    X (zerothWittCoordIndex (den c)) ^ (d' - 1 - (k : ℕ))) * Polynomial.X ^ (k : ℕ)

private def homogenizePoly {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (CoordPolynomial K (constantDepthTwo 𝒞 d₀ d'))) : Polynomial (CoordPolynomial K (constantDepthTwo 𝒞 d₀ d')) :=
  ∑ k ∈ Finset.range (D + 1),
    Polynomial.C (H.coeff k * X (zerothWittCoordIndex (den c)) ^ (D - k)) * Polynomial.X ^ k

private theorem normDet_map {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    resultantDet (c.map f) d (h.map f) = f (resultantDet c d h) := by
  unfold resultantDet
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [quotientMulMatrix, remCoeffs, Matrix.of_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private theorem normDet_eq_leftMulMatrix_det {R : Type*} [CommRing R] {c : Polynomial R}
    (hc : c.Monic)
    {d : ℕ} (hd : c.natDegree = d) (h : Polynomial R) :
    resultantDet c d h = (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis
      (AdjoinRoot.mk c h)).det := by
  subst hd
  have hM : quotientMulMatrix c c.natDegree h =
      Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hc).basis (AdjoinRoot.mk c h) := by
    refine Matrix.ext fun i j => ?_
    erw [Algebra.leftMulMatrix_eq_repr_mul]
    erw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    beta_reduce
    rw [← map_pow, ← map_mul, AdjoinRoot.modByMonicHom_mk, mul_comm]
    rfl
  rw [resultantDet, hM]
  rfl

private theorem det_aeval_eq_prod_eval {L : Type*} [Field L] [IsAlgClosed L] {n : Type*}
    [Fintype n] [DecidableEq n] {d : ℕ} (hn : Fintype.card n = d) (A : Matrix n n L)
    (r : Fin d → L)
    (hA : A.charpoly = ∏ σ, (Polynomial.X - Polynomial.C (r σ))) (h : Polynomial L) :
    (Polynomial.aeval A h).det = ∏ σ, h.eval (r σ) := by
  have hsplit : Polynomial.C h.leadingCoeff *
      (h.roots.map fun β => Polynomial.X - Polynomial.C β).prod = h :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree)
  obtain ⟨a, s, rfl⟩ : ∃ (a : L) (s : Multiset L), h = Polynomial.C a *
      (s.map fun β => Polynomial.X - Polynomial.C β).prod := ⟨_, _, hsplit.symm⟩
  have hβ : ∀ β : L, (A - Polynomial.aeval A (Polynomial.C β)).det =
      ∏ σ, (r σ - β) := by
    intro β
    have h1 := Matrix.eval_charpoly A β
    rw [hA, Polynomial.eval_prod] at h1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
    rw [Polynomial.aeval_C, show algebraMap L (Matrix n n L) β = Matrix.scalar n β from rfl,
      show A - Matrix.scalar n β = -(Matrix.scalar n β - A) by abel, Matrix.det_neg, ← h1, hn,
      show (fun σ => r σ - β) = fun σ => -(β - r σ) by funext σ; ring, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
  clear hsplit
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, Polynomial.aeval_C,
      Polynomial.eval_C, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show algebraMap L (Matrix n n L) a = Matrix.scalar n a from rfl, Matrix.scalar_apply,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, hn]
  | cons β s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, map_mul, Matrix.det_mul, ih,
      map_sub, Polynomial.aeval_X, hβ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

private theorem normDet_split_eq_prod {K : Type*} [Field K] {d : ℕ} (r : Fin d → K)
    (h : Polynomial K) :
    resultantDet (∏ σ, (Polynomial.X - Polynomial.C (r σ))) d h = ∏ σ, h.eval (r σ) := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  have hMonic50 : (∏ σ, (Polynomial.X - Polynomial.C (r σ))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C (r σ)
  rw [← normDet_map _ hMonic50, map_prod]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  set c' := ∏ σ, (Polynomial.X - Polynomial.C (algebraMap K (AlgebraicClosure K) (r σ)))
  have hc' : c'.Monic := Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  have hd : c'.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _]
    simp
  rw [normDet_eq_leftMulMatrix_det hc' hd, ← AdjoinRoot.aeval_eq,
    ← Polynomial.aeval_algHom_apply,
    det_aeval_eq_prod_eval (by simp [hd]) _ (fun σ => algebraMap K (AlgebraicClosure K) (r σ))]
  · simp only [Polynomial.eval_map, Polynomial.eval₂_hom]
  · rw [← AdjoinRoot.powerBasis'_gen hc', charpoly_leftMulMatrix,
      AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hc'.ne_zero, hc'.leadingCoeff, inv_one,
      map_one, mul_one]

private theorem exists_witt_polynomial_for_large_primes (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ) :
    ∃ a₁ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsAdmissibleForms p g e b P →
      ∀ c : Bool, ∃ H : Polynomial (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d')),
        H.natDegree ≤ p * a₁ ∧ (∀ k, ∀ v ∈ (H.coeff k).vars, InComponent c v.1.1) ∧
        ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
          (ρ : WittVector p S),
          (∀ i, evalAtPoint3 x
            (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i) = 0) →
          IsUnit ((x (den c)).coeff 0) →
          ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).eval ρ = 0 →
          (x (den c)).coeff 0 ^ (p * a₁) * rootContribution g a b a₀ c P x ρ =
            (H.map (ev (PrimeCoordinates.PrimeFieldClosure p) _ x).toRingHom).eval (ρ.coeff 0) := by
  obtain ⟨a₁, ha₁⟩ := exists_aux_witt_variable_degree_bound 𝒞 d₀ d' g e b a
  refine ⟨a₁, 0, fun p _ _ hab P hP c => ?_⟩
  obtain ⟨H, hIndexWeightEq, hWitness, hH⟩ := exists_cleared_univariate_witt_poly c (p * a₁)
    (wittWeightedPower (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (PrimeCoordinates.PrimeFieldClosure p) p g a b a₀ c P)
    (fun u => ha₁ p hab a₀ c P hP u) assembled_witt_expr_vars_in_chart
  refine ⟨H, hIndexWeightEq, hWitness, fun S _ _ x ρ hVanish47 hu hρ => ?_⟩
  rw [hH x (ρ.coeff 0) hu.ne_zero, reduction_weighted_identity hP x ρ hVanish47 hu hρ]

private theorem coeff_x_pow_add_sum_c_mul_x_pow {R : Type*} [CommRing R] (d : ℕ) (f : Fin d → R) (i : ℕ) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff i =
      if h : i < d then f ⟨i, h⟩ else if i = d then 1 else 0 := by
  classical
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : i < d
  · rw [dite_eq_left h, ite_eq_right (Nat.ne_of_lt h), zero_add, Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro k _ hk
      rw [ite_eq_right]
      intro hik
      exact hk (Fin.ext hik.symm)
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    · simp only [add_zero]
    · intro k _
      rw [ite_eq_right]
      intro hk
      exact h (hk ▸ k.2)

private theorem homogenizedMonicPoly_monic (K : Type) [CommRing K] (c : Bool) :
    (homogenizedMonicPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c).Monic := by
  unfold homogenizedMonicPoly
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem normalizedCoord_eq_mul_inverse {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'}
    (h : isCopyCoord c t) : dehomogenizedPoint x t = x t * Ring.inverse (x (den c)) := by
  unfold dehomogenizedPoint
  cases c
  · rw [ite_eq_right (chart_var_not_other_chart h (by decide)), ite_eq_left h]
  · rw [ite_eq_left h]

private theorem homogenizedMonicPoly_map_eq_prod {p : ℕ} [Fact p.Prime] {S : Type} [Field S]
    [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (c : Bool) (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S) (hu : IsUnit ((x (den c)).coeff 0))
    (hs : (extMinpoly c).map (evalAtPoint3 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ))) :
    (homogenizedMonicPoly (PrimeCoordinates.PrimeFieldClosure p) c).map
        (ev (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d') x).toRingHom =
      ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  have hCoeffNe : (x (den c)).coeff 0 ≠ 0 := hu.ne_zero
  have hw : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hCoeffNe
  have hinv : (Ring.inverse (x (den c))).coeff 0 = ((x (den c)).coeff 0)⁻¹ := by
    have h1 : (Ring.inverse (x (den c))).coeff 0 * (x (den c)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.inverse_mul_cancel _ hw, WittVector.one_coeff_zero]
    exact eq_inv_of_mul_eq_one_left h1
  have hφ : ∀ t,
      (ev (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d') x).toRingHom (X (zerothWittCoordIndex t)) =
        (x t).coeff 0 := by
    intro t
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
    rfl
  set q := ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).map
    (WittVector.constantCoeff (p := p) (R := S)) with hq
  have hqProd : q = ∏ σ, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0)) := by
    rw [hq, hs, Polynomial.map_prod]
    simp [Polynomial.map_sub, WittVector.constantCoeff_apply]
  have hqDeg : q.natDegree = d' := by
    rw [hqProd, Polynomial.natDegree_prod_of_monic _ _ (fun σ _ => Polynomial.monic_X_sub_C _)]
    simp
  have hScaleRoots : ∀ s : Finset (Fin d'),
      (∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0))).scaleRoots
          ((x (den c)).coeff 0) =
        ∏ σ ∈ s, (Polynomial.X - Polynomial.C ((ρ σ).coeff 0 * (x (den c)).coeff 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.one_scaleRoots]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Polynomial.mul_scaleRoots_of_noZeroDivisors, ih, Polynomial.X_sub_C_scaleRoots]
  rw [← hScaleRoots Finset.univ, ← hqProd]
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, hqDeg, hq, Polynomial.coeff_map,
    Polynomial.coeff_map]
  unfold homogenizedMonicPoly extMinpoly
  rw [coeff_x_pow_add_sum_c_mul_x_pow, coeff_x_pow_add_sum_c_mul_x_pow]
  by_cases h : i < d'
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [map_mul, map_pow, hφ]
    rw [evalAtPoint3, MvPolynomial.eval₂Hom_X',
      normalizedCoord_eq_mul_inverse x (c := c) (t := extMinpolyCoeffCoord c ⟨i, h⟩) rfl,
      WittVector.constantCoeff_apply, WittVector.mul_coeff_zero, hinv]
    have he : d' - i = (d' - 1 - i) + 1 := by omega
    rw [he, pow_succ]
    field_simp
  · rw [dite_eq_right h, dite_eq_right h]
    split_ifs with h2
    · subst h2
      simp
    · simp

private theorem homogenizePoly_eval_scaled {K S : Type} [CommRing K] [CommRing S]
    (φ : CoordPolynomial K (constantDepthTwo 𝒞 d₀ d') →+* S)
    (c : Bool) {D : ℕ} {H : Polynomial (CoordPolynomial K (constantDepthTwo 𝒞 d₀ d'))} (hD : H.natDegree ≤ D)
    (r : S) :
    ((homogenizePoly c D H).map φ).eval (r * φ (X (zerothWittCoordIndex (den c)))) =
      φ (X (zerothWittCoordIndex (den c))) ^ D * (H.map φ).eval r := by
  unfold homogenizePoly
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_eq_sum_range' (n := D + 1)
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hD)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul,
    map_pow, Polynomial.coeff_map]
  have hp : φ (X (zerothWittCoordIndex (den c))) ^ D =
      φ (X (zerothWittCoordIndex (den c))) ^ (D - k) * φ (X (zerothWittCoordIndex (den c))) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hp, mul_pow]
  ring

private theorem normDet_vars_side {K : Type} [CommRing K] (c : Bool) (D : ℕ)
    (H : Polynomial (CoordPolynomial K (constantDepthTwo 𝒞 d₀ d')))
    (hH : ∀ k, ∀ v ∈ (H.coeff k).vars, InComponent c v.1.1) :
    ∀ v ∈ (resultantDet (homogenizedMonicPoly K c) d' (homogenizePoly c D H)).vars, InComponent c v.1.1 := by
  set A := MvPolynomial.supported K {v : CoordIndex (constantDepthTwo 𝒞 d₀ d') | InComponent c v.1.1} with hA
  set ι : A →+* CoordPolynomial K (constantDepthTwo 𝒞 d₀ d') := A.val.toRingHom with hι
  have hX : ∀ t : AtlasAssembly 𝒞 d₀ d', InComponent c t → (X (zerothWittCoordIndex t) : CoordPolynomial K _) ∈ A :=
    fun t ht => by
      rcases subsingleton_or_nontrivial K with hK | hK
      · rw [Subsingleton.elim (X (zerothWittCoordIndex t) : CoordPolynomial K (constantDepthTwo 𝒞 d₀ d')) 0]
        exact A.zero_mem
      · exact MvPolynomial.X_mem_supported.2 ht
  have hC : ∀ a ∈ A, Polynomial.C a ∈ Polynomial.lifts ι :=
    fun a ha => Polynomial.C_mem_lifts ι ⟨a, ha⟩
  have hm : homogenizedMonicPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ Polynomial.lifts ι := by
    unfold homogenizedMonicPoly
    refine Subsemiring.add_mem _ (Polynomial.X_pow_mem_lifts ι _)
      (Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _ (hC _ (A.mul_mem
        (hX (extMinpolyCoeffCoord c k) rfl) (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _))
  have hh : homogenizePoly c D H ∈ Polynomial.lifts ι := by
    unfold homogenizePoly
    refine Subsemiring.sum_mem _ fun k _ => Subsemiring.mul_mem _
      (hC _ (A.mul_mem ?_ (A.pow_mem (hX (den c) rfl) _))) (Polynomial.X_pow_mem_lifts ι _)
    exact MvPolynomial.mem_supported.2 fun v hWitness => hH k v hWitness
  obtain ⟨q', hq', -, hMonic50⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hm (homogenizedMonicPoly_monic K c)
  obtain ⟨h', hh'⟩ := (Polynomial.mem_lifts _).1 hh
  have key : resultantDet (homogenizedMonicPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c) d'
      (homogenizePoly c D H) ∈ A := by
    rw [← hq', ← hh', normDet_map ι hMonic50]
    exact (resultantDet q' d' h').2
  intro v hWitness
  exact MvPolynomial.mem_supported.1 key hWitness

private theorem exists_witt_relation_for_large_primes (𝒞 : Cone) (d₀ d' g e b a : ℕ)
    (a₀ : 𝒞.θ) : ∃ a' p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsAdmissibleForms p g e b P →
      ∀ c : Bool, ∃ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d'),
        RepresentsChartRootProduct (d₀ := d₀) (d' := d') p g a b a' a₀ c P R ∧
          ∀ v ∈ R.vars, InComponent c v.1.1 := by
  obtain ⟨a₁, p₀, hD⟩ := exists_witt_polynomial_for_large_primes 𝒞 d₀ d' g e b a a₀
  refine ⟨2 * a₁ * d', p₀, fun p _ hp hab P hP c => ?_⟩
  obtain ⟨H, hIndexWeightEq, hHSpec, hH⟩ := hD p hp hab P hP c
  refine ⟨resultantDet (homogenizedMonicPoly (PrimeCoordinates.PrimeFieldClosure p) c) d' (homogenizePoly c (p * a₁) H), ?_,
    normDet_vars_side c _ H hHSpec⟩
  intro S _ _ x ρ hVanish47 hu hs
  set φ := (ev (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d') x).toRingHom with hφ
  have hn : φ (X (zerothWittCoordIndex (den c))) = (x (den c)).coeff 0 := by
    rw [hφ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
    rfl
  have hRootEval : ∀ σ,
      ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).eval (ρ σ) = 0 := by
    intro σ
    rw [hs, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have h1 : (ev (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d') x)
      (resultantDet (homogenizedMonicPoly (PrimeCoordinates.PrimeFieldClosure p) c) d' (homogenizePoly c (p * a₁) H)) =
      φ (resultantDet (homogenizedMonicPoly (PrimeCoordinates.PrimeFieldClosure p) c) d' (homogenizePoly c (p * a₁) H)) := rfl
  rw [h1, ← normDet_map φ (homogenizedMonicPoly_monic _ c), homogenizedMonicPoly_map_eq_prod c x ρ hu hs,
    normDet_split_eq_prod]
  have h2 : ∀ σ,
      ((homogenizePoly c (p * a₁) H).map φ).eval ((ρ σ).coeff 0 * (x (den c)).coeff 0) =
      (x (den c)).coeff 0 ^ (p * a₁) * ((x (den c)).coeff 0 ^ (p * a₁) *
        rootContribution g a b a₀ c P x (ρ σ)) := by
    intro σ
    rw [← hn, homogenizePoly_eval_scaled φ c hIndexWeightEq, hn, hH S x (ρ σ) hVanish47 hu (hRootEval σ)]
  simp_rw [h2]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem chart_root_products_of_residue_invariance : normLiftFromWellDefined := by
  intro _ 𝒞 d₀ d' g e b a a₀
  obtain ⟨a', p₀, h⟩ := exists_witt_relation_for_large_primes 𝒞 d₀ d' g e b a a₀
  refine ⟨a', p₀, fun p _ hp hab P hP c => ?_⟩
  obtain ⟨R, hR, hWitness⟩ := h p hp hab P hP c
  exact exists_weighted_root_product_component hR hWitness

end ArithmeticCore.AbelianHeights2
