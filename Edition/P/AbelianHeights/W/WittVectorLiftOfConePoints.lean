/- Reading edition
Shows that a Witt vector point satisfying norm and remainder conditions yields a point of
the cone, using monic remainder coefficients, a variable restriction homomorphism, and
unit criteria.
-/

module
public import P.AbelianHeights.A.AtlasCoordinatesAndStageEquations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AtlasAssembly

section Lemmas7

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem partial_homogenize_eq_self_of_disjoint (n : ι) (E : MvPolynomial ι ℤ)
    (h : ∀ m ∈ E.support, ∀ i ∈ m.support, ¬ T i) : homogenize14 T n E = E := by
  have h0 : ∀ m ∈ E.support, markedDegree T m = 0 := by
    intro m hm
    simp only [markedDegree, Finsupp.sum]
    exact Finset.sum_eq_zero fun i hi => by simp [h m hm i hi]
  have hsup : E.support.sup (markedDegree T) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (h0 m hm).le)
  unfold homogenize14
  conv_rhs => rw [E.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, h0 m hm, Nat.sub_zero, Finsupp.single_zero, add_zero]

private theorem aeval_partial_homogenize_of_unit {R : Type} [CommRing R] (n : ι) (E : MvPolynomial ι ℤ)
    (y z : ι → R) (u : Rˣ) (hn : y n = u)
    (hz : ∀ m ∈ E.support, ∀ i ∈ m.support, z i = if T i then y i * ↑u⁻¹ else y i) :
    aeval y (homogenize14 T n E) = (u : R) ^ (E.support.sup (markedDegree T)) * aeval z E := by
  have hE : aeval z E = ∑ m ∈ E.support, aeval z (monomial m (E.coeff m)) := by
    conv_lhs => rw [E.as_sum]
    rw [map_sum]
  unfold homogenize14
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : markedDegree T m ≤ E.support.sup (markedDegree T) := Finset.le_sup hm
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => y i ^ k) (pow_zero _), hn]
  have hProdBound : (m.prod fun i k => z i ^ k) =
      (m.prod fun i k => y i ^ k) * (↑u⁻¹ : R) ^ markedDegree T m := by
    simp only [markedDegree, Finsupp.prod, Finsupp.sum]
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hz m hm i hi]
    split_ifs <;> simp [mul_pow]
  rw [hProdBound]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  have hu : (u : R) ^ markedDegree T m * (↑u⁻¹ : R) ^ markedDegree T m = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  linear_combination (-(algebraMap ℤ R (E.coeff m) * (m.prod fun i k => y i ^ k) *
    (u : R) ^ k)) * hu

end Lemmas7

section MainLemmas2

open Polynomial

variable {R R' : Type} [CommRing R] [CommRing R']

private theorem remainder_coeff_map (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X])
    (i : Fin d) : remCoeffs (c.map f) d (h.map f) i = f (remCoeffs c d h i) := by
  simp [remCoeffs, ← Polynomial.map_modByMonic f hc, Polynomial.coeff_map]

private theorem remainder_coeff_map2 (f : R →+* R') {c : R[X]} (hc : c.Monic) (d : ℕ) (h : R[X]) :
    resultantDet (c.map f) d (h.map f) = f (resultantDet c d h) := by
  rw [resultantDet, resultantDet, RingHom.map_det]
  congr 1
  ext i j
  have : (Polynomial.X ^ (j : ℕ) * h.map f) = (Polynomial.X ^ (j : ℕ) * h).map f := by simp
  simp only [quotientMulMatrix, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [this, remainder_coeff_map f hc]

private theorem pos_degree_of_monic_root [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · rw [eq_one_of_monic_natDegree_zero hc (hd.trans h0), eval_one] at hr
    exact absurd hr one_ne_zero
  · exact h0

private theorem eval_root_eq_remainder_sum [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X]) :
    h.eval r = ∑ i : Fin d, remCoeffs c d h i * r ^ (i : ℕ) := by
  have hDegPos11 := pos_degree_of_monic_root hc hd hr
  have h1 : h.eval r = (h %ₘ c).eval r := by
    conv_lhs => rw [← modByMonic_add_div h c]
    simp [hr]
  have hc1 : c ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  have hdeg : (h %ₘ c).natDegree < d := hd ▸ natDegree_modByMonic_lt h hc hc1
  rw [h1, eval_eq_sum_range' hdeg, Finset.sum_range]
  rfl

private theorem isUnit_eval_of_norm_unit [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (hN : IsUnit (resultantDet c d h)) : IsUnit (h.eval r) := by
  have hDegPos11 := pos_degree_of_monic_root hc hd hr
  let M := quotientMulMatrix c d h
  let e : Fin d → R := fun i => if (i : ℕ) = 0 then 1 else 0
  let v := Matrix.mulVec M⁻¹ e
  have hWitness : Matrix.mulVec M v = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hN, Matrix.one_mulVec]
  let g : R[X] := ∑ j : Fin d, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)
  have hj : ∀ j : Fin d,
      (Polynomial.X ^ (j : ℕ) * h).eval r = ∑ i : Fin d, M i j * r ^ (i : ℕ) :=
    fun j => eval_root_eq_remainder_sum hc hd hr _
  suffices key : g.eval r * h.eval r = 1 from
    ⟨⟨h.eval r, g.eval r, by rw [mul_comm]; exact key, key⟩, rfl⟩
  calc g.eval r * h.eval r = ∑ j : Fin d, v j * (Polynomial.X ^ (j : ℕ) * h).eval r := by
        simp [g, eval_finsetSum, Finset.sum_mul, mul_assoc]
    _ = ∑ j : Fin d, v j * ∑ i : Fin d, M i j * r ^ (i : ℕ) := by simp_rw [hj]
    _ = ∑ i : Fin d, r ^ (i : ℕ) * Matrix.mulVec M v i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 1 := by
        rw [hWitness, Finset.sum_eq_single ⟨0, hDegPos11⟩]
        · simp [e]
        · intro i _ hi
          have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [e, this]
        · simp

private theorem eval_root_eq_zero_of_remainder_zero [Nontrivial R] {c : R[X]} (hc : c.Monic) {d : ℕ}
    (hd : c.natDegree = d) {r : R} (hr : c.eval r = 0) (h : R[X])
    (h0 : ∀ i, remCoeffs c d h i = 0) : h.eval r = 0 := by
  rw [eval_root_eq_remainder_sum hc hd hr]
  simp [h0]

end MainLemmas2

section PrimeDefects

variable {𝒞 : Cone} {d₀ d' : ℕ}

private def restrictTrueVariables : CoordPoly 𝒞 d₀ d' →+* CoordPoly 𝒞 d₀ d' :=
  (aeval fun t : AtlasAssembly 𝒞 d₀ d' =>
    if isCopyCoord true t then (X t : CoordPoly 𝒞 d₀ d') else 0).toRingHom

@[simp] private theorem restrict_true_variables_X (t : AtlasAssembly 𝒞 d₀ d') :
    restrictTrueVariables (X t) = if isCopyCoord true t then (X t : CoordPoly 𝒞 d₀ d') else 0 := by
  simp [restrictTrueVariables]

private theorem support_true_of_restrict_fixed {E : CoordPoly 𝒞 d₀ d'} (hE : restrictTrueVariables E = E) :
    ∀ m ∈ E.support, ∀ i ∈ m.support, isCopyCoord true i := by
  have hmem : E ∈ supported ℤ {t : AtlasAssembly 𝒞 d₀ d' | isCopyCoord true t} := by
    rw [← hE, supported_eq_adjoin_X]
    have h1 : restrictTrueVariables E ∈ (aeval fun t : AtlasAssembly 𝒞 d₀ d' =>
        if isCopyCoord true t then (X t : CoordPoly 𝒞 d₀ d') else 0).range := ⟨E, rfl⟩
    rw [← Algebra.adjoin_range_eq_range_aeval] at h1
    refine Algebra.adjoin_le ?_ h1
    rintro _ ⟨t, rfl⟩
    dsimp only
    split_ifs with ht
    · exact Algebra.subset_adjoin ⟨t, ht, rfl⟩
    · exact Subalgebra.zero_mem _
  intro m hm i hi
  exact (mem_supported.1 hmem) ((mem_vars_iff_mem_support i).2 ⟨m, hm, hi⟩)

private theorem not_common_of_true_side {t : AtlasAssembly 𝒞 d₀ d'} (ht : isCopyCoord true t) :
    ¬ isTransitionCoord t := by
  rcases t with ⟨c, s⟩ | s <;> simp_all [isCopyCoord, isTransitionCoord]

private theorem not_false_side_of_true_side {t : AtlasAssembly 𝒞 d₀ d'} (ht : isCopyCoord true t) :
    ¬ isCopyCoord false t := by
  rcases t with ⟨c, _ | s⟩ | s <;> simp_all [isCopyCoord]

private theorem generic_poly_monic_degree (c : Bool) :
    (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic ∧
      (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree = d' := by
  have h := Polynomial.degree_sum_fin_lt fun k : Fin d' => (X (extMinpolyCoeffCoord c k) : CoordPoly 𝒞 d₀ d')
  refine ⟨Polynomial.monic_X_pow_add h, ?_⟩
  rw [extMinpoly, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

private theorem generic_poly_map_restrict :
    (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map restrictTrueVariables = extMinpoly true := by
  simp [extMinpoly, Polynomial.map_sum, isCopyCoord, extMinpolyCoeffCoord]

private theorem aux_poly_map_restrict :
    (embeddingPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map restrictTrueVariables = embeddingPoly true := by
  simp [embeddingPoly, polyOfCoeffs12, Polynomial.map_sum, isCopyCoord, embeddingCoord]

private theorem coord_poly_map_restrict (v : 𝒞.θ ⊕ 𝒞.η) :
    (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true v).map restrictTrueVariables = coordinatePolynomial2 true v := by
  rcases v with a | j
  · simp [coordinatePolynomial2, baseElementPoly, Polynomial.map_sum, aux_poly_map_restrict, isCopyCoord, baseVarCoord]
  · simp [coordinatePolynomial2, polyOfCoeffs12, Polynomial.map_sum, isCopyCoord, extVarCoord]

private theorem aeval_coord_map_restrict (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    (aeval (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map restrictTrueVariables =
      aeval (coordinatePolynomial2 true) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [Polynomial.map_add, hG, hH]
  | mul_X G v hG => simp [Polynomial.map_mul, hG, coord_poly_map_restrict]

private theorem restrict_remainder_coeff (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (k : Fin d') :
    restrictTrueVariables (remCoeffs (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (coordinatePolynomial2 true) G) k) =
      remCoeffs (extMinpoly true) d' (aeval (coordinatePolynomial2 true) G) k := by
  rw [← remainder_coeff_map _ (generic_poly_monic_degree true).1, generic_poly_map_restrict, aeval_coord_map_restrict]

private theorem restrict_norm (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    restrictTrueVariables (resultantDet (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (coordinatePolynomial2 true) G)) = resultantDet (extMinpoly true) d' (aeval (coordinatePolynomial2 true) G) := by
  rw [← remainder_coeff_map2 _ (generic_poly_monic_degree true).1, generic_poly_map_restrict, aeval_coord_map_restrict]

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem aeval_witt_point_eq_eval (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (ρ : WittVector p S)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aeval (copyPointAt true x ρ) G = ((aeval (coordinatePolynomial2 true) G).map (evalAtPoint3 x)).eval ρ := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add G H hG hH => simp [hG, hH]
  | mul_X G v hG => simp [hG, copyPointAt]

private theorem aeval_homogenize_eq_den_pow_mul (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (u : (WittVector p S)ˣ)
    (hu : x (den true) = u) (E : CoordPoly 𝒞 d₀ d') (hE : restrictTrueVariables E = E) :
    aeval x (homogenizeAll E) =
      (u : WittVector p S) ^ (E.support.sup (markedDegree (isCopyCoord true))) *
        evalAtPoint3 x E := by
  have hWitness := support_true_of_restrict_fixed hE
  unfold homogenizeAll
  rw [partial_homogenize_eq_self_of_disjoint isTransitionCoord sharedDen E fun m hm i hi => not_common_of_true_side (hWitness m hm i hi),
    partial_homogenize_eq_self_of_disjoint (isCopyCoord false) (den false) E
      fun m hm i hi => not_false_side_of_true_side (hWitness m hm i hi),
    aeval_partial_homogenize_of_unit (isCopyCoord true) (den true) E x (dehomogenizedPoint x) u hu]
  · congr 1
  · intro m hm i hi
    have hi' := hWitness m hm i hi
    simp [dehomogenizedPoint, hi', hu]

end PrimeDefects

private theorem is_unit_witt_of_is_unit_coeff_zero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    [CharP S p] (w : WittVector p S) (h : IsUnit (w.coeff 0)) : IsUnit w := by
  obtain ⟨a, ha⟩ := h
  exact ⟨WittVector.mkUnit ha.symm, WittVector.coe_mkUnit ha.symm⟩

private theorem generators_vanish_imp_ideal_vanish (𝒞 : Cone) {R : Type} [CommRing R]
    (y : 𝒞.θ ⊕ 𝒞.η → R) (h : ∀ G ∈ 𝒞.idealGenerators, aeval y G = 0) : ∀ G ∈ 𝒞.I, aeval y G = 0 := by
  intro G hG
  have hSpan : Submodule.span _ (𝒞.idealGenerators : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 𝒞.I :=
    Classical.choose_spec (IsNoetherian.noetherian 𝒞.I)
  rw [← hSpan] at hG
  have hle : Ideal.span (𝒞.idealGenerators : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) ≤
      RingHom.ker (aeval y).toRingHom :=
    Ideal.span_le.2 fun G hG => by simpa using h G hG
  simpa using hle hG

theorem witt_lift_satisfies_cone : rootGivesConePoint := by
  intro 𝒞 d₀ d' g α p _ S _ _ x ρ hExpandEq hden hΔ hρ
  rcases subsingleton_or_nontrivial S with _ | _
  · have : Subsingleton (WittVector p S) :=
      ⟨fun a b => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨fun G _ => Subsingleton.elim _ _, α, isUnit_of_subsingleton _⟩
  have : CharP S p :=
    charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  have : Nontrivial (WittVector p S) :=
    ⟨⟨0, 1, fun h => by simpa using congrArg (fun w : WittVector p S => w.coeff 0) h⟩⟩
  obtain ⟨u, hu⟩ := is_unit_witt_of_is_unit_coeff_zero _ hden
  have hc := generic_poly_monic_degree (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true
  have hMapped2 : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).Monic :=
    hc.1.map _
  have hDiff6 : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).natDegree = d' := by
    rw [hc.1.natDegree_map, hc.2]
  refine ⟨generators_vanish_imp_ideal_vanish 𝒞 _ fun G hG => ?_, α, ?_⟩
  · have h0 : ∀ k : Fin d', remCoeffs ((extMinpoly true).map (evalAtPoint3 x)) d'
        ((aeval (coordinatePolynomial2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) G).map (evalAtPoint3 x)) k = 0 := by
      intro k
      have h1 := hExpandEq (Sum.inr (Sum.inl (⟨G, hG⟩, k)))
      have h2 : copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true
          (Sum.inr (Sum.inl (⟨G, hG⟩, k))) =
          remCoeffs (extMinpoly true) d' (aeval (coordinatePolynomial2 true) G) k := rfl
      rw [h2, aeval_homogenize_eq_den_pow_mul x u hu.symm _ (restrict_remainder_coeff G k)] at h1
      rw [remainder_coeff_map _ hc.1]
      exact ((u ^ _).isUnit.mul_right_eq_zero).1 (by simpa using h1)
    rw [aeval_witt_point_eq_eval]
    exact eval_root_eq_zero_of_remainder_zero hMapped2 hDiff6 hρ _ h0
  · have hW := is_unit_witt_of_is_unit_coeff_zero _ hΔ
    rw [aeval_homogenize_eq_den_pow_mul x u hu.symm _ (restrict_norm _)] at hW
    have hN := isUnit_of_mul_isUnit_right hW
    rw [← remainder_coeff_map2 _ hc.1] at hN
    have h4 := isUnit_eval_of_norm_unit hMapped2 hDiff6 hρ _ hN
    rw [aeval_witt_point_eq_eval]
    exact h4.map (WittVector.constantCoeff (p := p) (R := S))

end ArithmeticCore.AbelianHeights2
