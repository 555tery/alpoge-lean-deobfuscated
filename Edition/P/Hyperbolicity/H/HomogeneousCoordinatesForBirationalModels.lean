/- Reading edition
Constructs homogeneous polynomial representatives for function field coordinates and
combines them with projective cone properties to establish the birational comparison.
-/

import P.Hyperbolicity.P.ProjectiveHyperbolicityAndValuativeForms

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2

namespace BirationalCoordinates

theorem aeval_smul_of_isHomogeneous12 {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    {p : MvPolynomial σ k} {m : ℕ} (hp : p.IsHomogeneous m) (r : R) (x : σ → R) :
    aeval (fun i => r * x i) p = r ^ m * aeval x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial d c hd =>
    have hm : ∑ i ∈ d.support, d i = m := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
      exact hd
    rw [aeval_monomial, aeval_monomial]
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul]
    simp only [Finsupp.prod, Finset.prod_pow_eq_pow_sum, hm]
    ring

theorem aeval_aeval10 {k R σ τ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : τ → R) (A : σ → MvPolynomial τ k) (p : MvPolynomial σ k) :
    aeval y (aeval A p) = aeval (fun i => aeval y (A i)) p :=
  aeval_bind₁ y A p

theorem aeval_eq_zero_of_components_eq_zero {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : σ → R) (p : MvPolynomial σ k) (h : ∀ m, aeval y (homogeneousComponent m p) = 0) :
    aeval y p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun m _ => h m

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def HasHomogeneousFraction {N : ℕ} (x : Fin N → L) (z : L) : Prop :=
  ∃ (d : ℕ) (P Q : MvPolynomial (Fin N) k), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
    aeval x P = z * aeval x Q

theorem homogeneous_fraction_of_mem_adjoin {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {z : L}
    (hz : z ∈ IntermediateField.adjoin k (Set.range x)) : HasHomogeneousFraction (k := k) x z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨1, X i, X j, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hx], by simp [hx]⟩
  | algebraMap c =>
    exact ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, hQNeZero16, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', hQNeZero15, hPQ'⟩ := hw
    refine ⟨d + d', P * Q' + Q * P', Q * Q', (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', ?_, ?_⟩
    · simp [hQNeZero16, hQNeZero15]
    · simp only [map_add, map_mul, hPQ, hPQ']
      ring
  | inv z _ hz =>
    obtain ⟨d, P, Q, hP, hQ, hQNeZero16, hPQ⟩ := hz
    by_cases h : z = 0
    · exact ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp [h]⟩
    · refine ⟨d, Q, P, hQ, hP, ?_, ?_⟩
      · rw [hPQ]
        exact mul_ne_zero h hQNeZero16
      · rw [hPQ]
        field_simp
  | mul z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, hQNeZero16, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', hQNeZero15, hPQ'⟩ := hw
    refine ⟨d + d', P * P', Q * Q', hP.mul hP', hQ.mul hQ', ?_, ?_⟩
    · simp [hQNeZero16, hQNeZero15]
    · simp only [map_mul, hPQ, hPQ']
      ring

theorem exists_homogeneous_fraction_representation {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {ι : Type}
    [Finite ι] (z : ι → L) (hz : ∀ i, z i ∈ IntermediateField.adjoin k (Set.range x)) :
    ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i, aeval x (P i) = z i * aeval x Q := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι,
      ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i ∈ s, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i ∈ s, aeval x (P i) = z i * aeval x Q by
    obtain ⟨d, P, Q, hP, hQ, hQNeZero16, hPQ⟩ := h Finset.univ
    exact ⟨d, P, Q, fun i => hP i (Finset.mem_univ i), hQ, hQNeZero16, fun i => hPQ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, 1, by simp, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, P, Q, hP, hQ, hQNeZero16, hPQ⟩ := ih
    obtain ⟨d', P', Q', hP', hQ', hQNeZero15, hPQ'⟩ := homogeneous_fraction_of_mem_adjoin (k := k) x j hx (hz a)
    refine ⟨d + d', fun i => if i = a then Q * P' else P i * Q', Q * Q', ?_, hQ.mul hQ', ?_, ?_⟩
    · intro i hi
      by_cases h : i = a
      · simpa [h] using hQ.mul hP'
      · simpa [h] using (hP i ((Finset.mem_insert.1 hi).resolve_left h)).mul hQ'
    · simp [hQNeZero16, hQNeZero15]
    · intro i hi
      by_cases h : i = a
      · subst h
        simp only [↓reduceIte, map_mul, hPQ']
        ring
      · simp only [h, ↓reduceIte, map_mul, hPQ i ((Finset.mem_insert.1 hi).resolve_left h)]
        ring


section Helpers12

variable {k : Type} [Field k] (V : ImportedProjVariety k)

theorem aeval_coord_eq_algebraMap_mk (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.coord2 p = algebraMap _ V.FracField2 (Ideal.Quotient.mk V.ideal p) := by
  let f : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.FracField2 :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField2).comp
      (Ideal.Quotient.mkₐ k V.ideal)
  have hf : aeval V.coord2 = f := MvPolynomial.algHom_ext fun i => by
    simp [f, ImportedProjVariety.coord2]
  rw [hf]
  rfl

theorem aeval_coord_eq_zero_iff_mem_ideal (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.coord2 p = 0 ↔ p ∈ V.ideal := by
  rw [aeval_coord_eq_algebraMap_mk, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem constantCoeff_eq_zero2 {p : MvPolynomial (Fin (V.M + 1)) k} (hp : p ∈ V.ideal) :
    constantCoeff p = 0 := by
  by_contra h
  have h0 := V.homogeneous p hp 0
  rw [homogeneousComponent_zero] at h0
  have : IsUnit (C (p.coeff 0) : MvPolynomial (Fin (V.M + 1)) k) :=
    (isUnit_iff_ne_zero.2 h).map C
  exact (Ideal.IsPrime.ne_top inferInstance) (V.ideal.eq_top_of_isUnit_mem h0 this)

theorem insert_zero_points_eq_zero_locus [Algebra k ℂ] :
    insert 0 {y : ComplexVec (V.M + 1) | V.IsPoint2 y} = ⋂ p ∈ V.ideal, {y | aeval y p = 0} := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter, ImportedProjVariety.IsPoint2]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · intro p hp
      rw [aeval_zero, constantCoeff_eq_zero2 V hp, map_zero]
    · exact h
  · intro h
    by_cases hy : y = 0
    · exact Or.inl hy
    · exact Or.inr ⟨hy, h⟩

theorem projective_points_form_cone [Algebra k ℂ] : IsPuncturedClosedCone {y : ComplexVec (V.M + 1) | V.IsPoint2 y} := by
  refine ⟨fun h => h.1 rfl, ?_, ?_⟩
  · rw [insert_zero_points_eq_zero_locus]
    refine isClosed_biInter fun p _ => isClosed_eq ?_ continuous_const
    have : (fun y : ComplexVec (V.M + 1) => aeval y p) = fun y => eval y (map (algebraMap k ℂ) p) :=
      funext fun y => by rw [eval_map, aeval_def]
    rw [this]
    exact MvPolynomial.continuous_eval _
  · intro y hy c hc
    refine ⟨smul_ne_zero hc hy.1, fun p hp => aeval_eq_zero_of_components_eq_zero _ _ fun m => ?_⟩
    have hSmulEq : c • y = fun i => c * y i := rfl
    rw [hSmulEq, aeval_smul_of_isHomogeneous12 (homogeneousComponent_isHomogeneous m p),
      hy.2 _ (V.homogeneous p hp m), mul_zero]

end Helpers12


theorem homogeneous_relation_locus_comparison {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
    (V : ImportedProjVariety k) {N : ℕ} (x : Fin (N + 1) → K) (hx0 : x 0 = 1) (S : Set (ComplexVec (N + 1)))
    (hS : IsHomogeneousRelationLocus (k := k) x S) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hG : G.IsHomogeneous g)
    (t : Fin (V.M + 1) → K) (dA degExtra : ℕ) (A : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
    (hGammaEq11 : MvPolynomial (Fin (N + 1)) k) (hA : ∀ i, (A i).IsHomogeneous dA) (hDenomNeZero11 : aeval x hGammaEq11 ≠ 0)
    (hRelation6 : ∀ i, aeval x (A i) = t i * aeval x hGammaEq11) (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (hHomog21 : ∀ l, (b l).IsHomogeneous (1 + degExtra)) (hbt : ∀ l, aeval t (b l) = x l * aeval t (b 0))
    (hBaseNeZero : aeval t (b 0) ≠ 0) (hIdealVanish : ∀ p ∈ V.ideal, ∀ m, p.IsHomogeneous m → aeval t p = 0)
    (hGNeZero10 : aeval t G ≠ 0) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
      (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (N + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : ComplexVec (V.M + 1) | V.IsPoint2 y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨a, ha⟩ : ∃ a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k, ∀ i, a i = X 0 * A i :=
    ⟨_, fun _ => rfl⟩
  have hHomog : ∀ i, (a i).IsHomogeneous (1 + dA) := fun i => by
    rw [ha]
    exact (isHomogeneous_X _ _).mul (hA i)
  have hEvalHomog2 : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval A p) = aeval x hGammaEq11 ^ m * aeval t p := fun p m hp => by
    rw [aeval_aeval10]
    have : (fun i => aeval x (A i)) = fun i => aeval x hGammaEq11 * t i :=
      funext fun i => by rw [hRelation6]; exact mul_comm _ _
    rw [this, aeval_smul_of_isHomogeneous12 hp]
  have hEvalHomog : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval a p) = aeval x hGammaEq11 ^ m * aeval t p := fun p m hp => by
    rw [aeval_aeval10]
    have : (fun i => aeval x (a i)) = fun i => aeval x hGammaEq11 * t i := funext fun i => by
      rw [ha, map_mul, aeval_X, hx0, one_mul, hRelation6]
      exact mul_comm _ _
    rw [this, aeval_smul_of_isHomogeneous12 hp]
  have hHomogZero : ∀ y ∈ S, ∀ (H : MvPolynomial (Fin (N + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hS y).1 hy).2 H m hH h0
  refine ⟨1 + degExtra, 1 + dA, a, b, X 0 ^ degExtra * aeval A (b 0), by omega, hHomog21, hHomog, ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, aeval_X, hx0, one_pow, one_mul, hEvalHomog2 _ _ (hHomog21 0),
      hEvalHomog G g hG]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hDenomNeZero11) hBaseNeZero) (mul_ne_zero (pow_ne_zero _ hDenomNeZero11) hGNeZero10)
  · intro y hy
    have hAEval : (fun i => aeval y (a i)) = fun i => y 0 * aeval y (A i) := funext fun i => by
      rw [ha, map_mul, aeval_X]
    refine ⟨?_, fun l => ?_⟩
    · by_cases hZero41 : (fun i => aeval y (a i)) = 0
      · exact Or.inl hZero41
      · refine Or.inr ⟨hZero41, fun p hp => aeval_eq_zero_of_components_eq_zero _ _ fun m => ?_⟩
        have hq := homogeneousComponent_isHomogeneous m p
        rw [← aeval_aeval10 y a]
        refine hHomogZero y hy _ _ (hq.aeval a hHomog) ?_
        rw [hEvalHomog _ _ hq, hIdealVanish _ (V.homogeneous p hp m) m hq, mul_zero]
    · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
          MvPolynomial (Fin (N + 1)) k).IsHomogeneous (1 + dA * (1 + degExtra)) :=
        ((isHomogeneous_X _ _).mul ((hHomog21 l).aeval A hA)).sub
          ((isHomogeneous_X _ _).mul ((hHomog21 0).aeval A hA))
      have h0 := hHomogZero y hy _ _ hH (by
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, hEvalHomog2 _ _ (hHomog21 l), hEvalHomog2 _ _ (hHomog21 0),
          hbt l, hx0]
        ring)
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
      rw [hAEval, aeval_smul_of_isHomogeneous12 (hHomog21 l), ← aeval_aeval10 y A, map_mul, map_pow, aeval_X]
      linear_combination y 0 ^ degExtra * h0

theorem exists_affine_generators {k : Type} [Field k] (V : ImportedProjVariety k) :
    ∃ (i0 : Fin (V.M + 1)) (t : Fin (V.M + 1) → V.functionField2), t i0 = 1 ∧
      (∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
        (aeval t p = 0 ↔ p ∈ V.ideal)) ∧
      ∀ z : V.functionField2, (z : V.FracField2) ∈
        IntermediateField.adjoin k (Set.range fun i => (t i : V.FracField2)) := by
  obtain ⟨i0, hi0⟩ := V.relevant
  have hCoordNe : ∀ j, X j ∉ V.ideal → V.coord2 j ≠ 0 := fun j hj h0 =>
    hj ((aeval_coord_eq_zero_iff_mem_ideal V (X j)).1 (by rw [aeval_X]; exact h0))
  have hc0 := hCoordNe i0 hi0
  have hRatioMem : ∀ i, V.coord2 i / V.coord2 i0 ∈ V.functionField2 := fun i =>
    IntermediateField.subset_adjoin _ _ ⟨i, i0, hi0, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (V.M + 1) → V.functionField2,
      ∀ i, (t i : V.FracField2) = V.coord2 i / V.coord2 i0 :=
    ⟨fun i => ⟨_, hRatioMem i⟩, fun _ => rfl⟩
  have htc : (fun i => (t i : V.FracField2)) = fun i => (V.coord2 i0)⁻¹ * V.coord2 i :=
    funext fun i => by rw [ht, div_eq_inv_mul]
  refine ⟨i0, t, Subtype.ext (by rw [ht, div_self hc0]; rfl), fun p m hp => ?_, fun z => ?_⟩
  · have hcoe : ((aeval t p : V.functionField2) : V.FracField2) =
        (V.coord2 i0)⁻¹ ^ m * aeval V.coord2 p := by
      exact (comp_aeval_apply t V.functionField2.val p).trans
        ((congrArg (aeval · p) htc).trans (aeval_smul_of_isHomogeneous12 hp _ _))
    rw [← aeval_coord_eq_zero_iff_mem_ideal, ← ZeroMemClass.coe_eq_zero, hcoe, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (inv_ne_zero hc0))]
  · refine (IntermediateField.adjoin_le_iff.2 ?_ : V.functionField2 ≤ _) z.2
    rintro _ ⟨i, j, hj, rfl⟩
    have hcj := hCoordNe j hj
    have : V.coord2 i / V.coord2 j = (t i : V.FracField2) / t j := by
      rw [ht, ht]
      field_simp
    rw [this]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

theorem exists_positive_degree_coordinate_map {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K]
    [Algebra k F]
    (φ : K →ₐ[k] F) {M N : ℕ} (t : Fin (M + 1) → K) (i0 : Fin (M + 1)) (hCoordOne3 : t i0 = 1)
    (x : Fin (N + 1) → K) (hx0 : x 0 = 1)
    (hx : ∀ l, φ (x l) ∈ IntermediateField.adjoin k (Set.range fun i => φ (t i))) :
    ∃ (degExtra : ℕ) (b : Fin (N + 1) → MvPolynomial (Fin (M + 1)) k),
      (∀ l, (b l).IsHomogeneous (1 + degExtra)) ∧ (∀ l, aeval t (b l) = x l * aeval t (b 0)) ∧
        aeval t (b 0) ≠ 0 := by
  obtain ⟨degExtra, B, hBProp, hB, _, hBDenom, hBInt⟩ := exists_homogeneous_fraction_representation (k := k)
    (fun i => φ (t i)) i0 (by rw [hCoordOne3, map_one]) (fun l => φ (x l)) hx
  have hφ : ∀ p : MvPolynomial (Fin (M + 1)) k, aeval (fun i => φ (t i)) p = φ (aeval t p) :=
    fun p => (comp_aeval_apply t φ p).symm
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hBt : ∀ l, aeval t (B l) = x l * aeval t hBProp := fun l => hinj (by
    rw [map_mul, ← hφ, ← hφ]
    exact hBInt l)
  have hAevalNe : aeval t hBProp ≠ 0 := fun h0 => hBDenom (by rw [hφ, h0, map_zero])
  refine ⟨degExtra, fun l => X i0 * B l, fun l => (isHomogeneous_X _ _).mul (hB l), fun l => ?_, ?_⟩
  · simp only [map_mul, aeval_X, hCoordOne3, one_mul, hBt, hx0]
  · simpa [hCoordOne3, hBt, hx0] using hAevalNe

theorem exists_avoiding_point {k : Type} [Field k] [Algebra k ℂ] (V : ImportedProjVariety k)
    (Y : ImportedModel k V.functionField2)
    (S : Set (ComplexVec (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hS : IsHomogeneousRelationLocus (k := k) Y.x S) (hG : G.IsHomogeneous g) (hGNotMem3 : G ∉ V.ideal) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : ComplexVec (V.M + 1) | V.IsPoint2 y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨i0, t, hCoordOne3, hT, hgen⟩ := exists_affine_generators V
  obtain ⟨dA, A, hGammaEq11, hA, _, hDenomNeZero11, hRelation6⟩ := exists_homogeneous_fraction_representation (k := k) Y.x 0 Y.x_zero t
    (fun i => by rw [Y.auxProof]; exact IntermediateField.mem_top)
  obtain ⟨degExtra, b, hHomog21, hbt, hBaseNeZero⟩ := exists_positive_degree_coordinate_map V.functionField2.val t i0 hCoordOne3 Y.x Y.x_zero
    (fun l => hgen (Y.x l))
  exact homogeneous_relation_locus_comparison V Y.x Y.x_zero S hS G g hG t dA degExtra A hGammaEq11 hA hDenomNeZero11 hRelation6 b hHomog21 hbt hBaseNeZero
    (fun p hp m hm => (hT p m hm).2 hp) (fun h0 => hGNotMem3 ((hT G g hG).1 h0))

end BirationalCoordinates

theorem birational2 : Birational2 := by
  intro k _ _ V Y S G g hS hG hGNotMem3
  exact ⟨BirationalCoordinates.projective_points_form_cone V, BirationalCoordinates.exists_avoiding_point V Y S G g hS hG hGNotMem3⟩

end ArithmeticCore.Hyperbolic2
