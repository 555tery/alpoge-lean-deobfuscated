/- Reading edition
Proves weight bounds for integer polynomial evaluations, determinants and characteristic
polynomials, compatibility of evaluation with ring maps, and builds a generic Witt
solution over an adjoined root with nonzero norms.
-/

import P.ExplicitBounds.L.LaurentFramesAndWittEliminationConditions
import P.ExplicitBounds.W.WittRootLiftingByVerschiebung

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels.baseMultipleFromRootExpansion
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem mem_weight_at_most_of_le7 {x y : ℝ} (h : x ≤ y) {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K 1 x) :
    Q ∈ weightAtMost p dep K 1 y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem constant_mem_weight_at_most (r : K) : (C r : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 0 :=
  mem_weightAtMost_iff.2 fun a ha => by
    rw [C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [indexWeight]

theorem one_mem_weight_at_most3 : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 0 := by
  simpa using constant_mem_weight_at_most (p := p) (dep := dep) (1 : K)

theorem var_mem_weight_at_most (v : CoordIndex dep) : (X v : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 (coordWeight p v) :=
  mem_weightAtMost_iff.2 fun a ha => by
    have e : (X v : CoordPolynomial K dep) = monomial (Finsupp.single v 1) 1 := rfl
    rw [e] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [indexWeight, Finsupp.weight_apply]

theorem prod_pow_mem_weight_at_most {κ : Type} (s : Finset κ) (x : κ → CoordPolynomial K dep) (e : κ → ℕ) (w : κ → ℝ)
    (h : ∀ i ∈ s, x i ∈ weightAtMost p dep K 1 (w i)) :
    ∏ i ∈ s, x i ^ e i ∈ weightAtMost p dep K 1 (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most3 (p := p) (dep := dep) (K := K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weightAtMost (pow_mem_weight_le (h i (Finset.mem_insert_self i s)) (e i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aeval_mem_weight_at_most {ι' : Type} {depPrime : ι' → ℕ} (x : CoordIndex dep → CoordPolynomial K depPrime)
    (hx : ∀ v, x v ∈ weightAtMost p depPrime K 1 (coordWeight p v)) {β : ℝ} {Q : CoordPolynomial K dep} (hQ :
        Q ∈ weightAtMost p dep K 1 β) :
    aeval x Q ∈ weightAtMost p depPrime K 1 β := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h1 := mul_mem_weightAtMost (constant_mem_weight_at_most (p := p) (dep := depPrime) (Q.coeff a))
    (prod_pow_mem_weight_at_most a.support x (fun v => a v) (fun v => coordWeight p v) fun v _ => hx v)
  refine mem_weight_at_most_of_le7 ?_ h1
  have h2 := mem_weightAtMost_iff.1 hQ a ha
  simpa [indexWeight, Finsupp.weight_apply, Finsupp.sum] using h2

theorem eval_int_poly_mem_weightAtMost {σ : Type} (P : MvPolynomial σ ℤ) (x : σ → CoordPolynomial K dep) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ weightAtMost p dep K 1 w) : eval₂ (Int.castRingHom _) x P ∈ weightAtMost p dep K 1
        (P.totalDegree * w) := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : (Int.castRingHom (CoordPolynomial K dep) (P.coeff a)) = C ((P.coeff a : ℤ) : K) := by simp
  rw [hc]
  have h1 := mul_mem_weightAtMost (constant_mem_weight_at_most (p := p) (dep := dep) ((P.coeff a : ℤ) : K))
    (prod_pow_mem_weight_at_most a.support x (fun i => a i) (fun _ => w) fun i _ => hx i)
  refine mem_weight_at_most_of_le7 ?_ h1
  rw [zero_add, ← Finset.sum_mul]
  have h2 := le_totalDegree ha
  have h3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ P.totalDegree := by
    exact_mod_cast (show (∑ i ∈ a.support, a i) ≤ P.totalDegree from h2)
  exact mul_le_mul_of_nonneg_right h3 hw

theorem poly_coeff_mul_mem_weightAtMost {c c' : ℝ} {f g : Polynomial (CoordPolynomial K dep)}
    (hf : ∀ k, f.coeff k ∈ weightAtMost p dep K 1 c) (hg : ∀ k, g.coeff k ∈ weightAtMost p dep K 1 c') :
    ∀ k, (f * g).coeff k ∈ weightAtMost p dep K 1 (c + c') := fun k => by
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mul_mem_weightAtMost (hf _) (hg _)

theorem poly_coeff_prod_mem_weightAtMost {κ : Type} (s : Finset κ) (f : κ → Polynomial (CoordPolynomial K dep)) {c : ℝ}
    (hf : ∀ i ∈ s, ∀ k, (f i).coeff k ∈ weightAtMost p dep K 1 c) :
    ∀ k, (∏ i ∈ s, f i).coeff k ∈ weightAtMost p dep K 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · exact one_mem_weight_at_most3
    · exact Submodule.zero_mem _
  | insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine mem_weight_at_most_of_le7 (le_of_eq (by push_cast; ring)) (poly_coeff_mul_mem_weightAtMost (hf i
        (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) k)

theorem det_coeff_mem_weightAtMost {m : ℕ} (A : Matrix (Fin m) (Fin m) (Polynomial (CoordPolynomial K dep))) {c : ℝ}
    (hA : ∀ i j k, (A i j).coeff k ∈ weightAtMost p dep K 1 c) : ∀ k, A.det.coeff k ∈ weightAtMost p dep K 1 (m * c)
        := fun k => by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := poly_coeff_prod_mem_weightAtMost Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _) k
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ h

theorem charpoly_coeff_mem_weightAtMost {m : ℕ} (M : Matrix (Fin m) (Fin m) (CoordPolynomial K dep)) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, M i j ∈ weightAtMost p dep K 1 c) : ∀ k, M.charpoly.coeff k ∈ weightAtMost p dep K 1 (m * c) :=
  det_coeff_mem_weightAtMost M.charmatrix fun i j k => by
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Matrix.diagonal_apply, Polynomial.coeff_C]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_X]
        split_ifs
        · exact mem_weight_at_most_of_le7 hc one_mem_weight_at_most3
        · exact Submodule.zero_mem _
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    · split_ifs
      · exact hM i j
      · exact Submodule.zero_mem _

end Degrees

def zerothCoordIdx {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) : CoordIndex fun _ : ι => n := ⟨(i, 0), hn⟩

def relabelCoord {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : CoordIndex fun _ : ι => n) : CoordIndex fun _ : ι' => n :=
  ⟨(f u.1.1, u.1.2), u.2⟩

theorem coordWeight_baseCoordinate {p : ℕ} {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) :
    coordWeight p (zerothCoordIdx hn i) = (p : ℝ) / (p : ℝ) ^ n := by
  simp [coordWeight, zerothCoordIdx]

theorem coordWeight_relabelCoord {p : ℕ} {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : CoordIndex fun _ : ι => n) :
    coordWeight p (relabelCoord f u) = coordWeight p u := by
  simp [coordWeight, relabelCoord]

theorem aeval_mulVec_eigenvector {S : Type} [CommRing S] {d : ℕ} (m : Matrix (Fin d) (Fin d) S) (w : Fin d → S)
    (x : S)
    (h : m.mulVec w = x • w) (f : Polynomial S) : (Polynomial.aeval m f).mulVec w = f.eval x • w :=
        by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul, ih,
      smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring

section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ B)

theorem coeff_zero_eval_eq_eval_coeff_zero {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S] (c : γ → WittVector p S)
    (x : ι → WittVector p S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (evalParamsAndVars c x P).coeff 0 =
      eval₂ (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) P := by
  have h : (WittVector.constantCoeff (p := p) (R := S)).comp (evalParamsAndVars c x) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) := by
    rw [evalParamsAndVars, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y <;> rfl
  exact DFunLike.congr_fun h P

theorem map_evalParamsAndVars {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x : ι
    → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : evalParamsAndVars
        (fun g => f (c g)) (fun i => f (x i)) P = f (evalParamsAndVars c x
        P) := by
  rw [evalParamsAndVars, evalParamsAndVars, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext y
    cases y <;> rfl

theorem map_evalAtRoot {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x :
    ι → S)
    (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalAtRoot
        (fun g => f (c g)) (fun i => f (x i)) (f Θ) a = f (evalAtRoot c x Θ a) := by
  rw [evalAtRoot, evalAtRoot, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (map_evalParamsAndVars f c x)

theorem vanishesOnIdeal_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : vanishesOnIdeal I c) : vanishesOnIdeal I
        fun g => f (c g)
        := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

theorem frameIdentities_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : WittPerturbations.IsFrameSolution 𝓜 c T Θ v) :
    WittPerturbations.IsFrameSolution 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [map_evalParamsAndVars]; exact h1.map f, by rw [map_evalAtRoot, h2, map_zero],
    fun g => by rw [map_evalParamsAndVars, map_evalAtRoot, ← map_mul, h3]⟩

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (PrimeFieldClosure p))

def zerothCoordHom : MvPolynomial (γ ⊕ Fin s) ℤ →+* CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (zerothCoordIdx hn
      i))

variable {p n hn c}

theorem ev_zeroth_coord_hom_eq_coeff_zero {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ev (PrimeFieldClosure p) (fun _ : Fin s => n) T (zerothCoordHom p n hn c P) =
      (evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T P).coeff 0 := by
  rw [coeff_zero_eval_eq_eval_coeff_zero]
  have h : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T).toRingHom.comp (zerothCoordHom p n hn c) =
      eval₂Hom (Int.castRingHom S) (Sum.elim
        (fun g => (WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)).coeff 0) fun i => (T i).coeff 0) :=
            by
    rw [zerothCoordHom, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y with
      | inl g =>
        simp only [Sum.elim_inl, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | inr i =>
        simp only [Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact ev_X T _
  exact DFunLike.congr_fun h P

theorem eval_mapped_equation_constantCoeff {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S)
    (Θ : WittVector p S) :
    ((𝓜.W.map (zerothCoordHom p n hn c)).map (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T).toRingHom).eval
        (Θ.coeff 0) =
      (evalAtRoot
          (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ 𝓜.W).coeff 0 := by
  have h : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T).toRingHom.comp (zerothCoordHom p n hn c) =
      (WittVector.constantCoeff (p := p)).comp
        (evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T) :=
    RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply]
      exact ev_zeroth_coord_hom_eq_coeff_zero T P
  rw [Polynomial.map_map, h, Polynomial.eval_map, evalAtRoot, ←
      WittVector.constantCoeff_apply,
    ← Polynomial.hom_eval₂, WittVector.constantCoeff_apply]

end Points

section Universal
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ B) {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 0 < n)
  (c : γ → WittVector p (PrimeFieldClosure p))

def localizedZerothCoordPolynomial : Polynomial (Localization.Away (zerothCoordHom p n hn c 𝓜.dl)) :=
  (𝓜.W.map (zerothCoordHom p n hn c)).map (algebraMap _ _)

theorem localizedEquation_monic : (localizedZerothCoordPolynomial 𝓜 hn c).Monic :=
  (𝓜.monic.1.map _).map _

theorem exists_generic_witt_solution {I : Ideal (MvPolynomial γ ℤ)} (hM : satisfiesFrameIdentities 𝓜 I) (hc :
    vanishesOnIdeal
    I c) :
    ∃ (coordinateFamily2 : CoordinateFamily p (Fin s) (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c)))
      (liftedRoot : WittVector p (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c))) (auxiliaryFamily : CoordinateFamily p Φ (AdjoinRoot
               (localizedZerothCoordPolynomial 𝓜 hn c))),
      WittPerturbations.IsFrameSolution 𝓜
          (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) _) (c g)) coordinateFamily2 liftedRoot auxiliaryFamily ∧
      (∀ P, ev (PrimeFieldClosure p) (fun _ : Fin s => n) coordinateFamily2 P =
        algebraMap _ _ (algebraMap _ (Localization.Away (zerothCoordHom p n hn c 𝓜.dl)) P)) ∧
      liftedRoot.coeff 0 = AdjoinRoot.root _ := by
  classical
  rcases subsingleton_or_nontrivial (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c)) with hA | hA
  · have : Subsingleton (WittVector p (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c))) :=
      ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨0, 0, 0, ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _
        _⟩,
      fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set A := AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c)
  set δ := zerothCoordHom p n hn c 𝓜.dl
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) A).injective p
  let ι : (CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) →+* A := (algebraMap (Localization.Away δ) A).comp
      (algebraMap _ _)
  let coordinateFamily2 : CoordinateFamily p (Fin s) A := fun i => WittVector.mk p fun j => if h : j < n then ι (X ⟨(i, j), h⟩)
      else 0
  have hEvalEqAlgebraMap : ∀ P, ev (PrimeFieldClosure p) (fun _ : Fin s => n) coordinateFamily2 P =
      algebraMap _ A (algebraMap (CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) (Localization.Away δ) P) := by
    have h : ev (PrimeFieldClosure p) (fun _ : Fin s => n) coordinateFamily2 = (IsScalarTower.toAlgHom
        (PrimeFieldClosure p) (Localization.Away
        δ) A).comp
        (IsScalarTower.toAlgHom (PrimeFieldClosure p) (CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s =>
            n) (Localization.Away δ)) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      rw [ev_X]
      simp [coordinateFamily2, ι, x.2]
      rfl
    exact fun P => DFunLike.congr_fun h P
  let cc : WittVector p A →+* A := WittVector.constantCoeff
  let c' : γ → WittVector p A := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) A) (c g)
  have hc' : vanishesOnIdeal I c' := vanishesOnIdeal_map (WittVector.map (algebraMap (PrimeFieldClosure p) A)) hc
  have hc0 : vanishesOnIdeal I fun g => cc (c' g) := vanishesOnIdeal_map cc hc'
  set D := evalParamsAndVars c' coordinateFamily2 𝓜.dl with hD
  have hCcDUnit : IsUnit (cc D) := by
    have h := ev_zeroth_coord_hom_eq_coeff_zero (hn := hn) (c := c) coordinateFamily2 𝓜.dl
    rw [hEvalEqAlgebraMap] at h
    rw [show cc D = D.coeff 0 from rfl, ← h]
    exact (IsLocalization.Away.algebraMap_isUnit δ).map _
  let θ : WittVector p A := WittVector.teichmuller p (AdjoinRoot.root _)
  have hThetaCoeffZero : θ.coeff 0 = AdjoinRoot.root _ := WittVector.teichmuller_coeff_zero p _
  have hCcEvalZero : cc (evalAtRoot c' coordinateFamily2 θ 𝓜.W) = 0 := by
    have h := eval_mapped_equation_constantCoeff 𝓜 (hn := hn) (c := c) coordinateFamily2 θ
    have homogeneousEvaluation : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) coordinateFamily2).toRingHom =
        (algebraMap (Localization.Away δ) A).comp (algebraMap _ _) := RingHom.ext hEvalEqAlgebraMap
    rw [homogeneousEvaluation, ← Polynomial.map_map, hThetaCoeffZero] at h
    rw [show cc (evalAtRoot c' coordinateFamily2 θ 𝓜.W) = (evalAtRoot c' coordinateFamily2 θ 𝓜.W).coeff 0 from
        rfl, ← h,
        Polynomial.eval_map,
      AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (localizedZerothCoordPolynomial 𝓜 hn c)
  have hW' : IsUnit (cc (evalAtRoot c' coordinateFamily2 θ (Polynomial.derivative 𝓜.W))) := by
    obtain ⟨u, hu⟩ := hCcDUnit
    have hMappedRelation := hM A (fun g => cc (c' g)) (fun i => cc (coordinateFamily2 i)) (cc θ)
      (fun f => evalAtRoot (fun g => cc (c' g)) (fun i => cc (coordinateFamily2 i)) (cc θ)
          (𝓜.el f) * ↑u⁻¹) hc0
      (by rw [map_evalParamsAndVars, ← hu]; exact u.isUnit) (by rw [map_evalAtRoot, hCcEvalZero])
      (fun f => by rw [map_evalParamsAndVars, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one])
    rw [← map_evalAtRoot]
    exact hMappedRelation.1
  let g : Polynomial (WittVector p A) := 𝓜.W.map (evalParamsAndVars c' coordinateFamily2)
  obtain ⟨liftedRoot, hGEstimate, hThetaEstimate⟩ := WittPerturbations.witt_root_lifting p A 1 g θ one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      exact hCcEvalZero)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hW')
  have hDCoeffZeroUnit : IsUnit (D.coeff 0) := hCcDUnit
  obtain ⟨u, hu⟩ := hCcDUnit
  have key : cc (D * WittVector.teichmuller p (↑u⁻¹ : A) - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    change cc D * (WittVector.teichmuller p (↑u⁻¹ : A)).coeff 0 - 1 = 0
    rw [WittVector.teichmuller_coeff_zero, ← hu, Units.mul_inv, sub_self]
  obtain ⟨y, hy, -⟩ := WittPerturbations.witt_root_lifting p A 1 (Polynomial.C D * Polynomial.X - 1)
    (WittVector.teichmuller p (↑u⁻¹ : A)) one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, WittVector.zero_coeff]
      exact key)
    (by simpa [Polynomial.derivative_mul] using hDCoeffZeroUnit)
  have hDMulYOne : D * y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨coordinateFamily2, liftedRoot, fun f => y * evalAtRoot c' coordinateFamily2 liftedRoot (𝓜.el f),
    ⟨⟨⟨D, y, hDMulYOne, by rw [mul_comm]; exact hDMulYOne⟩, rfl⟩,
      (by rw [evalAtRoot, ← Polynomial.eval_map]; exact hGEstimate),
      fun f => by rw [← mul_assoc, hDMulYOne, one_mul]⟩, hEvalEqAlgebraMap, ?_⟩
  rw [hThetaEstimate 0 one_pos, hThetaCoeffZero]

theorem norm_ne_zero_of_nonvanishing (hδ : zerothCoordHom p n hn c 𝓜.dl ≠ 0)
    (coordinateFamily2 : CoordinateFamily p (Fin s) (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c)))
    (hEvalEqAlgebraMap : ∀ P, ev (PrimeFieldClosure p) (fun _ : Fin s => n) coordinateFamily2 P =
      algebraMap _ _ (algebraMap _ (Localization.Away (zerothCoordHom p n hn c 𝓜.dl)) P))
    (y : AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c))
    (hy : ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] (ψ :
        AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c) →ₐ[PrimeFieldClosure p]
        Ω),
      Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) fun i => WittVector.map (ψ : _ →+* Ω) (coordinateFamily2
          i)) →
        ψ y ≠ 0) :
    Algebra.norm (Localization.Away (zerothCoordHom p n hn c 𝓜.dl)) y ≠ 0 := by
  classical
  have : IsDomain (Localization.Away (zerothCoordHom p n hn c 𝓜.dl)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have pb := AdjoinRoot.powerBasis' (localizedEquation_monic 𝓜 hn c)
  have : Module.Free (Localization.Away (zerothCoordHom p n hn c 𝓜.dl)) (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn
      c)) := Module.Free.of_basis pb.basis
  have : Module.Finite (Localization.Away (zerothCoordHom p n hn c 𝓜.dl)) (AdjoinRoot (localizedZerothCoordPolynomial 𝓜
      hn c)) := Module.Finite.of_basis pb.basis
  let L := Localization (nonZeroDivisors (Localization.Away (zerothCoordHom p n hn c 𝓜.dl)))
  let localizedRing := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c))
      (nonZeroDivisors (Localization.Away (zerothCoordHom p n hn c 𝓜.dl))))
  intro hN
  have hL := Algebra.norm_localization (Localization.Away (zerothCoordHom p n hn c 𝓜.dl))
      (nonZeroDivisors (Localization.Away (zerothCoordHom p n hn c 𝓜.dl)))
    (Rₘ := L) (Sₘ := localizedRing) y
  rw [hN, map_zero] at hL
  have hMapYNotUnit : ¬ IsUnit (algebraMap (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c)) localizedRing y) := fun hu => by
    have := hu.map (Algebra.norm L)
    rw [hL] at this
    exact not_isUnit_zero this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap (AdjoinRoot (localizedZerothCoordPolynomial
      𝓜 hn c)) localizedRing y})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (localizedRing ⧸ m)
  let ψ : AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c) →+* Ω := (algebraMap (localizedRing ⧸ m) Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c)) localizedRing))
  have hPsiYZero : ψ y = 0 := by
    change algebraMap (localizedRing ⧸ m) Ω (Ideal.Quotient.mk m (algebraMap (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn
        c)) localizedRing y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _)), map_zero]
  let : Algebra (PrimeFieldClosure p) Ω := (ψ.comp (algebraMap (PrimeFieldClosure p) (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn
      c)))).toAlgebra
  let psiAlg : AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c) →ₐ[PrimeFieldClosure p] Ω := { ψ with commutes' := fun r => rfl }
  have homogeneousEvaluation : ∀ P, ev (PrimeFieldClosure p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (coordinateFamily2 i)) P =
      ψ (algebraMap _ (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c)) (algebraMap _ (Localization.Away
          (zerothCoordHom p n hn c 𝓜.dl)) P)) := fun P => by
    rw [← hEvalEqAlgebraMap]
    exact (ev_map_eq psiAlg coordinateFamily2 P).symm
  have hinj : Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) fun i => WittVector.map ψ (coordinateFamily2 i))
      := by
    have h1 : Function.Injective (algebraMap (CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => n) (Localization.Away
        (zerothCoordHom p n hn c 𝓜.dl))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
    have h2 : Function.Injective (algebraMap (Localization.Away (zerothCoordHom p n hn c 𝓜.dl)) L) :=
      IsLocalization.injective _ le_rfl
    have h3 : Function.Injective ((algebraMap (localizedRing ⧸ m) Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L localizedRing))) := RingHom.injective _
    have h4 : ∀ r, ψ (algebraMap _ (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c)) r) = ((algebraMap (localizedRing ⧸ m)
        Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L localizedRing))) (algebraMap _ L r) := fun r => by
      simp only [ψ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply (Localization.Away (zerothCoordHom p n hn c 𝓜.dl))
          (AdjoinRoot (localizedZerothCoordPolynomial 𝓜 hn c)) localizedRing,
        ← IsScalarTower.algebraMap_apply (Localization.Away (zerothCoordHom p n hn c 𝓜.dl)) L localizedRing]
    intro P P' hEvalEq
    rw [homogeneousEvaluation, homogeneousEvaluation, h4, h4] at hEvalEq
    exact h1 (h2 (h3 hEvalEq))
  exact hy Ω psiAlg hinj hPsiYZero

end Universal

end ArithBounds.ProjectiveEstimates.OrderedLevels.baseMultipleFromRootExpansion
