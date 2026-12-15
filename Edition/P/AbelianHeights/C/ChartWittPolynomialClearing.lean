/- Reading edition
Constructs Witt-vector coordinate polynomials for chart-specialized roots and theta
coordinates using two auxiliary variables, tracks variable support inside a single chart,
and clears inverse-denominator powers into a univariate polynomial over Witt coordinates.
-/

module
public import P.AbelianHeights.A.AtlasCoordinatesAndStageEquations
public import P.AbelianHeights.S.SecondWittCoordinateOfPolynomialEvaluation

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AtlasAssembly

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Universal

variable (𝒞 d₀ d') (K : Type) [CommRing K]

abbrev AuxWittPoly : Type := MvPolynomial (CoordIndex (constantDepthTwo 𝒞 d₀ d') ⊕ Bool) K

variable {𝒞 d₀ d'}

def wittVar (t : AtlasAssembly 𝒞 d₀ d') (l : ℕ) (hl : l < 2) : AuxWittPoly 𝒞 d₀ d' K :=
  X (Sum.inl ⟨(t, l), hl⟩)

def falseVariable : AuxWittPoly 𝒞 d₀ d' K := X (Sum.inr false)

def trueVariable : AuxWittPoly 𝒞 d₀ d' K := X (Sum.inr true)

def coordZeroRatio (t : AtlasAssembly 𝒞 d₀ d') : AuxWittPoly 𝒞 d₀ d' K :=
  wittVar K t 0 (by norm_num) * trueVariable K

def coordOneRatio (p : ℕ) (c : Bool) (t : AtlasAssembly 𝒞 d₀ d') : AuxWittPoly 𝒞 d₀ d' K :=
  wittVar K t 1 (by norm_num) * trueVariable K ^ p -
    wittVar K t 0 (by norm_num) ^ p * wittVar K (den c) 1 (by norm_num) * trueVariable K ^ (2 * p)

def chartCoeffZeroMap (c : Bool) : CoordPoly 𝒞 d₀ d' →+* AuxWittPoly 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _) fun t => if isCopyCoord c t then coordZeroRatio K t else 0

def evalAuxWittPoly {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S] (c : Bool)
    (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (r : S) : AuxWittPoly 𝒞 d₀ d' K →ₐ[K] S :=
  aeval (Sum.elim (fun v => (x v.1.1).coeff v.1.2)
    fun u => if u then ((x (den c)).coeff 0)⁻¹ else r)

def specializedRootExpr (c : Bool) : AuxWittPoly 𝒞 d₀ d' K :=
  ((embeddingPoly c).map (chartCoeffZeroMap K c)).eval (falseVariable K)

def minpolyDerivAtRoot (c : Bool) : AuxWittPoly 𝒞 d₀ d' K :=
  ((Polynomial.derivative (baseMinpoly c)).map (chartCoeffZeroMap K c)).eval (specializedRootExpr K c)

def thetaRepPoly (c : Bool) (a : 𝒞.θ) : Polynomial (CoordPoly 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (X (baseVarCoord c a k)) * Polynomial.X ^ (k : ℕ)

def wittEvalCoeffOnePoly (p : ℕ) [Fact p.Prime] (d : ℕ) :
    MvPolynomial ((Fin (d + 1) ⊕ Fin (d + 1)) ⊕ Unit) ℤ :=
  Classical.choose (exists_witt_eval_coeff_one_polynomial d p)

def minpolyCoeffZero (c : Bool) (k : Fin (d₀ + 1)) : AuxWittPoly 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then coordZeroRatio K (baseIndex6 c ⟨k, h⟩) else 1

def minpolyCoeffOne (p : ℕ) (c : Bool) (k : Fin (d₀ + 1)) : AuxWittPoly 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then coordOneRatio K p c (baseIndex6 c ⟨k, h⟩) else 0

def thetaRepCoeffZero (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : AuxWittPoly 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then coordZeroRatio K (baseVarCoord c a ⟨k, h⟩) else 0

def thetaRepCoeffOne (p : ℕ) (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : AuxWittPoly 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then coordOneRatio K p c (baseVarCoord c a ⟨k, h⟩) else 0

def minpolyEvalCoeffOne (p : ℕ) [Fact p.Prime] (c : Bool) : AuxWittPoly 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (minpolyCoeffZero K c) (minpolyCoeffOne K p c)) fun _ => specializedRootExpr K c) (wittEvalCoeffOnePoly p d₀)

def thetaRepEvalCoeffOne (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : AuxWittPoly 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (thetaRepCoeffZero K c a) (thetaRepCoeffOne K p c a)) fun _ => specializedRootExpr K c)
    (wittEvalCoeffOnePoly p d₀)

def thetaExprCoeffZero (c : Bool) (a : 𝒞.θ) : AuxWittPoly 𝒞 d₀ d' K :=
  ((thetaRepPoly c a).map (chartCoeffZeroMap K c)).eval (specializedRootExpr K c)

def thetaExprCoeffOneNum (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : AuxWittPoly 𝒞 d₀ d' K :=
  (((Polynomial.derivative (thetaRepPoly c a)).map (chartCoeffZeroMap K c)).eval (specializedRootExpr K c)) ^ p *
      -minpolyEvalCoeffOne K p c + minpolyDerivAtRoot K c ^ p * thetaRepEvalCoeffOne K p c a

def etaExpr (c : Bool) (j : 𝒞.η) : AuxWittPoly 𝒞 d₀ d' K :=
  ((polyOfCoeffs12 fun k => X (extVarCoord c j k)).map (chartCoeffZeroMap K c)).eval (falseVariable K)

def phiExpr (c : Bool) (f : 𝒞.Φ) : AuxWittPoly 𝒞 d₀ d' K :=
  ((formCoeffPoly c f).map (chartCoeffZeroMap K c)).eval (falseVariable K)

def wittCoordWeight6 {ι : Type} {dep : ι → ℕ} (m : CoordIndex dep →₀ ℕ) : ℕ :=
  m.sum fun v k => v.1.2 * k

def homogenizeWittWeight {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : CoordPolynomial K dep) :
    MvPolynomial (CoordIndex dep ⊕ Unit) K :=
  ∑ m ∈ P.support,
    monomial (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - wittCoordWeight6 m))
      (P.coeff m)

def wittChartSubst (p : ℕ) [Fact p.Prime] (c : Bool) :
    CoordIndex 𝒞.depth ⊕ Unit → AuxWittPoly 𝒞 d₀ d' K :=
  Sum.elim (fun v => Sum.elim (fun a => if v.1.2 = 0 then thetaExprCoeffZero K c a else thetaExprCoeffOneNum K p c a)
    (fun j => etaExpr K c j) v.1.1) fun _ => minpolyDerivAtRoot K c ^ p

def wittWeightedPower (p : ℕ) [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoordPolynomial K 𝒞.depth) : AuxWittPoly 𝒞 d₀ d' K :=
  (∑ f, phiExpr K c f ^ p * aeval (wittChartSubst K p c) (homogenizeWittWeight K g (P f))) ^ a *
    thetaExprCoeffZero K c a₀ ^ (p - a * b)

end Universal

section FactorialBounds

variable (K : Type) [CommRing K]

def chartVarSet (c : Bool) : Set (CoordIndex (constantDepthTwo 𝒞 d₀ d') ⊕ Bool) :=
  {w | ∀ v, w = Sum.inl v → InComponent c v.1.1}

private theorem is_orbit_closure_of_chart_coord {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'}
    (h : isCopyCoord c t) : InComponent c t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [isCopyCoord, InComponent]

private theorem is_orbit_closure_den (c : Bool) : InComponent c (den c : AtlasAssembly 𝒞 d₀ d') := by
  simp [InComponent, den]

private theorem var_mem_supported_chart {c : Bool} {w : CoordIndex (constantDepthTwo 𝒞 d₀ d') ⊕ Bool}
    (hw : w ∈ chartVarSet c) :
    (X w : AuxWittPoly 𝒞 d₀ d' K) ∈ supported K (chartVarSet c) := by
  rw [supported_eq_adjoin_X]
  exact Algebra.subset_adjoin ⟨w, hw, rfl⟩

private theorem witt_var_mem_supported_chart {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'} (ht : InComponent c t) (l : ℕ)
    (hl : l < 2) :
    wittVar K t l hl ∈ supported K (chartVarSet c) := by
  refine var_mem_supported_chart K ?_
  intro v hWitness
  cases hWitness
  exact ht

private theorem inr_mem_range_iff (c : Bool) (u : Bool) :
    (X (Sum.inr u) : AuxWittPoly 𝒞 d₀ d' K) ∈ supported K (chartVarSet c) := by
  refine var_mem_supported_chart K ?_
  intro v hWitness
  cases hWitness

private theorem coord_zero_ratio_mem_supported {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'} (ht : InComponent c t) :
    coordZeroRatio K t ∈ supported K (chartVarSet c) :=
  Subalgebra.mul_mem _ (witt_var_mem_supported_chart K ht _ _) (inr_mem_range_iff K c true)

private theorem coord_one_ratio_mem_supported (p : ℕ) {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'} (ht : InComponent c t) :
    coordOneRatio K p c t ∈ supported K (chartVarSet c) := by
  unfold coordOneRatio
  refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (witt_var_mem_supported_chart K ht _ _)
    (Subalgebra.pow_mem _ (inr_mem_range_iff K c true) _)) (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (witt_var_mem_supported_chart K ht _ _) _)
        (witt_var_mem_supported_chart K (is_orbit_closure_den c) _ _)) (Subalgebra.pow_mem _ (inr_mem_range_iff K c true) _))

private theorem eval2_mem_supported_chart {σ : Type} {c : Bool} (F : MvPolynomial σ ℤ)
    (v : σ → AuxWittPoly 𝒞 d₀ d' K)
    (hWitness : ∀ i, v i ∈ supported K (chartVarSet c)) :
    eval₂Hom (Int.castRingHom _) v F ∈ supported K (chartVarSet c) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [coe_eval₂Hom, eval₂_C]
    exact Subalgebra.intCast_mem _ a
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul_X f i hf => rw [map_mul, coe_eval₂Hom, eval₂_X]; exact Subalgebra.mul_mem _ hf (hWitness i)

private theorem aeval_mem_supported_chart {σ : Type} {c : Bool} (F : MvPolynomial σ K)
    (v : σ → AuxWittPoly 𝒞 d₀ d' K) (hWitness : ∀ i, v i ∈ supported K (chartVarSet c)) :
    aeval v F ∈ supported K (chartVarSet c) := by
  have h : aeval v F ∈ (aeval v).range := ⟨F, rfl⟩
  rw [aeval_range] at h
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hWitness i) h

private theorem chart_coeff_zero_map_mem_supported (c : Bool) (q : CoordPoly 𝒞 d₀ d') :
    chartCoeffZeroMap K c q ∈ supported K (chartVarSet c) := by
  unfold chartCoeffZeroMap
  refine eval2_mem_supported_chart K q _ fun t => ?_
  split_ifs with h
  · exact coord_zero_ratio_mem_supported K (is_orbit_closure_of_chart_coord h)
  · exact Subalgebra.zero_mem _

private theorem poly_eval_mem_supported_chart {c : Bool} (q : Polynomial (AuxWittPoly 𝒞 d₀ d' K))
    (hq : ∀ n, q.coeff n ∈ supported K (chartVarSet c)) {z : AuxWittPoly 𝒞 d₀ d' K}
    (hz : z ∈ supported K (chartVarSet c)) : q.eval z ∈ supported K (chartVarSet c) := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (hq n) (Subalgebra.pow_mem _ hz _)

private theorem mapped_poly_eval_mem_supported (c : Bool) (q : Polynomial (CoordPoly 𝒞 d₀ d'))
    {z : AuxWittPoly 𝒞 d₀ d' K} (hz : z ∈ supported K (chartVarSet c)) :
    (q.map (chartCoeffZeroMap K c)).eval z ∈ supported K (chartVarSet c) :=
  poly_eval_mem_supported_chart K _ (fun n => by rw [Polynomial.coeff_map]; exact chart_coeff_zero_map_mem_supported K c _) hz

private theorem specialized_root_mem_supported (c : Bool) : specializedRootExpr (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈
    supported K (chartVarSet c) :=
  mapped_poly_eval_mem_supported K c _ (inr_mem_range_iff K c false)

private theorem minpoly_deriv_mem_supported (c : Bool) :
    minpolyDerivAtRoot (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ supported K (chartVarSet c) :=
  mapped_poly_eval_mem_supported K c _ (specialized_root_mem_supported K c)

private theorem minpoly_eval_coeff_one_mem_supported (p : ℕ) [Fact p.Prime] (c : Bool) :
    minpolyEvalCoeffOne (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c ∈ supported K (chartVarSet c) := by
  refine eval2_mem_supported_chart K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, minpolyCoeffZero]
    split_ifs
    · exact coord_zero_ratio_mem_supported K (by simp [InComponent, baseIndex6])
    · exact Subalgebra.one_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, minpolyCoeffOne]
    split_ifs
    · exact coord_one_ratio_mem_supported K p (by simp [InComponent, baseIndex6])
    · exact Subalgebra.zero_mem _
  · exact specialized_root_mem_supported K c

private theorem theta_rep_coeff_one_mem_supported (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    thetaRepEvalCoeffOne (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c a ∈ supported K (chartVarSet c) := by
  refine eval2_mem_supported_chart K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, thetaRepCoeffZero]
    split_ifs
    · exact coord_zero_ratio_mem_supported K (by simp [InComponent, baseVarCoord])
    · exact Subalgebra.zero_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, thetaRepCoeffOne]
    split_ifs
    · exact coord_one_ratio_mem_supported K p (by simp [InComponent, baseVarCoord])
    · exact Subalgebra.zero_mem _
  · exact specialized_root_mem_supported K c

private theorem witt_chart_subst_mem_supported (p : ℕ) [Fact p.Prime] (c : Bool) (w : CoordIndex 𝒞.depth ⊕ Unit) :
    wittChartSubst (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c w ∈ supported K (chartVarSet c) := by
  rcases w with ⟨⟨a | j, l⟩, hl⟩ | _
  · show (if l = 0 then thetaExprCoeffZero K c a else thetaExprCoeffOneNum K p c a) ∈ _
    split_ifs
    · exact mapped_poly_eval_mem_supported K c _ (specialized_root_mem_supported K c)
    · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (mapped_poly_eval_mem_supported K c _ (specialized_root_mem_supported K c)) _)
        (Subalgebra.neg_mem _ (minpoly_eval_coeff_one_mem_supported K p c)))
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (minpoly_deriv_mem_supported K c) _) (theta_rep_coeff_one_mem_supported K p c a))
  · exact mapped_poly_eval_mem_supported K c _ (inr_mem_range_iff K c false)
  · exact Subalgebra.pow_mem _ (minpoly_deriv_mem_supported K c) _

private theorem assembled_witt_expr_mem_supported {p : ℕ} [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoordPolynomial K 𝒞.depth) :
    wittWeightedPower (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p g a b a₀ c P ∈
      supported K (chartVarSet c) := by
  unfold wittWeightedPower
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.sum_mem _ fun f _ => ?_) _)
    (Subalgebra.pow_mem _ (mapped_poly_eval_mem_supported K c _ (specialized_root_mem_supported K c)) _)
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (mapped_poly_eval_mem_supported K c _ (inr_mem_range_iff K c false)) _)
    (aeval_mem_supported_chart K _ _ (witt_chart_subst_mem_supported K p c))

end FactorialBounds

section Lemmas7

variable (K : Type) [CommRing K]

def denCoeffZeroIdx (c : Bool) : CoordIndex (constantDepthTwo 𝒞 d₀ d') := ⟨(den c, 0), by simp [constantDepthTwo]⟩

def toNestedPoly :
    AuxWittPoly 𝒞 d₀ d' K →ₐ[K] Polynomial (Polynomial (CoordPolynomial K (constantDepthTwo 𝒞 d₀ d'))) :=
  aeval (Sum.elim (fun v => Polynomial.C (Polynomial.C (X v)))
    fun u => if u then Polynomial.X else Polynomial.C Polynomial.X)

private theorem to_nested_poly_monomial (m : (CoordIndex (constantDepthTwo 𝒞 d₀ d') ⊕ Bool) →₀ ℕ)
    (a : K) :
    toNestedPoly K (monomial m a) = Polynomial.monomial (m (Sum.inr true))
      (Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) a)) := by
  conv_lhs => rw [← Finsupp.comapDomain_sumElim_comapDomain m]
  rw [toNestedPoly, aeval_monomial, Finsupp.prod_sumElim,
    Finsupp.prod_fintype (Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn) _ (by simp),
    Fintype.prod_bool]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Finsupp.comapDomain_apply,
    Bool.false_eq_true, ite_true, ite_false, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq,
    map_mul, map_finsuppProd, map_pow, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring

private theorem to_nested_poly_coeff (E : AuxWittPoly 𝒞 d₀ d' K) (k : ℕ) :
    (toNestedPoly K E).coeff k = ∑ m ∈ E.support, if m (Sum.inr true) = k then
      Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) (E.coeff m)) else 0 := by
  conv_lhs => rw [E.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [to_nested_poly_monomial, Polynomial.coeff_monomial]

end Lemmas7

theorem assembled_witt_expr_vars_in_chart {p : ℕ} [Fact p.Prime] {g a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth} :
    ∀ w ∈ (wittWeightedPower (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
      (PrimeCoordinates.PrimeFieldClosure p) p g a b a₀ c P).vars,
      ∀ v, w = Sum.inl v → InComponent c v.1.1 := by
  intro w hw v hWitness
  exact (mem_supported.mp (assembled_witt_expr_mem_supported _ g a b a₀ c P)) hw v hWitness

theorem exists_cleared_univariate_witt_poly {K : Type} [Field K] (c : Bool) (D : ℕ) (E : AuxWittPoly 𝒞 d₀ d' K)
    (hE : ∀ u : Bool, degreeOf (Sum.inr u) E ≤ D)
    (hWitness : ∀ w ∈ E.vars, ∀ v, w = Sum.inl v → InComponent c v.1.1) :
    ∃ H : Polynomial (CoordPolynomial K (constantDepthTwo 𝒞 d₀ d')), H.natDegree ≤ D ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, InComponent c v.1.1) ∧
      ∀ {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S]
        (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (r : S), (x (den c)).coeff 0 ≠ 0 →
        (H.map (ev K (constantDepthTwo 𝒞 d₀ d') x).toRingHom).eval r =
          (x (den c)).coeff 0 ^ D * evalAuxWittPoly K c x r E := by
  classical
  set n : CoordPolynomial K (constantDepthTwo 𝒞 d₀ d') := X (denCoeffZeroIdx c) with hn
  set Q := toNestedPoly K E with hQ
  have hCoeffZero12 : ∀ k, D < k → Q.coeff k = 0 := by
    intro k hk
    rw [hQ, to_nested_poly_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h1 := monomial_le_degreeOf (Sum.inr true) hm
    have h2 := hE true
    rw [ite_eq_right (by omega)]
  have hCoeffDeg : ∀ k, (Q.coeff k).natDegree ≤ D := by
    intro k
    rw [hQ, to_nested_poly_coeff]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · have h1 := monomial_le_degreeOf (Sum.inr false) hm
      have h2 := hE false
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · simp
  have hCoeffVars2 : ∀ k j, ∀ v ∈ ((Q.coeff k).coeff j).vars, InComponent c v.1.1 := by
    intro k j v hMemVars2
    rw [hQ, to_nested_poly_coeff, Polynomial.finsetSum_coeff] at hMemVars2
    obtain ⟨m, hm, hMemVars2⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hMemVars2)
    split_ifs at hMemVars2 with h1
    · rw [Polynomial.coeff_monomial] at hMemVars2
      split_ifs at hMemVars2 with h2
      · obtain ⟨d, hd, hdMem⟩ := (mem_vars_iff_mem_support v).mp hMemVars2
        have hds := support_monomial_subset hd
        rw [Finset.mem_singleton] at hds
        subst hds
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hdMem
        have hw : Sum.inl v ∈ E.vars :=
          (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hdMem⟩
        exact hWitness (Sum.inl v) hw v rfl
      · simp at hMemVars2
    · simp at hMemVars2
  refine ⟨∑ k ∈ Finset.range (D + 1), Q.coeff k * Polynomial.C (n ^ (D - k)), ?_, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_mul_C_le _ _).trans (hCoeffDeg k)
  · intro j v hWitness
    rw [Polynomial.finsetSum_coeff] at hWitness
    obtain ⟨k, _, hWitness⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hWitness)
    rw [Polynomial.coeff_mul_C] at hWitness
    rcases Finset.mem_union.mp (vars_mul _ _ hWitness) with hWitness | hWitness
    · exact hCoeffVars2 k j v hWitness
    · have hVarsPow := vars_pow _ _ hWitness
      rw [hn, vars_X, Finset.mem_singleton] at hVarsPow
      subst hVarsPow
      exact is_orbit_closure_den c
  · intro p _ S _ _ x r hEval
    set φ := (ev K (constantDepthTwo 𝒞 d₀ d') x).toRingHom with hφ
    have hsplit : (evalAuxWittPoly K c x r).toRingHom =
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ r) ((x (den c)).coeff 0)⁻¹).comp
          (toNestedPoly K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [toNestedPoly, evalAuxWittPoly, hφ, ev, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      · rintro (v | u)
        · simp [toNestedPoly, evalAuxWittPoly, hφ, ev]
        · cases u <;> simp [toNestedPoly, evalAuxWittPoly, hφ, ev]
    have hEvalEq : evalAuxWittPoly K c x r E = Polynomial.eval₂ (Polynomial.eval₂RingHom φ r)
        ((x (den c)).coeff 0)⁻¹ Q := by
      have := congrArg (fun h => h E) hsplit
      simpa using this
    have hNatDegreeLt : Q.natDegree < D + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hCoeffZero12)
    rw [hEvalEq, Polynomial.eval₂_eq_sum_range' _ hNatDegreeLt, Polynomial.map_sum,
      Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkLe : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hPhiN : φ n = (x (den c)).coeff 0 := by
      simp only [hφ, hn, ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rfl
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, map_pow, hPhiN, pow_sub₀ _ hEval hkLe, Polynomial.coe_eval₂RingHom,
      inv_pow]
    ring

end ArithmeticCore.AbelianHeights2
