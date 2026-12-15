/- Reading edition
Develops bivariate polynomial evaluation and differentiation in the first variable,
relates vanishing relations to extension degrees, and proves compatibility with valuation
rings and residues.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.Local4
open coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B']

def bivariateEvalRingHom (f : A →+* B) (x y : B) : A[X][Y] →+* B := eval₂RingHom (eval₂RingHom f x) y

theorem map_eval_bivariate (g : B →+* B') (f : A →+* B) (x y : B) (G : A[X][Y]) :
    g (bivariateEvalRingHom f x y G) = bivariateEvalRingHom (g.comp f) (g x) (g y) G := by
  have : g.comp (bivariateEvalRingHom f x y) = bivariateEvalRingHom (g.comp f) (g x) (g y) := by ext <;> simp [bivariateEvalRingHom]
  exact congr($this G)

theorem eval_bivariate_map (g : B →+* B') (f : A →+* B) (x y : B') (G : A[X][Y]) :
    bivariateEvalRingHom g x y (G.map (mapRingHom f)) = bivariateEvalRingHom (g.comp f) x y G := by
  have : (bivariateEvalRingHom g x y).comp (mapRingHom (mapRingHom f)) = bivariateEvalRingHom (g.comp f) x y := by ext <;> simp [bivariateEvalRingHom]
  exact congr($this G)

theorem aeval_aeval_eq_eval_bivariate [Algebra A B] (x y : B) (G : A[X][Y]) : aevalAeval x y G = bivariateEvalRingHom (algebraMap A B) x y G := by
  have : (aevalAeval x y : A[X][Y] →ₐ[A] B).toRingHom = bivariateEvalRingHom (algebraMap A B) x y := by ext <;> simp [bivariateEvalRingHom]
  exact congr($this G)

theorem aeval_aeval_map [Algebra B B'] (f : A →+* B) (x y : B') (G : A[X][Y]) :
    aevalAeval x y (G.map (mapRingHom f)) = bivariateEvalRingHom ((algebraMap B B').comp f) x y G := by rw [aeval_aeval_eq_eval_bivariate, eval_bivariate_map]

theorem aeval_aeval_eq_eval_map7 [Algebra A B] (x y : B) (G : A[X][Y]) :
    aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  rw [aeval_aeval_eq_eval_bivariate, eval_map]; rfl

theorem eval_bivariate_mem_subring (f : A →+* B) (S : Subring B) {x y : B} (hf : ∀ a, f a ∈ S) (hx : x ∈ S) (hy : y ∈ S) (G : A[X][Y]) :
    bivariateEvalRingHom f x y G ∈ S := by
  have := map_eval_bivariate S.subtype (f.codRestrict S hf) ⟨x, hx⟩ ⟨y, hy⟩ G
  exact (congrArg (· ∈ S) this).mp (Subtype.property _)

theorem exists_bivariate_lift_of_coeff_mem (S : Subring A) (G : A[X][Y]) (h : ∀ i j, (G.coeff i).coeff j ∈ S) :
    ∃ G' : S[X][Y], G'.map (mapRingHom S.subtype) = G := by
  refine (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun i => ?_)
  exact (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, h i j⟩, rfl⟩)

def hDivides (G : A[X][Y]) : A[X][Y] := G.sum fun n a => monomial n (derivative a)

theorem coeff_derivative_x (G : A[X][Y]) (n : ℕ) : (hDivides G).coeff n = derivative (G.coeff n) := by
  simp only [hDivides, sum, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, derivative_zero]

theorem derivative_x_map (f : A →+* B) (G : A[X][Y]) : hDivides (G.map (mapRingHom f)) = (hDivides G).map (mapRingHom f) := by
  ext1 n; simp [coeff_derivative_x, derivative_map]

theorem derivative_x_mul (G H : A[X][Y]) : hDivides (G * H) = hDivides G * H + G * hDivides H := by
  ext1 n; simp [coeff_derivative_x, coeff_mul, Finset.sum_add_distrib]

theorem derivative_x_add (G H : A[X][Y]) : hDivides (G + H) = hDivides G + hDivides H := by ext1 n; simp [coeff_derivative_x]

theorem derivative_x_sub (G H : A[X][Y]) : hDivides (G - H) = hDivides G - hDivides H := by ext1 n; simp [coeff_derivative_x]

theorem derivative_x_C (p : A[X]) : hDivides (C p) = C (derivative p) := by
  ext1 n; simp only [coeff_derivative_x, coeff_C]; split_ifs <;> simp

theorem derivative_x_Y : hDivides (Y : A[X][Y]) = 0 := by
  ext1 n; simp only [coeff_derivative_x, coeff_X]; split_ifs <;> simp

end

theorem root_mem_of_inv_leading_coeff_mem {F : Type} [Field F] (U : ValuationSubring F) {p : F[X]} {z : F} (h0 : p ≠ 0) (h : ∀ i, p.coeff i ∈ U)
    (hl : p.leadingCoeff⁻¹ ∈ U) (hz : p.eval z = 0) : z ∈ U := by
  have m := monic_mul_leadingCoeff_inv h0
  obtain ⟨q, e, -, hq⟩ := lifts_and_degree_eq_and_monic (f := algebraMap U F)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, mul_mem (h i) hl⟩, by simp⟩) m
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := U) (K := F) (x := z)
    ⟨q, hq, by rw [← eval_map, e]; simp [hz]⟩
  exact w.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x y : L}

theorem partial_x_eq_derivative_x (G : K[X][Y]) : coeffDerivative5 G = hDivides G := rfl

def toIntegralAdjoints (x : L) : K[X] →+* K⟮x⟯ := (aeval (AdjoinSimple.gen K x)).toRingHom

theorem algebraMap_eval_adjoin_gen (p : K[X]) : algebraMap K⟮x⟯ L (toIntegralAdjoints x p) = aeval x p :=
  (aeval_algebraMap_apply L (AdjoinSimple.gen K x) p).symm

theorem eval_adjoin_gen_injective2 (h : Transcendental K x) : Function.Injective (toIntegralAdjoints (K := K) x) := fun a b e =>
  transcendental_iff_injective.1 h (by rw [← algebraMap_eval_adjoin_gen, ← algebraMap_eval_adjoin_gen, e])

theorem aeval_map_adjoin_gen (G : K[X][Y]) : aeval y (G.map (toIntegralAdjoints x)) = aevalAeval x y G := by
  rw [aeval_aeval_eq_eval_map7, aeval_def, eval₂_map, eval_map]
  congr 1
  exact RingHom.ext algebraMap_eval_adjoin_gen

theorem adjoin_simple_top_of_adjoin_pair_top (h : K⟮x, y⟯ = ⊤) : K⟮x⟯⟮y⟯ = ⊤ :=
  restrictScalars_injective K (by rw [adjoin_simple_adjoin_simple, h, restrictScalars_top])

theorem finrank_le_of_exceptional_generator (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {p : K[X][Y]} (h0 : p ≠ 0)
    (h : aevalAeval x y p = 0) : finrank K⟮x⟯ L ≤ p.natDegree := by
  have n : p.map (toIntegralAdjoints x) ≠ 0 := (Polynomial.map_ne_zero_iff (eval_adjoin_gen_injective2 tr)).2 h0
  have r : aeval y (p.map (toIntegralAdjoints x)) = 0 := by rw [aeval_map_adjoin_gen, h]
  have i : IsIntegral K⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, n, r⟩
  rw [← finrank_top', ← adjoin_simple_top_of_adjoin_pair_top top, adjoin.finrank i, ← natDegree_map_eq_of_injective (eval_adjoin_gen_injective2 tr) p]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ n r)

theorem monic_relation_dvd_of_degree_eq (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {G p : K[X][Y]} (m : G.Monic)
    (hd : G.natDegree = finrank K⟮x⟯ L) (hG : aevalAeval x y G = 0) (h : aevalAeval x y p = 0) : G ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd m]
  by_contra n
  have r : aevalAeval x y (p %ₘ G) = 0 := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, h, hG]; simp
  exact (natDegree_lt_natDegree n (degree_modByMonic_lt p m)).not_ge (hd ▸ finrank_le_of_exceptional_generator top tr n r)

theorem exists_algebraic_relation3 [IsAlgClosed K] [hasGraphSizeBound K L] (tr : Transcendental K x) (y : L) :
    ∃ H : K[X][Y], H ≠ 0 ∧ aevalAeval x y H = 0 := by
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower tr
  have := finite_dimensional_over_parameter tr
  obtain ⟨H, h0, h⟩ := (IsFractionRing.isAlgebraic_iff K[X] K⟮x⟯ L).2 (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨H, h0, ?_⟩
  rw [aeval_aeval_eq_eval_map7, eval_map, ← h, aeval_def]
  congr 1
  exact RingHom.ext fun p => (e p).symm

theorem exists_denominator_unit_at_point [IsAlgClosed K] [hasGraphSizeBound K L] (tr : Transcendental K x) (Q : Place2 K L) (hx : Q.1 x ≤ 1) (hy : Q.1 y ≤ 1) :
    ∃ w, Q.1 w = 1 ∧ ∀ P : Place2 K L, P.1 x ≤ 1 → P.1 w ≤ 1 ∧ P.1 (w * y) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hyPos
  · exact ⟨1, by simp⟩
  obtain ⟨o, ho⟩ := exists_place_valuation_sub_constant_lt_one (k := K) (t := x⁻¹) (fun c => tr (IsAlgebraic.inv_iff.1 c)) 0
  have ho' : 1 < o.1 x := by
    rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (transcendental_ne_zero tr))] at ho; exact ho
  obtain ⟨N, -, hN⟩ := eventually_rr_eq_and_basepoint_free (k := K) (F := L)
  set D : Divisor3 K L := (N + (principalDivisorOfFunction K y)⁻.degree) • point2 o - (principalDivisorOfFunction K y)⁻
  have hD : ∀ P : Place2 K L, P.1 x ≤ 1 → D P = - (P.ord2 y)⁻ := fun P hP => by
    have : o ≠ P := fun e => ho'.not_ge (e ▸ hP)
    simp [D, this, negPart_def, principal_divisor_apply]
  obtain ⟨w, hw, e⟩ := hN D (by simp [D]) Q
  refine ⟨w, by rw [e, hD Q hx, negPart_eq_zero.2 ((Q.order_nonneg_iff_valuation_le_one2 y).2 hy)]; rfl, fun P hP => ?_⟩
  have := mem_riemann_roch_iff_valuation_le.1 hw P
  rw [hD P hP] at this
  refine ⟨this.trans ?_, ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; simp
  · rw [map_mul, P.v_eq_sum_V hyPos]
    refine (mul_le_mul_left this _).trans ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, negPart_def]
    omega

variable {W : ValuationSubring K} (V : ResidualTranscendentalValuation L W)

theorem aeval_aeval_mem_and_residue (hx : x ∈ V.V) (hy : y ∈ V.V) (G : W[X][Y]) : aevalAeval x y (G.map (mapRingHom W.subtype)) ∈ V.V ∧
    V.reduce2 (aevalAeval x y (G.map (mapRingHom W.subtype))) =
      aevalAeval (V.reduce2 x) (V.reduce2 y) (G.map (mapRingHom (residue W))) := by
  have e : aevalAeval x y (G.map (mapRingHom W.subtype)) = (bivariateEvalRingHom V.genericFiberProjection ⟨x, hx⟩ ⟨y, hy⟩ G : V.V) := by
    rw [aeval_aeval_map]; exact (map_eval_bivariate V.V.subtype V.genericFiberProjection ⟨x, hx⟩ ⟨y, hy⟩ G).symm
  rw [e, V.reduce_coe4, map_eval_bivariate, aeval_aeval_map, V.reduce_of_mem3 hx, V.reduce_of_mem3 hy]
  exact ⟨Subtype.property _, rfl⟩

theorem exists_bivariate_valuation_ring_lift (G : K[X][Y]) (h : ∀ i j, (G.coeff i).coeff j ∈ W) :
    ∃ G' : W[X][Y], G'.map (mapRingHom W.subtype) = G := exists_bivariate_lift_of_coeff_mem W.toSubring G h

theorem aeval_aeval_mem_of_coeff_mem2 {R : Subring K} {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    {G : K[X][Y]} (h : ∀ i j, (G.coeff i).coeff j ∈ R) : aevalAeval x y G ∈ S := by
  obtain ⟨G, rfl⟩ := exists_bivariate_lift_of_coeff_mem R G h
  rw [aeval_aeval_map]
  exact eval_bivariate_mem_subring _ S (fun a : R => hc a a.2) hx hy G

theorem valuation_aeval_aeval_le_one (P : Place2 K L) (hx : P.1 x ≤ 1) (hy : P.1 y ≤ 1) (G : K[X][Y]) : P.1 (aevalAeval x y G) ≤ 1 :=
  aeval_aeval_mem_of_coeff_mem2 (R := ⊤) (S := P.1.valuationSubring.toSubring) (fun a _ => valuation_constant_le_one P a) hx hy fun _ _ => trivial

theorem exists_bivariate_linear_decomposition (a b : K) (p : K[X][Y]) :
    ∃ (c : K) (H H' : K[X][Y]), p = C (C c) + C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨H', e'⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := C b)
  obtain ⟨H, e⟩ := X_sub_C_dvd_sub_C_eval (p := p.eval (C b)) (a := a)
  refine ⟨(p.eval (C b)).eval a, C H, H', ?_⟩
  rw [← e', ← C_mul, ← e, C_sub]; ring

theorem integral_closure_le_valuation_subring {R : Subring K} {U : ValuationSubring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ U) (hx : x ∈ U) :
    hScaleBound10 R x ≤ U.toSubring := fun y hy => by
  have le : gen R {x} ≤ U.toSubring := gen_le_iff.2 ⟨hc, Set.singleton_subset_iff.2 hx⟩
  obtain ⟨p, m, hp⟩ := mem_integralClosureOfGenerator_iff.1 hy
  have m' := m.map (gen R {x}).subtype
  refine root_mem_of_inv_leading_coeff_mem U m'.ne_zero (fun i => ?_) (by rw [m'.leadingCoeff, inv_one]; exact one_mem _) (by rwa [eval_map])
  rw [coeff_map]; exact le (Subtype.property _)

theorem gen_le_integral_closure {R : Subring K} : gen R {x} ≤ hScaleBound10 R x := fun y hy =>
  mem_integralClosureOfGenerator_iff.2 (isIntegral_algebraMap (x := (⟨y, hy⟩ : gen R {x})))

end ArithmeticCore.Pipeline.Local4
