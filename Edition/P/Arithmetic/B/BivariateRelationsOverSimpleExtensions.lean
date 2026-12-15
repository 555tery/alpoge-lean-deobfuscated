/- Reading edition
Develops bivariate evaluation identities, bounds extension degrees using polynomial
relations, and proves divisibility by monic relations of the expected degree.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.GenericSequence
open coordinateData.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

section
variable {A B B' : Type} [CommRing A] [CommRing B] [CommRing B']

def bivariateEvalHom (f : A →+* B) (x y : B) : A[X][Y] →+* B := eval₂RingHom (eval₂RingHom f x) y

theorem map_bivariateEval (g : B →+* B') (f : A →+* B) (x y : B) (G : A[X][Y]) :
    g (bivariateEvalHom f x y G) = bivariateEvalHom (g.comp f) (g x) (g y) G := by
  have : g.comp (bivariateEvalHom f x y) = bivariateEvalHom (g.comp f) (g x) (g y) := by ext <;> simp [bivariateEvalHom]
  exact congr($this G)

theorem bivariateEval_map (g : B →+* B') (f : A →+* B) (x y : B') (G : A[X][Y]) :
    bivariateEvalHom g x y (G.map (mapRingHom f)) = bivariateEvalHom (g.comp f) x y G := by
  have : (bivariateEvalHom g x y).comp (mapRingHom (mapRingHom f)) = bivariateEvalHom (g.comp f) x y := by ext <;> simp [bivariateEvalHom]
  exact congr($this G)

theorem aevalAeval_eq_bivariateEval [Algebra A B] (x y : B) (G : A[X][Y]) : aevalAeval x y G = bivariateEvalHom (algebraMap A B) x y G := by
  have : (aevalAeval x y : A[X][Y] →ₐ[A] B).toRingHom = bivariateEvalHom (algebraMap A B) x y := by ext <;> simp [bivariateEvalHom]
  exact congr($this G)

theorem aevalAeval_map [Algebra B B'] (f : A →+* B) (x y : B') (G : A[X][Y]) :
    aevalAeval x y (G.map (mapRingHom f)) = bivariateEvalHom ((algebraMap B B').comp f) x y G := by rw [aevalAeval_eq_bivariateEval, bivariateEval_map]

theorem aevalAeval_eq_eval_map2 [Algebra A B] (x y : B) (G : A[X][Y]) :
    aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  rw [aevalAeval_eq_bivariateEval, eval_map]; rfl

end

theorem mem_of_root {F : Type} [Field F] (U : ValuationSubring F) {p : F[X]} {z : F} (h0 : p ≠ 0) (h : ∀ i, p.coeff i ∈ U)
    (hl : p.leadingCoeff⁻¹ ∈ U) (hz : p.eval z = 0) : z ∈ U := by
  have m := monic_mul_leadingCoeff_inv h0
  obtain ⟨q, e, -, hq⟩ := lifts_and_degree_eq_and_monic (f := algebraMap U F)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, mul_mem (h i) hl⟩, (coeff_mul_C _ _ _).symm⟩) m
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := U) (K := F) (x := z)
    ⟨q, hq, by rw [← eval_map, e]; simp [hz]⟩
  exact w.2

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x y : L}

def toIntegralAdjoints (x : L) : K[X] →+* K⟮x⟯ := (aeval (AdjoinSimple.gen K x)).toRingHom

theorem algebraMap_toAdjoin (p : K[X]) : algebraMap K⟮x⟯ L (toIntegralAdjoints x p) = aeval x p :=
  (aeval_algebraMap_apply L (AdjoinSimple.gen K x) p).symm

theorem toAdjoin_injective (h : Transcendental K x) : Function.Injective (toIntegralAdjoints (K := K) x) := fun a b e =>
  transcendental_iff_injective.1 h (by rw [← algebraMap_toAdjoin, ← algebraMap_toAdjoin, e])

theorem aeval_map_toAdjoin (G : K[X][Y]) : aeval y (G.map (toIntegralAdjoints x)) = aevalAeval x y G := by
  rw [aevalAeval_eq_eval_map2, aeval_def, eval₂_map, eval_map]
  congr 1
  exact RingHom.ext algebraMap_toAdjoin

theorem adjoin_adjoin_eq_top (h : K⟮x, y⟯ = ⊤) : K⟮x⟯⟮y⟯ = ⊤ :=
  restrictScalars_injective K (by rw [adjoin_simple_adjoin_simple, h, restrictScalars_top])

theorem finrank_le_natDegree (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {p : K[X][Y]} (h0 : p ≠ 0)
    (h : aevalAeval x y p = 0) : finrank K⟮x⟯ L ≤ p.natDegree := by
  have n : p.map (toIntegralAdjoints x) ≠ 0 := (Polynomial.map_ne_zero_iff (toAdjoin_injective tr)).2 h0
  have r : aeval y (p.map (toIntegralAdjoints x)) = 0 := by rw [aeval_map_toAdjoin, h]
  have i : IsIntegral K⟮x⟯ y := IsAlgebraic.isIntegral ⟨_, n, r⟩
  rw [← finrank_top', ← adjoin_adjoin_eq_top top, adjoin.finrank i, ← natDegree_map_eq_of_injective (toAdjoin_injective tr) p]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ n r)

theorem minimal_dvd2 (top : K⟮x, y⟯ = ⊤) (tr : Transcendental K x) {G p : K[X][Y]} (m : G.Monic)
    (hd : G.natDegree = finrank K⟮x⟯ L) (hG : aevalAeval x y G = 0) (h : aevalAeval x y p = 0) : G ∣ p := by
  rw [← modByMonic_eq_zero_iff_dvd m]
  by_contra n
  have r : aevalAeval x y (p %ₘ G) = 0 := by
    rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, h, hG]; simp
  exact (natDegree_lt_natDegree n (degree_modByMonic_lt p m)).not_ge (hd ▸ finrank_le_natDegree top tr n r)

theorem exists_nonzero_bivariate_relation2 [IsAlgClosed K] [hasGraphSizeBound K L] (tr : Transcendental K x) (y : L) :
    ∃ H : K[X][Y], H ≠ 0 ∧ aevalAeval x y H = 0 := by
  obtain ⟨_, _, _, _, e⟩ := exists_polynomial_fraction_tower tr
  have := finite_dimensional_over_parameter tr
  obtain ⟨H, h0, h⟩ := (IsFractionRing.isAlgebraic_iff K[X] K⟮x⟯ L).2 (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨H, h0, ?_⟩
  rw [aevalAeval_eq_eval_map2, eval_map, ← h, aeval_def]
  congr 1
  exact RingHom.ext fun p => (e p).symm

theorem transcendental_inv2 (tr : Transcendental K x) : Transcendental K x⁻¹ := fun h => tr (IsAlgebraic.inv_iff.1 h)

theorem exists_integral_multiplier [IsAlgClosed K] [hasGraphSizeBound K L] (tr : Transcendental K x) (Q : Place2 K L) (hx : Q.1 x ≤ 1) (hy : Q.1 y ≤ 1) :
    ∃ w, Q.1 w = 1 ∧ ∀ P : Place2 K L, P.1 x ≤ 1 → P.1 w ≤ 1 ∧ P.1 (w * y) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hyPos
  · exact ⟨1, by simp⟩
  obtain ⟨o, ho⟩ := exists_place_valuation_sub_constant_lt_one (transcendental_inv2 tr) 0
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

end ArithmeticCore.Pipeline.GenericSequence
