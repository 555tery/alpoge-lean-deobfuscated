/- Reading edition
Derives integrality over polynomial rings from valuation inequalities and proves that
pluricanonical-type sections have bounded pole order when the differential has controlled
divisor or simple branch points.
-/

module
public import P.Arithmetic.F.FrameIntegralityAndDegreeBounds
public import P.Arithmetic.P.PluricanonicalSectionsUnderAutomorphisms
public import P.Arithmetic.U.UniformizersAtSmoothPlanePoints
public import P.AdditionalResults.I.IntegralityViaPlaceValuations
public import P.Arithmetic.P.PolynomialCoversAndCriticalValues

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module coordinateData.V FunctionFields

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [hasGraphSizeBound k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] {η : Frame F K}

namespace Frame

private theorem is_integral_of_monic_of_integral_coeffs2 {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (hWitness : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, mul_le_shifted_ack_pow⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at hWitness
  exact isIntegral_trans v ⟨q, mul_le_shifted_ack_pow, hWitness⟩

private theorem isIntegral_adjoin_of_valuation_bound {z u : K} (hz : Transcendental F z)
    (h : ∀ P : Place2 k L, 0 ≤ P.ord2 (algebraMap K L z) → 0 ≤ P.ord2 (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set A := Algebra.adjoin F {z}
  have hA : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral A y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := A) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : A))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (isIntegral_adjoin_iff_valuation_nonneg (separating_of_transcendental_map k L hz) _).2 h
  have hu : IsIntegral A (algebraMap K L u) :=
    is_integral_of_monic_of_integral_coeffs2
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hA (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).1 hu

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem ord_aeval_nonneg_of_le_one (P : Place2 k L) {t : L} (ht : P.1 t ≤ 1) (Q : k[X]) :
    0 ≤ P.ord2 (aeval t Q) := by
  have hc (a : k) : P.1 (algebraMap k L a) ≤ 1 := (P.order_nonneg_iff_valuation_le_one2 _).1 (by rw [P.order_algebraMap])
  rw [Place2.order_nonneg_iff_valuation_le_one2]
  induction Q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hc a
  | add p q hp hq => rw [map_add]; exact (P.1.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow]
    exact mul_le_one' (hc a) (pow_le_one' ht _)

theorem bounded_of_ord_lower_bound {D : ℕ} {u : K}
    (h : ∀ P : Place2 k L, D * min 0 (P.ord2 (algebraMap K L η.T)) ≤ P.ord2 (algebraMap K L u)) : η.HasPoleBound2 D u := by
  have hT := η.transcendental
  have hT0 : algebraMap K L η.T ≠ 0 := (_root_.map_ne_zero _).2 hT.ne_zero
  refine ⟨isIntegral_adjoin_of_valuation_bound k L hT fun P hP => ?_, ?_⟩
  · have := h P
    rwa [min_eq_left hP, mul_zero] at this
  rcases eq_or_ne u 0 with rfl | hu
  · rw [zero_div]
    exact isIntegral_zero
  refine isIntegral_adjoin_of_valuation_bound k L (fun c => hT (IsAlgebraic.inv_iff.1 c)) fun P hP => ?_
  rw [map_inv₀, ← zpow_neg_one, Place2.order_zpow2] at hP
  rw [map_div₀, map_pow, div_eq_mul_inv, ← zpow_natCast, ← zpow_neg,
    P.order_mul3 ((_root_.map_ne_zero _).2 hu) (zpow_ne_zero _ hT0), Place2.order_zpow2]
  have := h P
  rw [min_eq_right (by linarith)] at this
  linarith

theorem triv_bounded_of_differential_bound {x g : K} (hx : Transcendental F x) (hμ : η.μ = g * derivativeWrt F η.T x) {D : ℕ}
    (h : ∀ P : Place2 k L, differentialOrder k (algebraMap K L η.T) P + D * min 0 (P.ord2 (algebraMap K L η.T)) ≤
      P.ord2 (algebraMap K L g)) {w : ℕ} {s : K} (hs : s ∈ descendedPluricanonicalSpace F k L x w) :
    η.HasPoleBound2 (w * D) (η.triv w s) := by
  have hsep := separating_of_transcendental_map k L η.transcendental
  have hmem : algebraMap K L (s * derivativeWrt F η.T x ^ w) ∈ pluricanonicalSpace k (algebraMap K L η.T) w :=
    mem_descended_pluricanonical_space.1 ((mem_regularFunctions_change_parameter hx η.transcendental).1 hs)
  have he : η.triv w s = s * derivativeWrt F η.T x ^ w * g ^ w := by rw [triv_apply, hμ]; ring
  refine bounded_of_ord_lower_bound k L fun P => ?_
  rw [he, map_mul (algebraMap K L) _ (g ^ w), map_pow (algebraMap K L) g]
  rcases eq_or_ne (algebraMap K L (s * derivativeWrt F η.T x ^ w) * algebraMap K L g ^ w) 0 with h0 | h0
  · rw [h0, show P.ord2 (0 : L) = 0 by simp [Place2.ord2]]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
  have hb := (mem_riemann_roch_iff_neg_le_order h1).1 hmem P
  rw [Finsupp.smul_apply, smul_eq_mul, differentialDivisor_apply hsep] at hb
  rw [P.order_mul3 h1 h2, ← zpow_natCast (algebraMap K L g), Place2.order_zpow2]
  have := mul_le_mul_of_nonneg_left (h P) (show (0 : ℤ) ≤ w by positivity)
  rw [Nat.cast_mul]
  nlinarith

theorem triv_bounded_of_simple_branch_points {x : K} (hx : Transcendental F x) {Λ : F[X]}
    (hμ : η.μ = aeval η.T Λ * derivativeWrt F η.T x) {D : ℕ} (hD : Λ.natDegree ≤ D + 1)
    (h : ∀ P : Place2 k L, P.1 (algebraMap K L η.T) ≤ 1 →
      P.ord2 (algebraMap K L η.T - algebraMap k L (P.ev (algebraMap K L η.T))) = 1 ∨
        aeval (P.ev (algebraMap K L η.T)) Λ = 0)
    {w : ℕ} {s : K} (hs : s ∈ descendedPluricanonicalSpace F k L x w) : η.HasPoleBound2 (w * D) (η.triv w s) := by
  have hT := η.transcendental
  have hsep := separating_of_transcendental_map k L hT
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  set t := algebraMap K L η.T with ht
  have hStepError : Transcendental k t := hsep.1
  have hLambdaNonneg : Λ ≠ 0 := by
    rintro rfl
    exact η.hMuNe2 (by rw [hμ, map_zero, zero_mul])
  set lambdaMap := Λ.map (algebraMap F k)
  have hLambdaMapNe : lambdaMap ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap F k).injective).2 hLambdaNonneg
  have hNonzero : aeval t lambdaMap ≠ 0 := fun e => hStepError ⟨lambdaMap, hLambdaMapNe, e⟩
  refine triv_bounded_of_differential_bound k L hx hμ (fun P => ?_) hs
  rw [← aeval_algebraMap_apply, ← ht, ← aeval_map_algebraMap k]
  rcases le_or_gt 0 (P.ord2 t) with h0 | h0
  · rw [min_eq_left h0, mul_zero, add_zero]
    have hle : P.1 t ≤ 1 := (P.order_nonneg_iff_valuation_le_one2 t).1 h0
    have hsub : t - algebraMap k L (P.ev t) ≠ 0 := fun e =>
      hStepError (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    have hpos : 0 < P.ord2 (t - algebraMap k L (P.ev t)) := (P.order_pos_iff_valuation_lt_one hsub).2 (P.valuation_sub_ev_lt_one hle)
    have hdx : differentialOrder k t P = P.ord2 (t - algebraMap k L (P.ev t)) - 1 := by
      have hd : derivativeWrt k P.u t = derivativeWrt k P.u (t - algebraMap k L (P.ev t)) := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      rw [differentialOrder, hd, (valuation_derivative_eq_sub_one P hsub (by exact_mod_cast hpos.ne')).2]
    rcases h P hle with h1 | h1
    · rw [hdx, h1, sub_self]
      exact ord_aeval_nonneg_of_le_one k L P hle lambdaMap
    have hRoot5 : lambdaMap.IsRoot (P.ev t) := by rw [IsRoot, eval_map_algebraMap]; exact h1
    obtain ⟨R, hR⟩ := dvd_iff_isRoot.2 hRoot5
    have e : aeval t lambdaMap = (t - algebraMap k L (P.ev t)) * aeval t R := by
      rw [hR, map_mul, map_sub, aeval_X, aeval_C]
    rw [e] at hNonzero ⊢
    rw [P.order_mul3 hsub (mul_ne_zero_iff.1 hNonzero).2, hdx]
    have := ord_aeval_nonneg_of_le_one k L P hle R
    linarith
  rw [min_eq_right h0.le]
  have hdx : differentialOrder k t P = P.ord2 t - 1 := by
    rw [differentialOrder, (valuation_derivative_eq_sub_one P hStepError.ne_zero (by exact_mod_cast h0.ne)).2]
  have hΛ : (Λ.natDegree : ℤ) * P.ord2 t ≤ P.ord2 (aeval t lambdaMap) := by
    rcases Nat.eq_zero_or_pos lambdaMap.natDegree with hn | hn
    · rw [← natDegree_map (algebraMap F k), hn, Nat.cast_zero, zero_mul, eq_C_of_natDegree_eq_zero hn,
        aeval_C, P.order_algebraMap]
    have := congrArg (fun D => D P) (pole_divisor_aeval t hn)
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply,
      Finsupp.smul_apply, smul_eq_mul, principal_divisor_apply] at this
    rw [max_eq_left (show (0 : ℤ) ≤ -P.ord2 t by linarith), natDegree_map] at this
    have := le_max_left (-P.ord2 (aeval t lambdaMap)) 0
    nlinarith
  rw [hdx]
  have hD' : (Λ.natDegree : ℤ) ≤ D + 1 := by exact_mod_cast hD
  nlinarith

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration
