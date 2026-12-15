/- Reading edition
Shows integrality of coefficients is preserved by products, linear factors and
derivatives, then combines these with discriminant data to produce good combination data
with monic polynomial factor.
-/

import P.Arithmetic.D.DerivationsOnImplicitCurveCharts

noncomputable section
namespace ArithmeticCore.Pipeline.DiscriminantBasis
open coordinateData.V Polynomial Module IntermediateField
open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem coeff_mul_mem_of_coeff_mem {R : Subring K} {p q : K[X]} (hp : ∀ n, p.coeff n ∈ R) (hq : ∀ n, q.coeff n ∈ R) :
    ∀ n, (p * q).coeff n ∈ R := fun n => by
  rw [coeff_mul]
  exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hp _) (hq _)

theorem coeff_prod_mem_of_coeff_mem {R : Subring K} {ι : Type} (s : Finset ι) (p : ι → K[X])
    (hp : ∀ i ∈ s, ∀ n, (p i).coeff n ∈ R) : ∀ n, (∏ i ∈ s, p i).coeff n ∈ R := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp [R.one_mem, R.zero_mem]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mul_mem_of_coeff_mem (hp a (Finset.mem_insert_self a s))
      (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

theorem X_sub_C_coeff_mem {R : Subring K} {a : K} (ha : a ∈ R) : ∀ n, (X - Polynomial.C a).coeff n ∈ R := by
  intro n
  rw [coeff_sub, coeff_X, coeff_C]
  split_ifs
  all_goals first
    | exact R.sub_mem R.one_mem ha
    | exact R.sub_mem R.one_mem R.zero_mem
    | exact R.sub_mem R.zero_mem ha
    | exact R.sub_mem R.zero_mem R.zero_mem

theorem derivative_coeff_mem {R : Subring K} {G : K[X][Y]} (hG : ∀ i j, (G.coeff i).coeff j ∈ R) :
    ∀ i j, ((derivative G).coeff i).coeff j ∈ R := fun i j => by
  rw [coeff_derivative, show ((i : K[X]) + 1) = Polynomial.C ((i : K) + 1) by simp, coeff_mul_C]
  exact R.mul_mem (hG _ _) (R.add_mem (natCast_mem R _) R.one_mem)

variable [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L]

theorem exists_good_combination (h : HypImportedCharts) (W : ValuationSubring K) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
    {Q : Fin m → Place2 K L} (ν : MarkedReductionData W f Q) (hν : ν.HasSimpleMarkedFibersAndDivisor) (d : Derivation K L L) (C : Divisor3 K L)
    (hd : d ≠ 0) (hC : IsDerivationDivisor d C) (k : ℕ) (η : L) (hη : IsNormalizedDifferentialPower W d k (C + ∑ j, point2 (Q j)) f η)
    (B : PowerBasis K⟮f⟯ L) (D : K[X]) (hz : B.gen ∈ hScaleBound10 W.toSubring f) (hOpenAux2 : ∀ n, D.coeff n ∈ W)
    (hEst : W.valuation D.leadingCoeff = 1)
    (hDExpand : aeval f D = ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)) :
    ∃ (c : GaussianRayAgreement K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧ c.h = Polynomial.C p ∧ c.IsChartAtValuation W ⊤ ∧
      c.Good W.toSubring Q ∧ IsSubringUnit (c.ring W.toSubring) (η / c.chartRatio Q d ^ k) := by
  classical
  have hf := ν.tr
  have := finite_dimensional_over_parameter hf
  have hc := h.closure K L W hW f hf
  have hb := h.basic K L W hW
  have hNonzero := hc.2.1
  have hcFour := hc.2.2.2.1
  have hcPow := hc.2.2.2.2.1
  have hMemV := hb.2.2.1
  clear hc hb
  obtain ⟨G, hGAux2, hGinW, hMapG⟩ := exists_monic_minpoly_lift h W hW hf hz
  have hQ := marked_valuation_le_one_and_ev_mem h W hW ν hν
  have hu0 : D.leadingCoeff ≠ 0 := fun e => by simp [e] at hEst
  have hMemW3 : D.leadingCoeff⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, hEst, inv_one])
  obtain ⟨p, hpDef⟩ : ∃ p : K[X], p = Polynomial.C D.leadingCoeff⁻¹ * D *
      ∏ j, (X - Polynomial.C ((Q j).ev f)) := ⟨_, rfl⟩
  have hpPow : p.Monic := by
    rw [hpDef]
    refine Monic.mul ?_ (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
    exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hu0)
  have hpW : ∀ n, p.coeff n ∈ W.toSubring := by
    rw [hpDef]
    refine coeff_mul_mem_of_coeff_mem (coeff_mul_mem_of_coeff_mem (fun n => ?_) fun n => hOpenAux2 n)
      (coeff_prod_mem_of_coeff_mem _ _ fun j _ => X_sub_C_coeff_mem (hQ j).2)
    rw [coeff_C]
    split_ifs
    exacts [hMemW3, W.zero_mem]
  let c : GaussianRayAgreement K L m := ⟨f, B.gen, G, Polynomial.C p, none⟩
  have hh : c.val c.h = aeval f p := val_C c p
  have hEvalNonzero2 : aeval f p ≠ 0 := fun e => hf ⟨p, hpPow.ne_zero, e⟩
  have hEvalFactorization : aeval f p = algebraMap K L D.leadingCoeff⁻¹ * aeval f D *
      ∏ j, (f - algebraMap K L ((Q j).ev f)) := by
    simp [hpDef, map_prod]
  have hP0 : ∏ j, (f - algebraMap K L ((Q j).ev f)) ≠ 0 := fun e => hEvalNonzero2 (by rw [hEvalFactorization, e, mul_zero])
  have hD0 : aeval f D ≠ 0 := fun e => hEvalNonzero2 (by rw [hEvalFactorization, e, mul_zero, zero_mul])
  have hu' : algebraMap K L D.leadingCoeff⁻¹ ≠ 0 := by simpa using hu0
  have hInv16 : ∀ R : Subring K, (aeval f p)⁻¹ ∈ c.ring R := fun R => by
    rw [← hh]
    exact mem_gen_of_mem (by simp)
  have hTSq : ∀ R : Subring K, W.toSubring ≤ R → (aeval f D)⁻¹ ∈ c.ring R := fun R hR => by
    have e : (aeval f D)⁻¹ = algebraMap K L D.leadingCoeff⁻¹ * (∏ j, (f - algebraMap K L ((Q j).ev f))) *
        (aeval f p)⁻¹ := by
      rw [hEvalFactorization]
      field_simp
      rw [div_self (by simpa using hu0)]
    rw [e]
    refine Subring.mul_mem _ (Subring.mul_mem _ (algebraMap_mem_gen (hR hMemW3)) (Subring.prod_mem _ fun j _ =>
      Subring.sub_mem _ (mem_gen_of_mem (Set.mem_insert _ _)) (algebraMap_mem_gen (hR (hQ j).2)))) (hInv16 R)
  have hPowBound8 : ∀ i : ℕ, B.gen ^ i ∈ hScaleBound10 W.toSubring f := fun i => Subring.pow_mem _ hz i
  have hWSpec : ∀ y, y ∈ hScaleBound10 W.toSubring f → y ∈ hScaleBound10 (⊤ : Subring K) f := fun y hy => ((hcPow y).1 hy).1
  have hdisc : ∀ R : Subring K, W.toSubring ≤ R →
      ((Algebra.discr K⟮f⟯ B.basis : K⟮f⟯) : L)⁻¹ ∈ c.ring R := fun R hR => hDExpand ▸ hTSq R hR
  have hSubringAux : ∀ R : Subring K, W.toSubring ≤ R → ∀ y,
      (∀ i : Fin B.dim, ((Algebra.trace K⟮f⟯ L (y * B.gen ^ (i : ℕ)) : K⟮f⟯) : L) ∈ gen R {f}) →
        y ∈ c.ring R := fun R hR y hy =>
    mem_chart_ring_of_trace_pairings B R c rfl rfl (hdisc R hR) (fun i j => gen_mono hR le_rfl
      (trace_mem_gen_of_integral h W hW hf (Subring.mul_mem _ (hPowBound8 _) (hPowBound8 _)))) hy
  have hRingMemBase : ∀ y ∈ hScaleBound10 W.toSubring f, y ∈ c.ring W.toSubring := fun y hy =>
    hSubringAux _ le_rfl y fun i => trace_mem_gen_of_integral h W hW hf (Subring.mul_mem _ hy (hPowBound8 _))
  have hRingMemTop : ∀ y ∈ hScaleBound10 (⊤ : Subring K) f, y ∈ c.ring ⊤ := fun y hy =>
    hSubringAux _ le_top y fun i => trace_mem_gen_top_of_integral h hf (Subring.mul_mem _ hy (hWSpec _ (hPowBound8 _)))
  have hCoeffEval2 : c.val (derivative G) = aeval B.gen (derivative (minpoly K⟮f⟯ B.gen)) := by
    rw [val_eq_eval_map, ← Polynomial.derivative_map, hMapG, Polynomial.derivative_map, eval_map_algebraMap]
  have hg'inv : ∀ R : Subring K, W.toSubring ≤ R → (c.val (derivative G))⁻¹ ∈ c.ring R :=
    fun R hR => hSubringAux R hR _ fun i => by
      rw [hCoeffEval2, trace_inv_derivative_mul_gen_pow B i]
      split_ifs
      · simp
      · simp
  have hDerivativeMem : c.val (derivative G) ∈ c.ring W.toSubring := val_mem_ring_of_coeff_mem c (derivative_coeff_mem hGinW)
  have hgZero : c.val (derivative G) ≠ 0 := by
    rw [hCoeffEval2]
    exact (Algebra.IsSeparable.isSeparable K⟮f⟯ B.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have hRoot5 : c.val c.G = 0 := by
    change c.val G = 0
    rw [val_eq_eval_map]
    change (G.map (aeval f).toRingHom).eval B.gen = 0
    rw [hMapG, eval_map_algebraMap, minpoly.aeval]
  have hpV : ∀ V ∈ residualTranscendenceLocus W f, aeval f p ∈ V.V := fun V hV => ((hMemV V).2.2.2 f hV).2 p |>.2 hpW
  have hVal2 : ∀ x : L, (∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) →
      (∀ P : Place2 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 x ≤ 1) → x ∈ c.ring W.toSubring := by
    intro x hxV hxP
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Subring.zero_mem _
    obtain ⟨S, hS⟩ : ∃ S : Finset (Place2 K L), ∀ P : Place2 K L, P.1 (aeval f p) ≠ 1 → P ∈ S :=
      ⟨(finite_valuation_ne_one3 hEvalNonzero2).toFinset, fun P hP =>
        (Set.Finite.mem_toFinset _).2 (show P ∈ {P : Place2 K L | P.1 (aeval f p) ≠ 1} from hP)⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.sup fun P => (-P.ord2 x).toNat := ⟨_, rfl⟩
    have hy : aeval f p ^ n * x ∈ hScaleBound10 W.toSubring f := by
      refine (hcPow _).2 ⟨(hcFour _).2 fun P hP => ?_, fun V hV =>
        Subring.mul_mem _ (Subring.pow_mem _ (hpV V hV) _) (hxV V hV)⟩
      by_cases hP1 : P.1 (aeval f p) = 1
      · rw [map_mul, map_pow, hP1, one_pow, one_mul]
        exact hxP P hP hP1
      · have hpP : P.1 (aeval f p) < 1 := lt_of_le_of_ne (valuation_aeval_le_one4 P hP p) hP1
        have h1 : 0 < P.ord2 (aeval f p) := (P.order_pos_iff_valuation_lt_one hEvalNonzero2).2 hpP
        have h2 : (-P.ord2 x).toNat ≤ n := hn ▸ Finset.le_sup (f := fun P => (-P.ord2 x).toNat) (hS P hP1)
        rw [← P.order_nonneg_iff_valuation_le_one2, P.order_mul3 (pow_ne_zero _ hEvalNonzero2) hx0, ← zpow_natCast, P.order_zpow2]
        have h3 : ((-P.ord2 x).toNat : ℤ) ≤ n := by exact_mod_cast h2
        have h4 : -P.ord2 x ≤ ((-P.ord2 x).toNat : ℤ) := Int.self_le_toNat _
        nlinarith
    have e : x = aeval f p ^ n * x * ((aeval f p)⁻¹) ^ n := by
      rw [mul_comm (aeval f p ^ n), mul_assoc, ← mul_pow, mul_inv_cancel₀ hEvalNonzero2, one_pow, mul_one]
    rw [e]
    exact Subring.mul_mem _ (hRingMemBase _ hy) (Subring.pow_mem _ (hInv16 _) _)
  have hreg : ∀ P : Place2 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → ∀ y ∈ c.ring ⊤, P.1 y ≤ 1 := by
    intro P hP hP1 y hy
    have hle : c.ring ⊤ ≤ P.1.valuationSubring.toSubring := by
      refine gen_le_iff.2 ⟨fun a _ => valuation_constant_le_one P a, fun y hy => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hP
      · exact (hcFour _).1 (hWSpec _ hz) P hP
      · change P.1 (c.val c.h)⁻¹ ≤ 1
        rw [hh, map_inv₀, hP1, inv_one]
    exact hle hy
  have hdfNe : d f ≠ 0 := derivation_ne_zero_of_transcendental3 hd hf
  have hDerivativeVal2 : ∀ P : Place2 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (d f) = P.1 (d P.u) := by
    intro P hP hP1
    obtain ⟨w, hw, hw1⟩ := exists_integral_with_order_one h hf P hP
    have hdAux := deriv_div_deriv_mem_chart_ring c d hdfNe hRoot5 hgZero (hg'inv ⊤ le_top) w (hRingMemTop w hw)
    have e : d w = d w / d f * d f := (div_mul_cancel₀ _ hdfNe).symm
    have h1 : P.1 (d w) ≤ P.1 (d f) := by
      rw [e, map_mul]
      exact mul_le_of_le_one_left' (hreg P hP hP1 _ hdAux)
    have h2 := (deriv_uniformizer_ne_zero_and_val_eq hd P hw1).2
    exact le_antisymm (valuation_derivation_le_uniformizer d P hP) (h2 ▸ h1)
  have hoff : ∀ j, (Q j).1 (aeval f p) < 1 := by
    intro j
    rw [hEvalFactorization, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul, map_mul]
    have h1 := (Q j).valuation_sub_ev_lt_one (hQ j).1
    have h2 : (Q j).1 (∏ i ∈ Finset.univ.erase j, (f - algebraMap K L ((Q i).ev f))) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one fun i _ => (Q j).1.map_sub_le (hQ j).1 (valuation_constant_le_one _ _)
    have h3 : (Q j).1 (algebraMap K L D.leadingCoeff⁻¹) * (Q j).1 (aeval f D) ≤ 1 :=
      mul_le_one' (valuation_constant_le_one _ _) (valuation_aeval_le_one4 _ (hQ j).1 D)
    exact ((mul_le_of_le_one_left' h3).trans (mul_le_of_le_one_right' h2)).trans_lt h1
  obtain ⟨vector_field_vanishes_of_kernel, hV0⟩ := hNonzero
  have hQuotientNe : η / d f ^ k ≠ 0 := fun e => by simpa [e] using hη.1 vector_field_vanishes_of_kernel hV0
  have hEta : η ≠ 0 := fun e => hQuotientNe (by rw [e, zero_div])
  have hQuotientUnit : ∀ V ∈ residualTranscendenceLocus W f, η / d f ^ k ∈ V.V ∧ (η / d f ^ k)⁻¹ ∈ V.V := fun V hV =>
    ⟨(V.V.valuation_le_one_iff _).1 (hη.1 V hV).le,
      (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, hη.1 V hV, inv_one])⟩
  have hQuotientValOne : ∀ P : Place2 K L, P.1 f ≤ 1 → P.1 (aeval f p) = 1 → P.1 (η / d f ^ k) = 1 := by
    intro P hP hP1
    have hPQ : ∀ j, Q j ≠ P := fun j e => (hoff j).ne (e ▸ hP1)
    have ho : P.ord2 η = k * P.ord2 (d P.u) := by
      rw [hη.2 P hP]
      simp [hPQ, hC P]
    have hDf2 : P.ord2 (d f) = P.ord2 (d P.u) := by simp [Place2.ord2, hDerivativeVal2 P hP hP1]
    have e : η = η / d f ^ k * d f ^ (k : ℤ) := by
      rw [zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hdfNe)]
    have hScaledBound3 : P.ord2 (η / d f ^ k) = 0 := by
      have := congrArg P.ord2 e
      rw [P.order_mul3 hQuotientNe (zpow_ne_zero _ hdfNe), P.order_zpow2, hDf2, ho] at this
      linarith
    rw [P.v_eq_sum_V hQuotientNe, hScaledBound3, neg_zero, WithZero.exp_zero]
  have hElementMem : η / d f ^ k ∈ c.ring W.toSubring := hVal2 _ (fun V hV => (hQuotientUnit V hV).1)
    fun P hP hP1 => (hQuotientValOne P hP hP1).le
  have hInvQuotientMem : (η / d f ^ k)⁻¹ ∈ c.ring W.toSubring := hVal2 _ (fun V hV => (hQuotientUnit V hV).2)
    fun P hP hP1 => by rw [map_inv₀, hQuotientValOne P hP hP1, inv_one]
  have hlog : c.chartRatio Q d = d f / c.val (derivative G) := by
    simp [GaussianRayAgreement.chartRatio, GaussianRayAgreement.residualTerm, c]
  have e : η / c.chartRatio Q d ^ k = η / d f ^ k * c.val (derivative G) ^ k := by
    rw [hlog, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  have hdeg : G.natDegree = finrank K⟮f⟯ L := by
    have h1 : (G.map (aeval f).toRingHom).natDegree = G.natDegree :=
      natDegree_map_eq_of_injective (transcendental_iff_injective.1 hf) G
    rw [← h1, hMapG, natDegree_map, B.natDegree_minpoly, B.finrank]
  have htop : K⟮f, B.gen⟯ = ⊤ := by
    have h1 : K⟮f⟯⟮B.gen⟯ = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin K⟮f⟯ {B.gen} := by rw [B.adjoin_gen_eq_top]; trivial
      exact IntermediateField.algebra_adjoin_le_adjoin _ _ hx
    rw [← adjoin_simple_adjoin_simple, h1, IntermediateField.restrictScalars_top]
  refine ⟨c, p, rfl, hpPow, rfl, ⟨hz, fun y hy => hRingMemBase y hy, fun _ _ => trivial⟩, ?_, ?_⟩
  · refine ⟨hf, hGAux2, hdeg, hRoot5, htop, fun i j => ⟨hGinW i j, ?_⟩, hh ▸ hEvalNonzero2,
      ⟨derivative G, Set.mem_insert_of_mem _ (Set.mem_insert _ _), hgZero, hDerivativeMem, hg'inv _ le_rfl⟩,
      fun j _ => Or.inr (hh ▸ hoff j),
      fun j hj => absurd hj (by simp [c])⟩
    change ((Polynomial.C p).coeff i).coeff j ∈ W.toSubring
    rw [coeff_C]
    split_ifs
    exacts [hpW j, W.zero_mem]
  · rw [e]
    refine ⟨mul_ne_zero hQuotientNe (pow_ne_zero _ hgZero), Subring.mul_mem _ hElementMem (Subring.pow_mem _ hDerivativeMem _), ?_⟩
    rw [mul_inv, ← inv_pow]
    exact Subring.mul_mem _ hInvQuotientMem (Subring.pow_mem _ (hg'inv _ le_rfl) _)

end ArithmeticCore.Pipeline.DiscriminantBasis
