/- Reading edition
Derives bounded integer relations from height estimates and constructs number field models
from analytic coordinates to establish period lattice realizations in every dimension.
-/

import P.ExplicitBounds.G.GaloisDescentAndThetaImageEquations
import P.ExplicitBounds.I.InvariantThetaSystemAlgebraization
import P.ExplicitBounds.T.ThetaCoordinatesAndPeriodParametrization
import P.Periods.E.ExplicitArithmeticAndThetaBoundFunctions
import P.Periods.A.AlgebraicThetaValuesAtEvenLevels
import P.Periods.T.ThetaHeightAndNormalizedExponential

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open NumberField Height Matrix Module Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

theorem AlgebraicThetaPoint.exists_level_eight_log_height_le (z : AlgebraicThetaPoint g M K) (M₀ : M ≠ 0) (hBound104 : 8 ∣ M) :
    ∃ (y : _ → K) (κ : ℂ), thetaConstantsLevelEight z.Ω = κ • (z.i ∘ y) ∧ logHeight y ≤ logHeight z.y := by
  obtain ⟨x, ⟨κ, -, hκ⟩, hx⟩ := theta_height_at_division_points g 8 M K z M₀ hBound104 0
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨j, rfl⟩ := hBound104
  have j₀ : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have e : z.i (ζ ^ j ^ 2) = Complex.exp (π * Complex.I / 64) := by
    rw [map_pow, hζ, expPiI, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    norm_num
  generalize ζ ^ j ^ 2 = η at e
  have one : η ^ 128 = 1 := z.i.injective (by
    rw [map_pow, e, map_one, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  refine ⟨fun c => η ^ (∑ i, (c.1 i * c.2 i : ℕ)) * x c, κ, funext fun c => ?_,
    (log_height_eq_of_abs_eq fun v c => ?_).trans_le hx⟩
  · have t : scaledLatticePoint (ν := Fin g) (8 * j) 0 = 0 := by ext <;> simp [scaledLatticePoint, integerToRealPair]
    rw [Pi.smul_apply, Function.comp_apply, map_mul, map_pow, e, smul_eq_mul, mul_left_comm,
      show κ * z.i (x c) = _ from (congrFun hκ c).symm, t, ← Complex.exp_nat_mul]
    simp only [thetaCoordinate2, thetaJetMatrix, of_apply, jets2, symplecticPairing3, zero_add, Prod.fst_zero,
      Prod.snd_zero, dotProduct_zero, sub_zero,
      expPiI, Option.elim, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        ← tsum_mul_left, thetaConstantsLevelEight]
    refine tsum_congr fun l => ?_
    rw [← Complex.exp_add]
    congr 1
    simp only [boundedToRealPair, dotProduct_add]
    push_cast
    rw [mul_add, mul_add, add_left_comm]
    congr 1
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [complexifyVector]; push_cast; ring
  · have : v η = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 128) (by decide)).1 (by
      rw [← v.map_pow, one, v.map_one])
    simp [this]

theorem norm_embedding_le_mul_height4 (φ : K →+* ℂ) (z : K) : ‖φ z‖ ≤ mulHeight₁ z := by
  classical
  rw [NumberField.mulHeight₁_eq]
  have h1 : (1 : ℝ) ≤ ∏ᶠ v : FinitePlace K, max (v z) 1 := one_le_finprod fun v => le_max_right _ _
  have h2 : ‖φ z‖ ≤ ∏ v : InfinitePlace K, max (v z) 1 ^ v.mult := by
    calc ‖φ z‖ = InfinitePlace.mk φ z := (InfinitePlace.apply φ z).symm
      _ ≤ max (InfinitePlace.mk φ z) 1 := le_max_left _ _
      _ ≤ max (InfinitePlace.mk φ z) 1 ^ (InfinitePlace.mk φ).mult :=
          le_self_pow₀ (le_max_right _ _) (InfinitePlace.mult_ne_zero)
      _ ≤ _ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ))]
        refine le_mul_of_one_le_right (by positivity) ?_
        exact Finset.prod_induction _ (fun a => (1 : ℝ) ≤ a)
          (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
          fun v _ => one_le_pow₀ (le_max_right _ _)
  exact h2.trans (le_mul_of_one_le_right (by positivity) h1)

private theorem mem_boundedIntegerLists_of_natAbs_le {b : ℕ} {l : List ℤ} (h : ∀ a ∈ l, a.natAbs ≤ b) :
    l ∈ boundedIntegerLists b l.length := by
  induction l with
  | nil => exact .head _
  | cons a l ih =>
    rw [boundedIntegerLists, List.length_cons, Function.iterate_succ_apply']
    have := h a (.head _)
    exact List.mem_flatMap.2 ⟨l, ih fun c m => h c (.tail _ m), List.mem_map.2 ⟨a, List.mem_map.2
      ⟨(a + b).toNat, List.mem_range.2 (by omega), by omega⟩, rfl⟩⟩

theorem computable_height_coefficient_lists :
    Computable fun H => boundedIntegerLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1) := by
  have step : Computable fun x : (ℕ × ℕ) × List (List ℤ) =>
      x.2.flatMap fun l => (PrimitiveRecursiveBounds.integersInSymmetricInterval x.1.1).map (· :: l) := by fun_prop
  have two : Computable₂ boundedIntegerLists := ComputableOperations.computable_iterate4 step .snd (.const _)
  exact two.comp (by fun_prop) .succ

theorem le_sum_map_range (f : ℕ → ℕ) {i k : ℕ} (h : i ≤ k) : f i ≤ ((List.range (k + 1)).map f).sum :=
  List.single_le_sum (fun _ _ =>
    Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le h)))

private theorem foldr_horner_eq_sum {k : ℕ} (a : Fin k → ℤ) (x : ℂ) :
    (List.ofFn a).foldr (fun (a : ℤ) s => a + x * s) 0 = ∑ i, a i * x ^ i.1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [Fin.sum_univ_succ, ih, Finset.mul_sum, pow_succ', mul_left_comm]

theorem exists_bounded_annihilating_list (i : K →+* ℂ) {x : K} (hd : finrank ℚ K ≤ H) (hx : mulHeight₁ x ≤ H) :
    ∃ l ∈ boundedIntegerLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1), (∃ a ∈ l, a ≠ 0) ∧
      l.foldr (fun (a : ℤ) s => a + i x * s) 0 = 0 := by
  obtain ⟨d, d₀, hHAux7, int⟩ := exists_nat_le_mulHeight₁ x
  have H₁ : (1 : ℝ) ≤ H := (one_le_mulHeight₁ x).trans hx
  have eq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ int
  have deg : (minpoly ℤ (d * x)).natDegree ≤ H := by
    rw [← (minpoly.monic int).natDegree_map (algebraMap ℤ ℚ), ← eq]
    exact (minpoly.natDegree_le _).trans hd
  refine ⟨List.ofFn fun j : Fin (H + 1) => (minpoly ℤ (d * x)).coeff j * d ^ j.1, ?_,
    ⟨_, List.mem_ofFn.2
    ⟨⟨_, Nat.lt_succ_of_le deg⟩, rfl⟩, by simp [(minpoly.monic int).coeff_natDegree, d₀]⟩, ?_⟩
  · refine (List.length_ofFn ▸ mem_boundedIntegerLists_of_natAbs_le (List.forall_mem_ofFn_iff.2 fun j => ?_) :)
    have b := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (B := H * H) (x := d * x) (fun φ => by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (hHAux7.trans hx) ((norm_embedding_le_mul_height4 φ x).trans hx) (norm_nonneg _) H.cast_nonneg) j
    rw [eq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, max_eq_left (by
      nlinarith)] at b
    rw [← Nat.cast_le (α := ℝ), Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine mul_le_mul (b.trans (mul_le_mul (pow_le_pow_right₀ (by nlinarith) hd) ?_ (by
      positivity) (by positivity)))
      ((pow_le_pow_left₀ d.cast_nonneg (hHAux7.trans hx) _).trans (pow_le_pow_right₀ H₁ j.is_le)) (by
        positivity)
      (by positivity)
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos hd)
  · have e := congrArg i (minpoly.aeval ℤ (d * x))
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le deg), Finset.sum_range, map_sum, map_zero] at e
    rw [foldr_horner_eq_sum, ← e]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_pow, mul_assoc]

theorem mul_height_ratio_le {ι : Type} [Finite ι] (y : ι → K) (c c' : ι) :
    mulHeight₁ (y c / y c') ≤ mulHeight y := by
  refine (mulHeight₁_div_eq_mulHeight _ _).trans_le (le_of_eq_of_le (congrArg _ ?_)
    (mulHeight_comp_le ![c, c'] y))
  ext j
  fin_cases j <;> rfl

theorem exists_small_prime_places (K : AlgebraicIntermediateField2) [NumberField K] (n : ℕ) : ∃ S : Finset (Place4 K),
    (∀ w ∉ S, ∀ E : PadicEmbeddingAtPlace w, n < E.p) ∧ ∑ w ∈ S,
      log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * n.factorial := by
  have ne : Ideal.span {(n.factorial : 𝓞 K)} ≠ 0 := by simp [Nat.factorial_ne_zero]
  refine ⟨(Ideal.finite_factors ne).toFinset, fun w hw E => not_le.1 fun c => hw ?_, ?_⟩
  · refine (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 (w.asIdeal.mem_of_dvd
      (Nat.cast_dvd_cast (E.prime.out.dvd_factorial.2 c)) ((E.above _).2 ?_)))
    have : E.e (((E.p : 𝓞 K) : K) : AlgebraicClosureRat) = algebraMap ℚ_[E.p] _ E.p := by simp
    rw [this, norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hNonzero (w : Place4 K) : Ideal.absNorm w.asIdeal ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hd := _root_.map_dvd Ideal.absNorm (Finset.prod_dvd_of_coprime
    (t := (Ideal.finite_factors ne).toFinset)
    (fun v _ w _ c => v.isCoprime_of_ne w c) fun w => (Ideal.finite_factors ne).mem_toFinset.1)
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hd
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (hNonzero w), ← Nat.cast_prod]
  refine (log_le_log (Nat.cast_pos.2 (Finset.prod_ne_zero_iff.2 fun w _ => hNonzero w).bot_lt)
    (Nat.cast_le.2 (Nat.le_of_dvd (by positivity) hd))).trans ?_
  rw [Nat.cast_pow, log_pow]
  gcongr
  exact log_le_self (Nat.cast_nonneg _)

theorem degree_bound_le_aux {D : ℕ} {s : ℝ} (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (hs : s ≤ finrank ℚ K * n.factorial) : D ≤ D * (n * n.factorial + n + 1) ∧
      D * (s + log |(discr K : ℝ)| + 1) ≤ (D * (n * n.factorial + n + 1) : ℕ) := by
  refine ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _), ?_⟩
  push_cast
  gcongr
  · exact hs.trans (by gcongr; exact hK.1)
  · rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hK.2)

theorem mul_height_le_three_pow_of_log_height {ι : Type} [Finite ι] {y : ι → K} (h : logHeight y ≤ H) :
    mulHeight y ≤ (3 ^ H : ℕ) := by
  rw [← exp_log (mulHeight_pos y), ← logHeight_eq_log_mulHeight, Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le _)
  rwa [exp_one_pow, exp_le_exp]

theorem AlgebraicThetaPoint.period_bound_of_height {L : AlgebraicIntermediateField2} [NumberField L] (z : AlgebraicThetaPoint g M L) (M₀ : M ≠ 0)
    (hBound104 : 8 ∣ M)
    (hL : finrank ℚ L ≤ H) (h : logHeight z.y ≤ H) : HasAlgebraicThetaNullOfHeight (3 ^ H) z.Ω :=
  have ⟨y, κ, e, hy⟩ := z.exists_level_eight_log_height_le M₀ hBound104
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (Nat.lt_pow_self (by
    decide)).le, mul_height_le_three_pow_of_log_height (hy.trans h)⟩

end Reduction24

end

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.ThetaAlgebraization
    ArithBounds.CoordinateBoundParameters
namespace Reduction24

open MvPolynomial Matrix

def AbelianUniformizationExists : Prop :=
  ∀ g, ∃ (K : AlgebraicIntermediateField2) (_ : NumberField K) (X : AbelianVariety5 K) (σ : K →+* ℂ) (U : _)
  (t : Fin (dimension6 X) → _) (u : _ →+ Points4 X σ)
    (Ω N : Matrix (Fin (dimension6 X)) (Fin (dimension6 X)) ℂ),
  dimension6 X = g ∧ IsNormalizedUniformization2 (U := U) t u ∧ IsPeriodMatrix Ω ∧ N.det ≠ 0 ∧
    ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dimension6 X) → ℤ, v = fromCols Ω 1 *ᵥ fun j =>
      (m j : ℂ)

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
  {e : RationalAlgebraicClosure →+* ℂ} {Λ : AddSubgroup E} {f : E → ι → ℂ}

theorem exists_finite_fixing_set3 (h : ProjectiveLatticeUniformization e Λ f) :
    ∃ s : Finset RationalAlgebraicClosure, ∀ σ : RingAut ℂ, (∀ x ∈ s, σ (e x) = e x) →
    ∀ z, ∃ w, thetaConjugate f σ z w := by
  classical
  obtain ⟨t, ht, sp⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι RationalAlgebraicClosure)
    {p : MvPolynomial ι RationalAlgebraicClosure | ∀ z, eval₂ e (f z) p = 0}).1 (IsNoetherian.noetherian _)
  refine ⟨t.biUnion coeffs, fun σ hσ z => ThetaParametrization.exists_smul_of_homogeneous_equations ⟨h.diff, h.ne, h.inj,
    h.vanishing4, h.exists_compact, h.alg⟩
    (fun k => h.ne z (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))) fun p _
      _ hp => ?_⟩
  refine (Submodule.span_le (p := RingHom.ker (eval₂Hom e fun i => σ (f z i)))).2 (fun q hq => ?_)
    (sp.le (Submodule.subset_span hp))
  have := congrArg σ (ht hq z)
  rw [map_zero, eval₂_eq, map_sum] at this
  refine (eval₂_eq _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun d hd => ?_) this)
  rw [map_mul, hσ _ (Finset.mem_biUnion.2 ⟨q, hq, coeff_mem_coeffs _ (mem_support_iff.1 hd)⟩)]
  simp

theorem isAlgebraicPeriod_addition (h : ProjectiveLatticeUniformization e Λ f) :
    ProjectiveLatticeUniformization e (Λ.prod Λ) fun (z : E × E) (x : Fin 3 → ι) => ∏ j,
      f (![z.1, z.2, z.1 + z.2] j) (x j) := by
  let T : E × E →L[ℂ] (Fin 3 → E) := .pi ![.fst ℂ E E, .snd ℂ E E, .fst ℂ E E + .snd ℂ E E]
  have hT : ∀ z, ![z.1, z.2, z.1 + z.2] = T z := fun z => funext fun j => by fin_cases j <;> rfl
  have mem : ∀ z, (T z ∈ AddSubgroup.pi Set.univ fun _ => Λ) ↔ z ∈ Λ.prod Λ := fun z =>
    ⟨fun k => ⟨k 0 trivial, k 1 trivial⟩, fun k j _ => by
      fin_cases j
      exacts [k.1, k.2, add_mem k.1 k.2]⟩
  have p := h.pow 3
  obtain ⟨C, hC, hC'⟩ := h.exists_compact
  simp only [hT]
  refine ⟨p.diff.comp T.differentiable, fun z => p.ne _, fun z w => (p.inj _ _).trans (by
    rw [← map_sub, mem]),
    fun z t c k => ?_, ⟨C ×ˢ C, hC.prod hC, fun z => ?_⟩,
    fun z n n₀ k => p.alg _ n n₀ (by rwa [← map_nsmul, mem])⟩
  · have := p.vanishing4 (T z) (T t) c
      ((DFunLike.congr_fun ((p.diff _).hasFDerivAt.comp z T.hasFDerivAt).fderiv t).symm.trans k)
    exact Prod.ext (congrFun this 0) (congrFun this 1)
  · obtain ⟨a, ha, ha'⟩ := hC' z.1
    obtain ⟨b, hb, hb'⟩ := hC' z.2
    exact ⟨(a, b), ⟨ha, hb⟩, ha', hb'⟩

theorem exists_abelian_model (h : ProjectiveLatticeUniformization e Λ f) :
    ∃ (K : AlgebraicIntermediateField) (_ : NumberField K) (A : AbelianVariety4 K) (c u : _),
      ThetaUniformization2 e A c Λ f u := by
  obtain ⟨s, hs⟩ := exists_finite_fixing_set3 (isAlgebraicPeriod_addition h)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set RationalAlgebraicClosure)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  refine ⟨IntermediateField.adjoin ℚ s, {}, h.exists_abelianVariety_realization _ fun σ hσ => ?_⟩
  have key : ∀ z z', ∃ w w', thetaConjugate f σ z w ∧ thetaConjugate f σ z' w' ∧
    thetaConjugate f σ (z + z') (w + w') := fun z z' => by
    obtain ⟨w, c, k⟩ := hs σ (fun x hx => hσ x (IntermediateField.subset_adjoin _ _ hx)) (z, z')
    simp only [map_prod] at k
    have := (tensor_proportional_iff (a := fun j i => σ (f (![z, z', z + z'] j) i)) fun j k =>
      h.ne _ (funext fun i => σ.injective ((congrFun k i).trans (map_zero σ).symm))).1 ⟨c, k⟩
    exact ⟨_, _, this 0, this 1, this 2⟩
  refine exists_quotient_conjugation h (Q := thetaConjugate f σ) (fun z =>
    (key z 0).imp fun _ ⟨_, k, _⟩ => k) (fun z w z' w' a b => ?_) fun _ _ => id
  obtain ⟨v, v', a', b', k⟩ := key z z'
  rw [thetaConjugate_iff_sub_mem_lattice h k, add_sub_add_comm]
  exact add_mem ((thetaConjugate_iff_sub_mem_lattice h a').1 a) ((thetaConjugate_iff_sub_mem_lattice h b').1 b)

theorem exists_period_lattice_realization : AbelianUniformizationExists := by
  intro g
  obtain ⟨τ, hτ, -, -, key⟩ := exists_tau_avoiding_finite_set Set.finite_empty
  have h := isPeriodMatrix_scalar_diagonal (ν := Fin g) hτ
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : RationalAlgebraicClosure →+* ℂ := (IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[ℚ] ℂ)
  obtain ⟨Λ, hΛ, k⟩ := exists_theta_parametrization h
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  have tor : ProjectiveLatticeUniformization e Λ (holomorphicThetaCoordinates 4 _) :=
    ⟨k.diff, k.ne, k.inj, k.vanishing4, k.exists_compact, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, mem_standard_lattice_iff_int_pair] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key g (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ :=
      theta_height_at_division_points g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => Embedding6.exists_preimage_of_is_algebraic e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : scaledLatticePoint (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [scaledLatticePoint, lattice_cast_zsmul, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show thetaCoordinate2 4 _ _ = thetaCoordinates 4 _ a from funext fun b =>
      theta_coord_eq_translate h _ b, h.theta_coords_eq_phase_smul,
      ← eq_inv_smul_iff₀ (exp_pi_i_ne_zero _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := exists_abelian_model tor
  obtain rfl : dimension6 ⟨A.X, A.grp, A.proper, A.integral⟩ = g :=
    (hu.dimension_eq_complex_finrank tor).trans (by simp)
  obtain ⟨U, t, w, hw⟩ := exists_uniformization ⟨A.X, A.grp, A.proper, A.integral⟩ (e.comp (algebraMap K _))
  obtain ⟨T, hT⟩ := hu.exists_linear_equiv_from_exp tor (w := w) ⟨hw.1, hw.2, hw.3, hw.4⟩
  refine ⟨K, ‹_›, ⟨A.X, A.grp, A.proper, A.integral⟩, _, U, t, w, _,
    LinearMap.toMatrix' T.symm.toLinearMap, rfl, hw, h,
    ?_, fun v => ?_⟩
  · rw [LinearMap.det_toMatrix']
    exact T.symm.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨a, rfl⟩ := P.surjective v
  rw [← hP] at hΛ
  have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols (diagonal fun _ => τ) 1 *ᵥ fun j => (m j : ℂ)) =
      P (integerToRealPair (m ∘ .inl, m ∘ .inr)) := fun m => by
    rw [hP, fromCols_mulVec, one_mulVec]
    rfl
  refine (Eq.congr_left ((hT _).trans (congrArg u (?_ : _ = P a)))).trans
    ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (mem_standard_lattice_iff_int_pair.trans ?_)))
  · rw [LinearMap.toMatrix'_mulVec]
    exact T.apply_symm_apply _
  · exact ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (congrArg P hl).trans (e₁ (Sum.elim l.1 l.2)).symm⟩,
      fun ⟨m, hm⟩ => ⟨_, P.injective (hm.trans (e₁ m))⟩⟩

end Reduction24

end
