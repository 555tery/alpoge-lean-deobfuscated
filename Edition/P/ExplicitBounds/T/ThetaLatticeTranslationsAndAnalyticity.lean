/- Reading edition
Establishes lattice representatives, analyticity of theta series and their coordinate
families, and transformation formulas for twisted translations and even-level theta
coordinates.
-/

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import P.ExplicitBounds.P.PlacesFromPadicEmbeddings
import P.ExplicitBounds.A.AnalyticityFromComplexLineDerivatives
import P.ExplicitBounds.T.ThetaSeriesBoundsAndShiftedProductLaws

namespace ArithBounds.CoordinateBoundParameters

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ →
    k} {θ : RationalCoordinatePair n → k}
  {a b c l : RationalCoordinatePair n}

omit [Fintype n] [DecidableEq n] in
theorem mem_lattice_iff_integral_coords : a ∈ integerLattice2 n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧
    ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [integerLattice2, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    eq_comm]

omit [DecidableEq n] in
theorem dot_product_integral_of_integral2 {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (hWitness : ∀ i, ∃ z : ℤ,
    v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using hWitness
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem symplectic_pairing_integral2 (ha : a ∈ integerLattice2 n) (hb : b ∈ integerLattice2 n) :
    ∃ z : ℤ, rationalSymplecticPairing a b = z := by
  obtain ⟨s, hs⟩ :=
    dot_product_integral_of_integral2 (mem_lattice_iff_integral_coords.1 ha).1
    (mem_lattice_iff_integral_coords.1 hb).2
  obtain ⟨t, ht⟩ :=
    dot_product_integral_of_integral2 (mem_lattice_iff_integral_coords.1 ha).2
    (mem_lattice_iff_integral_coords.1 hb).1
  exact ⟨s - t, by rw [rationalSymplecticPairing, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem nsmul_mem_lattice_of_dvd3 {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ integerLattice2 n) :
    N • a ∈ integerLattice2 n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem exists_bounded_lattice_representative (hm : m ≠ 0) (h : m • c ∈ integerLattice2 n) :
    ∃ b : BoundedCoordinatePair n m, c - boundedToRationalPair b ∈ integerLattice2 n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((mem_lattice_iff_integral_coords.1 h).1 i)
  choose t ht using fun i => this _ ((mem_lattice_iff_integral_coords.1 h).2 i)
  exact ⟨(s, t), mem_lattice_iff_integral_coords.2 ⟨hs, ht⟩⟩

theorem character_int_mul_and_ne_zero2 (h : RationalThetaLaws r e θ) (z : ℤ) (s : ℚ) :
    e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end ArithBounds.CoordinateBoundParameters

section

open ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Complex Polynomial Matrix

theorem exists_padic_norm_base {q : ℕ} [Fact q.Prime] (ε : RationalAlgebraicClosure →+* PadicAlgCl q)
    (K : AlgebraicIntermediateField) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K RationalAlgebraicClosure)
  obtain ⟨π, hπ⟩ := (IndexSet.primeOfPadicEmbedding j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((IndexSet.primeOfPadicEmbedding j).valuation K w), ?_⟩⟩
  · rw [← IndexSet.val_le_one_iff_norm_le_one, map_inv₀, hπ, ← WithZero.exp_neg,
      ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact IndexSet.norm_eq_uniformizer_norm_pow j hπ hw

section
variable {n : Type}

theorem mem_lattice_iff_int_pair {a : RationalCoordinatePair n} :
    a ∈ integerLattice2 n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem rational_to_real_injective2 : Function.Injective (rationalToRealPair : RationalCoordinatePair n → RealCoordinatePair n) :=
  fun _a _b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem mem_lattice_iff_real_int_pair {a : RationalCoordinatePair n} :
    a ∈ integerLattice2 n ↔ ∃ l, rationalToRealPair a = integerToRealPair l :=
  mem_lattice_iff_int_pair.trans (exists_congr fun l => by
    rw [← rational_to_real_injective2.eq_iff]
    exact Eq.congr_right (by ext <;> simp [rationalToRealPair, integerToRealPair]))

theorem exists_rational_pair_of_torsion {x : RealCoordinatePair n} (h : isTorsionPair x) :
    ∃ a, rationalToRealPair a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [rationalToRealPair, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [rationalToRealPair, ← this, m0]

variable [Fintype n]

theorem exists_nsmul_mem_lattice (a : RationalCoordinatePair n) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ integerLattice2 n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem lattice_pairing_and_dot_integral2 {a b : RationalCoordinatePair n} (ha : a ∈ integerLattice2 n)
    (hb : b ∈ integerLattice2 n) :
    ∃ s t : ℤ, rationalSymplecticPairing a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := mem_lattice_iff_int_pair.1 ha
  obtain ⟨y, rfl⟩ := mem_lattice_iff_int_pair.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by
    simp [rationalSymplecticPairing, dotProduct], by simp [dotProduct]⟩

end

end ArithBounds.CoordinateBoundParameters

end

section

section

open ArithBounds.HolomorphicDivision
namespace ArithBounds.CoordinateBoundParameters

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : RealCoordinatePair n → ℂ}

theorem analytic_theta_series {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (hPeriod12 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, IsPeriodMatrix (Ω u)) :
      AnalyticOnNhd ℂ (fun u => thetaSeries3 (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold thetaSeries3
  refine analyticOnNhd_tsum_of_local_bound2 hU (fun l => ?_) fun u hu => ?_
  · refine differentiable_exp_pi_i.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (hPeriod12 i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := exists_pos_def_l1_lower_bound (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((hPeriod12 i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), summable_exp_neg_lattice_l1.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact theta_term_norm_le_exp_decay (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem analytic_theta_coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (hPeriod12 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, IsPeriodMatrix (Ω u)) (m : ℕ) :
      AnalyticOnNhd ℂ (fun u => holomorphicThetaCoordinates m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => periodMap (Ω u) (boundedToRealPair b) i) U := by
    intro i
    simp only [periodMap, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (hPeriod12 i j).mul_const _).add_const _
  unfold holomorphicThetaCoordinates
  refine AnalyticOnNhd.mul (analytic_on_nhd_of_differentiable_on hU ?_)
    (analytic_theta_series hU hPeriod12 ?_ h)
  · refine differentiable_exp_pi_i.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem IsPeriodMatrix.exists_period_map_equiv (h : IsPeriodMatrix Ω) :
    ∃ P : RealCoordinatePair n ≃L[ℝ] (n → ℂ), ⇑P = periodMap Ω := by
  let L : RealCoordinatePair n →ₗ[ℝ] (n → ℂ) :=
    { toFun := periodMap Ω
      map_add' := period_map_add
      map_smul' := fun c a => by
        rw [period_map_smul]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : periodMap Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← im_mul_vec_complexify]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [periodMap, complexifyVector] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [periodMap, h2, complexifyVector, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (RealCoordinatePair n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem twisted_translate_comp (k : ℝ) (a b : RealCoordinatePair n) (F : RealCoordinatePair n → ℂ) :
    twisted_translate k a (twisted_translate k b F) = expPiI (k * symplecticPairing3 b a) • twisted_translate k
      (a + b) F := by
  funext x
  simp only [twisted_translate, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← exp_pi_i_add, ← exp_pi_i_add, symplectic_pairing_add_left,
    symplectic_pairing_add_right, add_assoc x]
  congr 2
  push_cast; ring

theorem IsThetaForm.twisted_translate (h : IsPeriodMatrix Ω) (hF : IsThetaForm Ω k F)
    (b : RealCoordinatePair n) : IsThetaForm Ω k (CoordinateBoundParameters.twisted_translate k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z =>
    expPiI (k * (2 * (complexifyVector b.1 ⬝ᵥ z) + complexifyVector b.1 ⬝ᵥ periodMap Ω b)) * f
      (z + periodMap Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (differentiable_exp_pi_i.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [CoordinateBoundParameters.twisted_translate]
    rw [e, period_map_add, ← mul_assoc, ← mul_assoc, ← exp_pi_i_add, ← exp_pi_i_add]
    congr 2
    rw [Prod.fst_add, complexify_vector_add, add_dotProduct, dotProduct_add, dotProduct_add,
      period_dot_swap_of_symm h.1 a b, symplectic_pairing_swap a b]
    push_cast; ring

theorem IsThetaForm.continuous2 (hF : IsThetaForm Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (periodMap Ω) := by
    refine continuous_pi fun i => ?_
    simp only [periodMap, complexifyVector, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (differentiable_exp_pi_i.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, complexifyVector]; fun_prop

theorem IsThetaForm.add {G : RealCoordinatePair n → ℂ} (hF : IsThetaForm Ω k F)
    (hG : IsThetaForm Ω k G) : IsThetaForm Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem IsThetaForm.smul (hF : IsThetaForm Ω k F) (c : ℂ) :
    IsThetaForm Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem IsThetaForm.mul_ne_zero3 (h : IsPeriodMatrix Ω) {k' : ℝ} {G : RealCoordinatePair n →
    ℂ} (hF : IsThetaForm Ω k F) (hG : IsThetaForm Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have hfa2 : f (periodMap Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [exp_pi_i_ne_zero, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    analytic_on_nhd_of_differentiable_on isOpen_univ hg.differentiableOn
  have hRealization : g =ᶠ[nhds (periodMap Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hfa2] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hRealization
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem IsThetaForm.abelianProd (h : IsPeriodMatrix Ω) {α n' : Type} [Fintype α] [Fintype n']
    [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, IsPeriodMatrix (W i)) {l : α → ℝ} {G : α → RealCoordinatePair n' →
      ℂ}
    (hG : ∀ i, IsThetaForm (W i) (l i) (G i)) (T : α → RealCoordinatePair n →ₗ[ℝ] RealCoordinatePair n')
      (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, periodMap (W i) (T i a) = M i *ᵥ periodMap Ω a)
    (hs : ∀ a b, ∑ i, l i * symplecticPairing3 (T i a) (T i b) = k * symplecticPairing3 a b) :
    IsThetaForm Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  let v : RealCoordinatePair n → n → ℂ :=
    fun a => ∑ i, (l i : ℂ) • (complexifyVector (T i a).1 ᵥ* M i) - (k : ℂ) • complexifyVector a.1
  have hWitness : ∀ a b, v a ⬝ᵥ periodMap Ω b =
      ∑ i, (l i : ℂ) * (complexifyVector (T i a).1 ⬝ᵥ periodMap (W i) (T i b)) - k *
        (complexifyVector a.1 ⬝ᵥ periodMap Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ periodMap Ω b = v b ⬝ᵥ periodMap Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (symplecticPairing3 (T i a) (T i b) : ℝ) = k *
      (symplecticPairing3 a b : ℝ) := by
      exact_mod_cast hs a b
    rw [hWitness, hWitness, period_dot_swap_of_symm h.1 a b]
    simp only [fun i => period_dot_swap_of_symm (hW i).1 (T i a) (T i b), mul_add,
      Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (periodMap Ω a) = v a ⬝ᵥ periodMap Ω a := by
    intro a
    change _ = ∑ j, v a j * periodMap Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => expPiI (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (differentiable_exp_pi_i.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← exp_pi_i_sum, ← mul_assoc, ← exp_pi_i_add, hq, hWitness]
    simp only [hM]
    congr 2
    ring

theorem IsPeriodMatrix.theta_is_theta_form (h : IsPeriodMatrix Ω) :
    IsThetaForm Ω 1 (theta7 Ω) := by
  refine ⟨thetaSeries3 Ω, ?_, fun a => by simp [theta7]⟩
  have := analytic_theta_series (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem IsPeriodMatrix.theta_lattice_translation (h : IsPeriodMatrix Ω) (l : (n →
    ℤ) × (n → ℤ)) :
    twisted_translate 1 (integerToRealPair l) (theta7 Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • theta7 Ω := by
  funext a
  simp only [twisted_translate, theta7, Pi.smul_apply, smul_eq_mul]
  rw [period_map_add, theta_series_add_period h.1, ← exp_pi_i_int2, ← mul_assoc, ← mul_assoc,
    ← mul_assoc,
    ← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_add]
  congr 2
  have e : complexifyVector (integerToRealPair l).1 ⬝ᵥ periodMap Ω (integerToRealPair l) =
      complexifyVector (integerToRealPair l).1 ⬝ᵥ Ω *ᵥ complexifyVector (integerToRealPair l).1 +
        ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [periodMap, dotProduct_add]; simp [complexifyVector, integerToRealPair, dotProduct]
  rw [Prod.fst_add, complexify_vector_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add,
    period_dot_swap_of_symm h.1 a (integerToRealPair l), symplectic_pairing_swap a (integerToRealPair l), e,
      two_smul, dotProduct_add]
  push_cast; ring

theorem theta_neg2 (a : RealCoordinatePair n) : theta7 Ω (-a) = theta7 Ω a := by
  simp only [theta7, period_map_neg, theta_series_neg, Prod.fst_neg, complexify_vector_neg,
    neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem IsPeriodMatrix.theta_coords_eq_phase_smul (h : IsPeriodMatrix Ω) (m : ℕ)
    (a : RealCoordinatePair n) :
    thetaCoordinates m Ω a = expPiI
      (m ^ 2 * (complexifyVector a.1 ⬝ᵥ periodMap Ω a)) • holomorphicThetaCoordinates m Ω
      (periodMap Ω a) := by
  funext b
  simp only [thetaCoordinates, holomorphicThetaCoordinates, twisted_translate, theta7, Pi.smul_apply,
    smul_eq_mul]
  have e := period_dot_swap_of_symm h.1 ((m : ℝ) • a) (boundedToRealPair b)
  rw [period_map_add, ← mul_assoc, ← mul_assoc, ← exp_pi_i_add, ← exp_pi_i_add, Prod.fst_add,
    complexify_vector_add, add_dotProduct, dotProduct_add, dotProduct_add, e,
    symplectic_pairing_swap ((m : ℝ) • a) (boundedToRealPair b), period_map_smul, Prod.smul_fst,
      complexify_vector_smul]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem IsPeriodMatrix.theta_coords_add_lattice_of_even (h : IsPeriodMatrix Ω) {m : ℕ}
    (hm : Even m) (a : RealCoordinatePair n) (l : (n → ℤ) × (n → ℤ)) :
    thetaCoordinates m Ω (a + integerToRealPair l) = expPiI (m ^ 2 * symplecticPairing3 a
      (integerToRealPair l)) • thetaCoordinates m Ω a := by
  funext b
  have e1 : (m : ℝ) • integerToRealPair l = integerToRealPair ((m : ℤ) • l) := by
    ext i <;> simp [integerToRealPair]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have e3 := congrFun (h.theta_lattice_translation ((m : ℤ) • l))
    ((m : ℝ) • a + boundedToRealPair b)
  rw [e2, one_smul, ← e1] at e3
  obtain ⟨N, hN⟩ :
    ∃ N : ℤ, (m : ℝ) * symplecticPairing3 (boundedToRealPair b) (integerToRealPair l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • boundedToRealPair b = integerToRealPair (fun i => (b.1 i : ℤ), fun i =>
        (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [integerToRealPair, boundedToRealPair] <;> field_simp
      exact ⟨_, by rw [← symplectic_pairing_smul_left, this, symplectic_pairing_integer_pairs]⟩
  simp only [thetaCoordinates, twisted_translate, Pi.smul_apply, smul_eq_mul] at e3 ⊢
  rw [← e3, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← exp_pi_i_add,
    ← exp_pi_i_add]
  congr 1
  rw [← mul_one (expPiI (_ + _ + _)), ← exp_pi_i_two_mul_int N, ← exp_pi_i_add]
  congr 1
  simp only [symplectic_pairing_add_right, symplectic_pairing_smul_left, symplectic_pairing_smul_right,
    symplectic_pairing_swap a (integerToRealPair l),
      symplectic_pairing_swap (boundedToRealPair b) (integerToRealPair l)]
  have : (N : ℂ) = (m : ℂ) * (symplecticPairing3 (boundedToRealPair b) (integerToRealPair l) : ℝ) := by
    exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem dense_torsion_pairs : Dense {a : RealCoordinatePair n | isTorsionPair a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [integerToRealPair] <;> field_simp

end ArithBounds.CoordinateBoundParameters

end

namespace ArithBounds.CoordinateBoundParameters

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem exp_pi_i_nat_mul (t : ℂ) (n : ℕ) : expPiI (n * t) = expPiI t ^ n := by
  rw [expPiI, expPiI, ← exp_nat_mul, mul_left_comm]

end ArithBounds.CoordinateBoundParameters

end
