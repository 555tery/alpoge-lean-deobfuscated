/- Reading edition
Defines lattice charts, compatible weights and theta transformation laws, then derives
growth bounds, semidefiniteness, integrality of imaginary pairings and invariance along
the kernel.
-/

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import P.ExplicitBounds.T.ThetaLatticeTranslationsAndAnalyticity

section

section
open ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace ArithBounds.ThetaUniformization

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {w : B.X ⟶ B.X}
  {j : RealCoordinatePair (Fin g) →+ Points2 B (e.comp (algebraMap M RationalAlgebraicClosure))} {σ : RingAut ℂ}

def IsFullLattice (Λ : AddSubgroup (Fin g → ℂ)) : Prop :=
  DiscreteTopology Λ ∧ Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤

structure IsPeriodicChartSystem (Λ : AddSubgroup (Fin g → ℂ))
    (R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop) : Prop where
  ex : ∀ x, ∃ W q, x ∈ W ∧ R W q
  hTranslate6 : ∀ W q, R W q → IsOpen W ∧ DifferentiableOn ℂ q W ∧ ∀ z ∈ W, ∃ᶠ y in 𝓝 z, q y ≠ 0
  rel : ∀ W q W' q', R W q → R W' q' → ∃ c : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ c (W ∩ W') ∧
    ∀ z ∈ W ∩ W', q' z = c z • q z
  hPeriodic18 : ∀ l ∈ Λ, ∀ W q, R W q → R ((· + l) ⁻¹' W) fun z => q (z + l)

def hermitianPairing (H : Matrix (Fin g) (Fin g) ℂ) (z y : Fin g → ℂ) : ℂ := star y ⬝ᵥ H *ᵥ z

structure IsCompatibleWeight (Λ : AddSubgroup (Fin g → ℂ)) (R : Set (Fin g → ℂ) →
    ((Fin g → ℂ) → I → ℂ) → Prop)
    (φ : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → (Fin g → ℂ) → ℝ) : Prop where
  cont : ∀ W q, R W q → ContinuousOn (φ W q) W
  rel : ∀ W q W' q', R W q → R W' q' → ∀ l ∈ Λ, ∀ z ∈ W, z + l ∈ W' →
    Real.exp (φ W q z) * ‖q' (z + l)‖ = Real.exp (φ W' q' (z + l)) * ‖q z‖

structure IsThetaFunction (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ)
    (ϑ : (Fin g → ℂ) → I → ℂ) : Prop where
  hermitian2 : H.IsHermitian
  diff : Differentiable ℂ ϑ
  hPeriodic18 : ∀ l ∈ Λ, ∃ χ : ℂ, ‖χ‖ = 1 ∧ ∀ z,
    ϑ (z + l) = (χ * Complex.exp (Real.pi * (hermitianPairing H z l + hermitianPairing H l l / 2))) • ϑ z

def standardLattice (g : ℕ) : AddSubgroup (RealCoordinatePair (Fin g)) :=
  AddSubgroup.closure (Set.range integerToRealPair)

def IsConjugatePoint (j : RealCoordinatePair (Fin g) →+ Points2 B (e.comp (algebraMap M RationalAlgebraicClosure)))
    (σ : RingAut ℂ) (a a' : RealCoordinatePair (Fin g)) :
    Prop := specMap3 (σ : ℂ →+* ℂ) ≫ (j a).toSchemeHom = (j a').toSchemeHom

structure HasAdditionLaw {k T J : Type} [Field k] [AddCommGroup T] (r : ℕ) (x : T → J → k) :
    Prop where
  ne : ∀ a, x a ≠ 0
  law : ∀ (i i' : J) (l : Fin (r - 2) → J), ∃ P : MvPolynomial (J ⊕ J) k,
    P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) (2, r) ∧
      ∀ a b, MvPolynomial.eval (Sum.elim (x a) (x b)) P =
        x (a + b) i * x (a - b) i' * ∏ t, x b (l t)

end ArithBounds.ThetaUniformization

end

section
open ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace ArithBounds.ThetaUniformization

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {w : B.X ⟶ B.X}
  {j : RealCoordinatePair (Fin g) →+ Points2 B (e.comp (algebraMap M RationalAlgebraicClosure))} {σ : RingAut ℂ}

theorem exists_bounded_lattice_translates (k : IsFullLattice Λ) :
    ∃ r : ℝ, ∀ z, ∃ l ∈ Λ, z + l ∈ Metric.closedBall (0 : Fin g → ℂ) r := by
  obtain ⟨b, hbSub, hbSpan, hbLinIndep⟩ := exists_linearIndependent ℝ (Λ : Set (Fin g → ℂ))
  have := hbLinIndep.setFinite.fintype
  refine ⟨∑ x : b, ‖x.1‖, fun z => ?_⟩
  have : z ∈ Submodule.span ℝ (Set.range ((↑) : b → _)) := by
    rw [Subtype.range_coe, hbSpan, k.2]; trivial
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  refine ⟨∑ x : b, -⌊t x⌋ • x.1, sum_mem fun x _ => zsmul_mem (hbSub x.2) _, ?_⟩
  rw [mem_closedBall_zero_iff, ← Finset.sum_add_distrib]
  refine norm_sum_le_of_le _ fun x _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, ← add_smul, norm_smul, Int.cast_neg, ← sub_eq_add_neg,
    Int.self_sub_floor, Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

private theorem finite_lattice_closed_ball (k : IsFullLattice Λ) (r : ℝ) :
    {l : Λ | ‖l.1‖ ≤ r}.Finite := by
  have := (Λ.tendsto_coe_cofinite_of_isDiscrete (isDiscrete_iff_discreteTopology.2 k.1)).eventually
    (isCompact_closedBall (0 : Fin g → ℂ) r).compl_mem_cocompact
  simpa [Filter.eventually_cofinite] using this

private theorem transition_factor_ne_zero2 (h : IsPeriodicChartSystem Λ R) {W W' q q'} (a : R W q) (b : R W' q')
    {c : (Fin g → ℂ) → ℂ}
    (c1 : DifferentiableOn ℂ c (W ∩ W')) (c2 : ∀ z ∈ W ∩ W', q' z = c z • q z) {z}
    (hz : z ∈ W ∩ W') : c z ≠ 0 := fun c0 => by
  obtain ⟨d, d1, d2⟩ := h.rel _ _ _ _ b a
  rw [Set.inter_comm] at d1 d2
  have o := ((h.hTranslate6 _ _ a).1.inter (h.hTranslate6 _ _ b).1).mem_nhds hz
  have height_bound_of_offdiag := (d1.continuousOn.continuousAt o).mul (c1.continuousOn.continuousAt o)
  obtain ⟨y, one_le_y, y2, hyEventually⟩ := (((h.hTranslate6 _ _ a).2.2 z hz.1).and_eventually
    ((height_bound_of_offdiag.eventually_ne (y := 1) (by simp [c0])).and o)).exists
  have := d2 y hyEventually
  rw [c2 y hyEventually, smul_smul] at this
  exact y2 (smul_left_injective ℂ one_le_y (this.symm.trans (one_smul _ _).symm))

theorem IsPeriodicChartSystem.exists_compatible_weight2 (h : IsPeriodicChartSystem Λ R) (k : IsFullLattice Λ) :
    ∃ φ, IsCompatibleWeight Λ R φ := by
  classical
  choose W₀ q₀ hWidthBound hNotMemRange using h.ex
  choose ρ hRhoPos23 hρ using fun x => Metric.nhds_basis_closedBall.mem_iff.1
    ((h.hTranslate6 _ _ (hNotMemRange x)).1.mem_nhds (hWidthBound x))
  obtain ⟨r, hr⟩ := exists_bounded_lattice_translates k
  obtain ⟨T, -, hT⟩ := (isCompact_closedBall (0 : Fin g → ℂ) r).elim_nhds_subcover
    (fun x => Metric.ball x (ρ x)) fun x _ => Metric.ball_mem_nhds x (hRhoPos23 x)
  choose! c c1 c2 using fun (i : T × Λ) W q (a : R W q) =>
    h.rel _ _ _ _ (h.hPeriodic18 i.2.1 i.2.2 _ _ (hNotMemRange i.1.1)) a
  let χ : T × Λ → (Fin g → ℂ) → ℝ := fun i z => max 0 (ρ i.1.1 - dist (z + i.2.1) i.1.1)
  have hChiCont : ∀ i, Continuous (χ i) := fun i => by fun_prop
  have hChiSupport : ∀ i z, χ i z ≠ 0 → z + i.2.1 ∈ Metric.ball i.1.1 (ρ i.1.1) := fun i z n =>
    by_contra fun m => n (max_eq_left (sub_nonpos.2 (not_lt.1 m)))
  have hLocFin : LocallyFinite fun i => Function.support (χ i) := fun z => by
    refine ⟨_, Metric.ball_mem_nhds z one_pos, (Set.finite_iUnion fun x : T =>
      (finite_lattice_closed_ball k (ρ x + ‖x.1‖ + ‖z‖ + 1)).image fun l => (x, l)).subset ?_⟩
    rintro ⟨x, l⟩ ⟨y, one_le_y, y2⟩
    refine Set.mem_iUnion.2 ⟨x, l, ?_, rfl⟩
    have a1 := hChiSupport _ _ one_le_y
    rw [mem_ball_iff_norm] at a1 y2
    have : l.1 = (y + l.1 - x.1) + x.1 - (y - z) - z := by abel
    change ‖l.1‖ ≤ _
    rw [this]
    linarith [norm_sub_le (y + l.1 - x.1 + x.1 - (y - z)) z,
      norm_sub_le (y + l.1 - x.1 + x.1) (y - z), norm_add_le (y + l.1 - x.1) x.1]
  let F : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → T × Λ → (Fin g → ℂ) → ℝ :=
    fun W q i z => χ i z * ‖c i W q z‖
  have sub : ∀ W q i, Function.support (F W q i) ⊆ Function.support (χ i) :=
    fun W q i z => left_ne_zero_of_mul
  have pos : ∀ W q, R W q → ∀ z ∈ W, 0 < ∑ᶠ i, F W q i z := fun W q a z hz => by
    refine finsum_pos (fun i => mul_nonneg (le_max_left _ _) (norm_nonneg _)) ?_
      ((hLocFin.subset (sub W q)).point_finite z)
    obtain ⟨l, l1, routing_lower_bound⟩ := hr z
    obtain ⟨x, x1, hxMem⟩ := Set.mem_iUnion₂.1 (hT routing_lower_bound)
    refine ⟨(⟨x, x1⟩, ⟨l, l1⟩), mul_pos (lt_max_of_lt_right (sub_pos.2 hxMem)) (norm_pos_iff.2 ?_)⟩
    exact transition_factor_ne_zero2 h (h.hPeriodic18 l l1 _ _ (hNotMemRange x)) a (c1 (⟨x, x1⟩, ⟨l, l1⟩) W q a) (c2 (⟨x, x1⟩,
      ⟨l, l1⟩) W q a)
      ⟨hρ x (Metric.ball_subset_closedBall hxMem), hz⟩
  refine ⟨fun W q z => Real.log (∑ᶠ i, F W q i z), fun W q a => ?_,
    fun W q W' q' a b l hl z hz hz' => ?_⟩
  · refine ContinuousOn.log ?_ fun z hz => (pos W q a z hz).ne'
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_finsum (f := fun i (z : W) => F W q i z) (fun i => ?_)
      (((hLocFin.subset (sub W q)).preimage_continuous continuous_subtype_val).subset fun _ =>
        subset_rfl)
    refine (continuousOn_iff_continuous_domRestrict (f := F W q i) (s := W)).1 fun z hz =>
      ContinuousAt.continuousWithinAt ?_
    by_cases m : z + i.2.1 ∈ Metric.closedBall i.1.1 (ρ i.1.1)
    · exact (hChiCont i).continuousAt.mul ((c1 i W q a).continuousOn.continuousAt
        (((h.hTranslate6 _ _ (h.hPeriodic18 i.2.1 i.2.2 _ _ (hNotMemRange i.1.1))).1.inter (h.hTranslate6 _ _ a).1).mem_nhds
          ⟨hρ _ m, hz⟩)).norm
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(continuous_add_const i.2.1).continuousAt.eventually
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds m)] with y hy
      exact (mul_eq_zero_of_left (by_contra fun n =>
        hy (Metric.ball_subset_closedBall (hChiSupport i y n))) _).symm
  · rw [Real.exp_log (pos W q a z hz), Real.exp_log (pos W' q' b _ hz'), finsum_mul, finsum_mul,
      ← finsum_comp_equiv ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)))]
    refine finsum_congr fun i => ?_
    have e : χ ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)) i) z = χ i (z + l) := by
      simp [χ, add_assoc]
    simp only [F, e]
    by_cases n : χ i (z + l) = 0
    · simp [n]
    have m := hρ _ (Metric.ball_subset_closedBall (hChiSupport _ _ n))
    rw [c2 i W' q' b _ ⟨m, hz'⟩,
      c2 ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)) i) W q a z
      ⟨by simpa [add_assoc] using m, hz⟩, norm_smul, norm_smul]
    simp [add_assoc, mul_left_comm, mul_assoc]

private theorem pairing_swap_eq_star (h : H.IsHermitian) (z y : Fin g → ℂ) :
    hermitianPairing H y z = star (hermitianPairing H z y) := by
  simp only [hermitianPairing]
  rw [← star_dotProduct_star, star_star, star_mulVec, h.eq, dotProduct_mulVec]

private theorem pairing_add_left (z y x : Fin g → ℂ) :
    hermitianPairing H (z + y) x = hermitianPairing H z x + hermitianPairing H y x := by
  simp only [hermitianPairing, mulVec_add, dotProduct_add]

private theorem re_pairing_add_self (h : H.IsHermitian) (z y : Fin g → ℂ) :
    (hermitianPairing H (z + y) (z + y)).re = (hermitianPairing H z z).re + 2 * (hermitianPairing H y z).re +
      (hermitianPairing H y y).re := by
  have : (hermitianPairing H z y).re = (hermitianPairing H y z).re := by
    rw [pairing_swap_eq_star h z y]; simp
  simp only [hermitianPairing, mulVec_add, dotProduct_add, star_add, add_dotProduct,
    Complex.add_re] at this ⊢
  linarith

private theorem theta_norm_le_exp {ϑ : (Fin g → ℂ) → I → ℂ} (h : IsThetaFunction Λ H ϑ)
    (k : IsFullLattice Λ) :
    ∃ C, ∀ z, ‖ϑ z‖ ≤ C * Real.exp (Real.pi / 2 * (hermitianPairing H z z).re) := by
  obtain ⟨r, hr⟩ := exists_bounded_lattice_translates k
  have height_bound_of_offdiag : Continuous fun z => ‖ϑ z‖ * Real.exp (-(Real.pi / 2 * (hermitianPairing H z z).re)) := by
    have := h.diff.continuous
    simp only [hermitianPairing]
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin g → ℂ) r).bddAbove_image height_bound_of_offdiag.continuousOn
  refine ⟨C, fun z => ?_⟩
  obtain ⟨l, l1, routing_lower_bound⟩ := hr z
  obtain ⟨χ, c1, c2⟩ := h.hPeriodic18 l l1
  have := hC ⟨_, routing_lower_bound, rfl⟩
  simp only [c2, norm_smul, norm_mul, c1, one_mul, Complex.norm_exp,
    re_pairing_add_self h.hermitian2] at this
  rw [mul_right_comm, ← Real.exp_add] at this
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  convert this using 3
  rw [pairing_swap_eq_star h.hermitian2 z l]
  simp
  ring

private theorem twisted_theta_line_bound {ϑ : (Fin g → ℂ) → I →
    ℂ} (h : IsThetaFunction Λ H ϑ)
    (k : IsFullLattice Λ) (z v : Fin g → ℂ) :
    ∃ C, ∀ t : ℂ, ‖Complex.exp (-(Real.pi * (t * hermitianPairing H v z))) • ϑ (z + t • v)‖ ≤
      C * Real.exp (Real.pi / 2 * (‖t‖ ^ 2 * (hermitianPairing H v v).re)) := by
  obtain ⟨C, hC⟩ := theta_norm_le_exp h k
  refine ⟨C * Real.exp (Real.pi / 2 * (hermitianPairing H z z).re), fun t => ?_⟩
  rw [norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le).trans_eq ?_
  have e1 : hermitianPairing H (t • v) z = t * hermitianPairing H v z := by
    simp [hermitianPairing, mulVec_smul]
  have e2 : hermitianPairing H (t • v) (t • v) = ((‖t‖ ^ 2 : ℝ) : ℂ) * hermitianPairing H v v := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp [hermitianPairing, mulVec_smul, mul_assoc]
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add, re_pairing_add_self h.hermitian2,
    e1, e2,
    Complex.re_ofReal_mul, Complex.neg_re, Complex.re_ofReal_mul]
  congr 2
  ring

private theorem twisted_theta_const_of_nonpos {ϑ : (Fin g → ℂ) → I → ℂ} (h : IsThetaFunction Λ H ϑ)
    (k : IsFullLattice Λ) (z : Fin g → ℂ)
    {v : Fin g → ℂ} (hWitness : (hermitianPairing H v v).re ≤ 0) (t : ℂ) :
    Complex.exp (-(Real.pi * (t * hermitianPairing H v z))) • ϑ (z + t • v) = ϑ z := by
  obtain ⟨C, hC⟩ := twisted_theta_line_bound h k z v
  have d : Differentiable ℂ fun t : ℂ =>
      Complex.exp (-(Real.pi * (t * hermitianPairing H v z))) • ϑ (z + t • v) :=
    Differentiable.fun_smul (by fun_prop) (h.diff.comp (by fun_prop))
  have := d.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨|C|, by
    rintro _ ⟨s, rfl⟩
    refine (hC s).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hWitness)⟩) t 0
  simpa using this

theorem IsThetaFunction.posSemidef_integral_and_invariant {ϑ : (Fin g → ℂ) → I → ℂ} (h : IsThetaFunction Λ H ϑ)
    (k : IsFullLattice Λ) (h₀ : ϑ ≠ 0) : H.PosSemidef ∧
    (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (hermitianPairing H l l').im = n) ∧ ∀ v, H *ᵥ v = 0 → ∀ z,
      ϑ (z + v) = ϑ z := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₀
  refine ⟨.of_dotProduct_mulVec_nonneg h.hermitian2 fun v => Complex.nonneg_iff.2 ⟨?_, ?_⟩,
    fun l hl l' hl' => ?_, fun v hWitness y => ?_⟩
  · by_contra n
    have n' : (hermitianPairing H v v).re < 0 := not_le.1 n
    obtain ⟨C, hC⟩ := twisted_theta_line_bound h k z v
    simp only [twisted_theta_const_of_nonpos h k z n'.le] at hC
    have t : Tendsto (fun s : ℝ => C * Real.exp (Real.pi / 2 * (s ^ 2 * (hermitianPairing H v v).re)))
      atTop
        (𝓝 (C * 0)) :=
          (Real.tendsto_exp_atBot.comp (((tendsto_pow_atTop two_ne_zero).atTop_mul_const_of_neg
          n').const_mul_atBot (by positivity))).const_mul C
    rw [mul_zero] at t
    exact hz (norm_le_zero_iff.1 (ge_of_tendsto' t fun s => by simpa using hC s))
  · have := congrArg Complex.im (pairing_swap_eq_star h.hermitian2 v v)
    simp only [Complex.star_def, Complex.conj_im] at this
    change 0 = (hermitianPairing H v v).im
    linarith
  · obtain ⟨χ, c1, c2⟩ := h.hPeriodic18 l hl
    obtain ⟨χ', d1, d2⟩ := h.hPeriodic18 l' hl'
    have e := c2 (z + l')
    rw [add_right_comm, d2, d2, c2, smul_smul, smul_smul, pairing_add_left,
      pairing_add_left] at e
    have e' := smul_left_injective ℂ hz e
    have n : χ * χ' ≠ 0 := mul_ne_zero (norm_ne_zero_iff.1 (by simp [c1]))
      (norm_ne_zero_iff.1 (by simp [d1]))
    rw [mul_mul_mul_comm, mul_mul_mul_comm χ, mul_comm χ', ← Complex.exp_add,
      ← Complex.exp_add] at e'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ n e')
    refine ⟨m, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
    have a1 : (Real.pi : ℂ) * (hermitianPairing H l l' - star (hermitianPairing H l l')) = m *
      (2 * Real.pi * Complex.I) := by
      rw [← pairing_swap_eq_star h.hermitian2]
      linear_combination hm
    have := congrArg Complex.im a1
    simp at this
    linarith
  · simpa [hermitianPairing, hWitness] using twisted_theta_const_of_nonpos h k y (v := v) (by
      simp [hermitianPairing, hWitness]) 1

end ArithBounds.ThetaUniformization

end

end

section

open ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace ArithBounds.ThetaUniformization

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {w : B.X ⟶ B.X}
  {j : RealCoordinatePair (Fin g) →+ Points2 B (e.comp (algebraMap M RationalAlgebraicClosure))} {σ : RingAut ℂ}
section
section
variable {G : Type} [AddCommGroup G] {c : G → ℂ} (c0 : ∀ a, c a ≠ 0)
  (q : ∀ a b, c (a + b) * c (a - b) * c 0 ^ 2 = c a ^ 2 * c b ^ 2)
include c0 q

private theorem shift_ratio_pow (a b : G) (n : ℕ) :
    c (a + n • b) = (c (a + b) / c (a - b)) ^ n * c (a - n • b) := by
  have hDivNe := div_ne_zero (c0 (a + b)) (c0 (a - b))
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [one_nsmul, pow_one, div_mul_cancel₀ _ (c0 _)]
  | more n h1 h2 =>
    have e1 := q (a + (n + 1) • b) b
    have e2 := q (a - (n + 1) • b) b
    rw [show a + (n + 1) • b + b = a + (n + 2) • b by simp only [succ_nsmul]; abel,
      show a + (n + 1) • b - b = a + n • b by simp only [succ_nsmul]; abel, h1, h2] at e1
    rw [show a - (n + 1) • b + b = a - n • b by simp only [succ_nsmul]; abel,
      show a - (n + 1) • b - b = a - (n + 2) • b by simp only [succ_nsmul]; abel] at e2
    generalize c (a + b) / c (a - b) = r at *
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero n hDivNe) (c0 (a - n • b)))
      (pow_ne_zero 2 (c0 0))) ?_
    linear_combination e1 - r ^ (2 * n + 2) * e2

theorem quadratic_multiplier_neg (a : G) : c (-a) = c a := by
  have e := q 0 a
  rw [zero_add, zero_sub] at e
  refine mul_right_cancel₀ (mul_ne_zero (c0 a) (pow_ne_zero 2 (c0 0))) ?_
  linear_combination e

private theorem quadratic_multiplier_nsmul (b : G) (n : ℕ) : c (n • b) = (c b / c 0) ^ n ^ 2 * c 0 := by
  have z := c0 0
  have hDivNe := div_ne_zero (c0 b) z
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [z]
  | more n h1 h2 =>
    have e := q ((n + 1) • b) b
    rw [← succ_nsmul, show (n + 1) • b - b = n • b by rw [succ_nsmul, add_sub_cancel_right], h1, h2,
      ← div_mul_cancel₀ (c b) z] at e
    simp only [mul_div_cancel_right₀ _ z] at e
    generalize c b / c 0 = r at *
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (n ^ 2) hDivNe) (pow_ne_zero 3 z)) ?_
    linear_combination e

theorem multiplier_and_pairing_on_multiples {ρ : G → G → ℂ} {L : AddSubgroup G} (r₁ : ∀ a a' b,
    ρ (a + a') b = ρ a b * ρ a' b)
    (r₂ : ∀ a b, ρ a b * ρ b a = 1) (r₃ : ∀ a, ρ a a = 1)
    (hPeriodic18 : ∀ a, ∀ l ∈ L, c (a + l) = ρ a l * c a) {n : ℕ} {a b : G} (ha : (n * (4 * n)) • a ∈ L)
    (hb : (n * (4 * n)) • b ∈ L) : c ((4 * n) • a) = c 0 ∧ ρ ((4 * n) • a) ((4 * n) • b) = 1 := by
  have hDivNe : ∀ a b, ρ a b ≠ 0 := fun a b => left_ne_zero_of_mul_eq_one (r₂ a b)
  have z : ∀ b, ρ 0 b = 1 := fun b => mul_left_cancel₀ (hDivNe 0 b) (by rw [← r₁, add_zero, mul_one])
  have p1 : ∀ (k : ℕ) a b, ρ (k • a) b = ρ a b ^ k := fun k a b => by
    induction k with
    | zero => rw [zero_nsmul, z, pow_zero]
    | succ k ih => rw [succ_nsmul, r₁, ih, pow_succ]
  have p2 : ∀ (k : ℕ) a b, ρ a (k • b) = ρ a b ^ k := fun k a b => by
    rw [eq_inv_of_mul_eq_one_left (r₂ a _), p1, eq_inv_of_mul_eq_one_left (r₂ a b), inv_pow]
  have hFailure : ∀ a b, ρ a (-b) = ρ b a := fun a b => by
    rw [eq_inv_of_mul_eq_one_left (r₂ a _), inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left (by rw [← r₁, neg_add_cancel, z])
  generalize hK : n * (4 * n) = K at ha hb
  constructor
  · have e1 := hPeriodic18 0 _ ha
    have e2 := hPeriodic18 a _ ha
    rw [zero_add, z, one_mul, quadratic_multiplier_nsmul c0 q, mul_eq_right₀ (c0 0)] at e1
    rw [p2, r₃, one_pow, one_mul, ← succ_nsmul', quadratic_multiplier_nsmul c0 q, ← eq_div_iff (c0 0),
      show (K + 1) ^ 2 = K ^ 2 + 2 * K + 1 by ring, pow_succ, pow_add, e1, one_mul,
      mul_eq_right₀ (div_ne_zero (c0 a) (c0 0))] at e2
    rw [quadratic_multiplier_nsmul c0 q, show (4 * n) ^ 2 = 2 * K * 2 by
      rw [← hK]; ring, pow_mul, e2, one_pow, one_mul]
  · have k : ∀ a b, K • b ∈ L → ρ a b ^ K = (c (a + b) / c (a - b)) ^ K * ρ b a ^ K :=
      fun a b hb => by
        have e := shift_ratio_pow c0 q a b K
        rw [hPeriodic18 a _ hb, sub_eq_add_neg a (K • b), hPeriodic18 a _ (neg_mem hb), hFailure, p1, p2,
          ← mul_assoc] at e
        exact mul_right_cancel₀ (c0 a) e
    have e1 := k a b hb
    have e2 := k b a ha
    rw [add_comm b, ← neg_sub a, quadratic_multiplier_neg c0 q] at e2
    have e3 : ρ a b ^ K * ρ b a ^ K = 1 := by rw [← mul_pow, r₂, one_pow]
    rw [p1, p2, ← pow_mul, show 4 * n * (4 * n) = K * 4 by rw [← hK]; ring, pow_mul]
    generalize ρ a b ^ K = x, ρ b a ^ K = y, (c (a + b) / c (a - b)) ^ K = t at *
    have hEstimate12 : x * x = y * y := by linear_combination x * e1 - y * e2
    linear_combination x ^ 2 * hEstimate12 + (x * y + 1) * e3

end

theorem eval2_biquadratic_smul {J : Type} [Fintype J] {P : MvPolynomial (J ⊕ J) ℂ}
    (h : P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) (2, 2))
    (f : ℂ →+* ℂ) (s t : ℂ) (x y : J → ℂ) : P.eval₂ f (Sum.elim (s • x) (t • y)) =
      s ^ 2 * t ^ 2 * P.eval₂ f (Sum.elim x y) := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e := h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp [Prod.fst_sum, Prod.snd_sum] at e1 e2
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e1, e2]
  ring

section
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem differentiable_eval_of_coord (f : ℂ →+* ℂ) {v : E → J → ℂ} (h : ∀ i, Differentiable ℂ (v · i))
    (P : MvPolynomial J ℂ) : Differentiable ℂ fun x => P.eval₂ f (v x) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.fun_mul (h i)

theorem differentiableOn_of_smul_eq {W : Set E} {p q : E → J → ℂ} {c : E → ℂ} (hp : ∀ i,
    DifferentiableOn ℂ (p · i) W)
    (hq : ∀ i, DifferentiableOn ℂ (q · i) W) (h₀ : ∀ z ∈ W, q z ≠ 0)
    (h : ∀ z ∈ W, p z = c z • q z) : DifferentiableOn ℂ c W := fun x hx => by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h₀ x hx)
  have k : ∀ z ∈ W, q z i ≠ 0 → c z = p z i * (q z i)⁻¹ := fun z hz n => by
    rw [h z hz, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_right₀ n]
  refine ((hp i x hx).fun_mul ((hq i x hx).fun_inv hi)).congr_of_eventuallyEq ?_ (k x hx hi)
  filter_upwards [self_mem_nhdsWithin, (hq i x hx).continuousWithinAt.eventually_ne hi] using k

end

theorem exists_int_pair_of_mem_lattice {a : RealCoordinatePair (Fin g)} (h : a ∈ standardLattice g) :
    ∃ l, a = integerToRealPair l := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [integerToRealPair]⟩
  | add x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l + l', by ext <;> simp [integerToRealPair]⟩
  | neg x _ hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨-l, by ext <;> simp [integerToRealPair]⟩

noncomputable def productStandardBasis (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem exists_linear_lift_on_division_points {Γ : AddSubgroup (RealCoordinatePair (Fin g) × RealCoordinatePair (Fin g))} (h : ∀ a,
    ∃ a', (a, a') ∈ Γ) {K : ℕ}
    (hK : K ≠ 0) : ∃ U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g), ∀ a, K • a ∈ standardLattice g →
      (a, U a) ∈ Γ := by
  have K0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK
  choose m hm using fun i => h ((K : ℝ)⁻¹ • productStandardBasis g i)
  refine ⟨(productStandardBasis g).constr ℝ fun i => (K : ℝ) • m i, fun a ha => ?_⟩
  obtain ⟨l, hl⟩ := exists_int_pair_of_mem_lattice ha
  have e : integerToRealPair l = ∑ i, Sum.elim l.1 l.2 i • productStandardBasis g i :=
    ((productStandardBasis g).sum_repr _).symm.trans (Finset.sum_congr rfl fun i _ => by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      rcases i with i | i <;> simp [productStandardBasis, integerToRealPair])
  rw [e, ← Nat.cast_smul_eq_nsmul ℝ, ← eq_inv_smul_iff₀ K0] at hl
  convert sum_mem fun i (_ : i ∈ Finset.univ) => zsmul_mem (hm i) (Sum.elim l.1 l.2 i) using 1
  refine Prod.ext ?_ ?_ <;> simp only [hl, Finset.smul_sum, smul_comm (K : ℝ)⁻¹, map_sum, map_zsmul,
    map_smul, Module.Basis.constr_basis, Prod.smul_mk, Prod.fst_sum, Prod.snd_sum,
      inv_smul_smul₀ K0,
    smul_inv_smul₀ K0]

theorem pairing_add_add (z z' y y' : Fin g → ℂ) :
    hermitianPairing H (z + z') (y + y') = hermitianPairing H z y + hermitianPairing H z y' + hermitianPairing H
      z' y + hermitianPairing H z' y' := by
  simp only [hermitianPairing, star_add, mulVec_add, add_dotProduct, dotProduct_add]
  ring

theorem pairing_swap_eq_conj (h : H.IsHermitian) (z y : Fin g → ℂ) :
    hermitianPairing H y z = starRingEnd ℂ (hermitianPairing H z y) := by
  rw [hermitianPairing, hermitianPairing, starRingEnd_apply, ← star_dotProduct_star, star_star,
    star_mulVec, h.eq,
    dotProduct_mulVec]

theorem exists_holomorphic_quadratic_correction (hPeriod12 : IsPeriodMatrix Ω) (h : H.IsHermitian)
    (k : ∀ a b, (hermitianPairing H (periodMap Ω a) (periodMap Ω b)).im = 16 * symplecticPairing3 a
      b) : ∃ f : (Fin g → ℂ) → ℂ,
      Differentiable ℂ f ∧ ∀ a, f (periodMap Ω a) = hermitianPairing H (periodMap Ω a)
        (periodMap Ω a) +
        32 * Complex.I * (complexifyVector a.1 ⬝ᵥ periodMap Ω a) := by
  obtain ⟨P, hP⟩ := hPeriod12.exists_period_map_equiv
  let v : (Fin g → ℂ) → Fin g → ℂ :=
    fun y => star y ᵥ* H + (32 * Complex.I) • complexifyVector (P.symm y).1
  have e : ∀ a b, v (P b) ⬝ᵥ P a = hermitianPairing H (P a) (P b) + 32 * Complex.I *
    (complexifyVector b.1 ⬝ᵥ P a) :=
    fun a b => by simp [v, hermitianPairing, dotProduct_mulVec]
  have hyPolar : ∀ y z, v y ⬝ᵥ z = v z ⬝ᵥ y := fun y z => by
    obtain ⟨b, rfl⟩ := P.surjective y
    obtain ⟨a, rfl⟩ := P.surjective z
    have e1 := Complex.sub_conj (hermitianPairing H (P a) (P b))
    have e2 : complexifyVector b.1 ⬝ᵥ Ω *ᵥ complexifyVector a.1 = complexifyVector a.1 ⬝ᵥ Ω *ᵥ complexifyVector
      b.1 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hPeriod12.1.eq, dotProduct_comm]
    have e3 : ((symplecticPairing3 a b : ℝ) : ℂ) = complexifyVector a.1 ⬝ᵥ complexifyVector b.2 -
      complexifyVector b.1 ⬝ᵥ complexifyVector a.2 := by
      simp [symplecticPairing3, complexifyVector, dotProduct, mul_comm]
    rw [e, e, pairing_swap_eq_conj h (P a)]
    rw [hP] at e1 ⊢
    rw [k] at e1
    push_cast at e1
    simp only [periodMap, dotProduct_add] at e1 ⊢
    linear_combination e1 + 32 * Complex.I * e2 + 32 * Complex.I * e3
  refine ⟨fun z => ∑ i, z i * (v (Pi.single i 1) ⬝ᵥ z), ?_, fun a => ?_⟩
  · simp only [dotProduct]
    fun_prop
  · rw [← hP, ← e]
    simp only [hyPolar (Pi.single _ 1), dotProduct_single, mul_one]
    exact dotProduct_comm _ _

end

end ArithBounds.ThetaUniformization

end
