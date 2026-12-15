/- Reading edition
Uses local analytic lifts and periodicity to establish additive theta conjugation and
constructs an abelian variety with compatible projective coordinates under algebraicity
and invariance hypotheses.
-/

import P.Periods.P.ProjectiveEquationEncodingOfVarieties
import P.Periods.P.PeriodHeightsAndThetaModelRealization
import P.Periods.F.FinitePeriodCertificateTests
import P.Periods.C.ClosedConeOfProjectiveEmbedding
import P.Periods.P.PolarizedPeriodsAndGaloisPairings

section

open ArithBounds.Embedding6 ArithBounds.HolomorphicDivision ArithBounds.ThetaAlgebraization
namespace Reduction24

open Filter Topology MvPolynomial

theorem exists_affine_lift_of_periodic {D E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Δ : AddSubgroup D} {Λ : AddSubgroup E}
    (discrete : ∀ᶠ v in 𝓝 0, v ∈ Λ → v = 0) {K : Set D} (hK : IsCompact K) (cover : ∀ z, ∃ w ∈ K,
      z - w ∈ Δ)
    {G : D → E ⧸ Λ} (periodic : ∀ z, ∀ v ∈ Δ, G (z + v) = G z)
    (lift : ∀ w, ∃ P : D → E, AnalyticAt ℂ P w ∧ ∀ᶠ z in 𝓝 w, G z = P z) :
    ∃ T : D →L[ℂ] E, ∀ z, G z = G 0 + T z := by
  have target_matches {P Q : D → E} {w} (cP2 : ContinuousAt P w) (cutBoxAtSix : ContinuousAt Q w) (hP : ∀ᶠ z in 𝓝 w,
    G z = P z)
      (hQ : ∀ᶠ z in 𝓝 w, G z = Q z) : fderiv ℂ P w = fderiv ℂ Q w := by
    have m : ∀ᶠ z in 𝓝 w, P z - Q z ∈ Λ :=
      (hP.and hQ).mono fun z hz => QuotientAddGroup.eq_iff_sub_mem.1 (hz.1.symm.trans hz.2)
    rw [← fderiv_add_const (f := Q) (P w - Q w)]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [m, (tendsto_sub_nhds_zero_iff.2 (cP2.sub cutBoxAtSix).tendsto).eventually discrete] with z
      z₁ z₂
    exact eq_add_of_sub_eq' (sub_eq_zero.1 (z₂ (Λ.sub_mem z₁ m.self_of_nhds)))
  choose P hAnalyticP hP using lift
  have controlled_approx_of_same_point (w) : (fun z => fderiv ℂ (P z) z) =ᶠ[𝓝 w] fderiv ℂ (P w) := by
    filter_upwards [(hAnalyticP w).eventually_analyticAt, (hP w).eventually_nhds] with z z₁ z₂
    exact target_matches (hAnalyticP z).continuousAt z₁.continuousAt (hP z) z₂
  have d : Differentiable ℂ fun z => fderiv ℂ (P z) z := fun w =>
    (hAnalyticP w).fderiv.differentiableAt.congr_of_eventuallyEq (controlled_approx_of_same_point w)
  obtain ⟨T, hT⟩ :=
    d.exists_const_forall_eq_of_bounded ((hK.image d.continuous).isBounded.subset (by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw, m⟩ := cover z
    obtain ⟨v, rfl⟩ : ∃ v, z = w + v := ⟨z - w, by abel⟩
    have c : ContinuousAt (fun x => x + v) w := by fun_prop
    refine ⟨w, hw, (target_matches (hAnalyticP w).continuousAt ((hAnalyticP _).continuousAt.comp c) (hP w) ?_).trans
      (fderiv_comp_add_right v)⟩
    exact (c.eventually (hP (w + v))).mono fun x e => (periodic x v (by
      simpa using m)).symm.trans e))
  have lc : IsLocallyConstant fun z => G z - (T z : E ⧸ Λ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    obtain ⟨r, r₀, hr⟩ :=
      Metric.eventually_nhds_iff_ball.1 ((hAnalyticP w).eventually_analyticAt.and (controlled_approx_of_same_point w))
    filter_upwards [hP w, Metric.ball_mem_nhds w r₀] with z z₁ z₂
    rw [z₁, (hP w).self_of_nhds, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
    exact congrArg _ (Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := fun x =>
      P w x - T x)
      (convex_ball w r).isPreconnected
      (fun x hx => ((hr x hx).1.differentiableAt.sub T.differentiableAt).differentiableWithinAt)
      (fun x hx => by
        rw [fderiv_fun_sub (hr x hx).1.differentiableAt T.differentiableAt,
          (hr x hx).2.symm.trans (hT x),
          T.fderiv, sub_self, Pi.zero_apply]) z₂ (Metric.mem_ball_self r₀))
  exact ⟨T, fun z => eq_add_of_sub_eq (by simpa using lc.apply_eq_of_preconnectedSpace z 0)⟩

variable {g : ℕ} {ι : Type} [Fintype ι] {e : RationalAlgebraicClosure →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {f : (Fin g → ℂ) → ι → ℂ} {σ : RingAut ℂ}

private theorem theta_conjugate_iff_sub_mem (h : ProjectiveLatticeUniformization e Λ f) {z z' w : Fin g →
    ℂ} (a : thetaConjugate f σ z w) : thetaConjugate f σ z' w ↔ z' - z ∈ Λ := by
  obtain ⟨c, a⟩ := a
  have c₀ := conjugate_scalar_ne_zero h a
  have a' (i) : σ (f z i) = c * f w i := congrFun a i
  rw [← h.inj]
  refine ⟨fun ⟨b, k⟩ => ⟨σ.symm (b / c), funext fun i => σ.injective ((congrFun k i).trans ?_)⟩,
    fun ⟨b, k⟩ => ⟨σ b * c, funext fun i => by simp [k, a', mul_assoc]⟩⟩
  simp [a', ← mul_assoc, c₀]

theorem exists_analytic_lift_conjugate_add2 (h : ProjectiveLatticeUniformization e Λ f) {Z W : (Fin g → ℂ) → Fin g →
    ℂ} (hDataZ : ∀ w, thetaConjugate f σ (Z w) w)
    (hW : ∀ z, thetaConjugate f σ z (W z)) (y : Fin 2 → Fin g → ℂ) :
      ∃ P : _ → Fin g → ℂ, AnalyticAt ℂ P y ∧
      ∀ᶠ x in 𝓝 y, (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = P x := by
  obtain ⟨p, d, hom, ne, law⟩ :=
    h.laws_of_lattice_preserving_map h (.proj 0 + .proj 1 : (Fin 2 → Fin g → ℂ) →L[ℂ] Fin g → ℂ)
    (fun z hz => add_mem (hz 0) (hz 1)) (Z ∘ y)
  let F (x : Fin 2 → Fin g → ℂ) (i) :=
    eval₂ (σ.toRingHom.comp e) (fun s : Σ _ : Fin 2, ι => f (x s.1) s.2) (p i)
  have hSplitBound : Differentiable ℂ F := differentiable_pi.2 fun i => differentiable_eval2_3 _
    (v := fun (x : Fin 2 → Fin g → ℂ) (s : Σ _ : Fin 2, ι) => f (x s.1) s.2)
    (fun s => (differentiable_pi.1 h.diff s.2).comp (differentiable_apply s.1)) (p i)
  have A_le_next_scale : AnalyticAt ℂ F y :=
    analytic_on_nhd_of_differentiable_on isOpen_univ hSplitBound.differentiableOn y trivial
  choose c hc using hDataZ
  have conj (x : Fin 2 → Fin g → ℂ) (i) :
    σ (eval₂ e (fun s : Σ _ : Fin 2, ι => f (Z (x s.1)) s.2) (p i)) =
      (d.prod fun j n => c (x j) ^ n) * F x i := (eval₂_comp_left σ.toRingHom e _ (p i)).trans
    (eval2_smul_multihomogeneous _ (hom i) (x := fun j => f (x j)) (x' :=
      fun j i => σ (f (Z (x j)) i)) fun j => hc (x j))
  clear_value F
  have value (x : Fin 2 → Fin g → ℂ) : ∃ a : ℂ, F x = a • f (W (Z (x 0) + Z (x 1))) := by
    obtain ⟨a, ha⟩ := law (Z ∘ x)
    obtain ⟨b, hb⟩ := hW (Z (x 0) + Z (x 1))
    refine ⟨(d.prod fun j n => c (x j) ^ n)⁻¹ * (σ a * b), funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (multidegree_prod_ne_zero d fun j =>
      conjugate_scalar_ne_zero h (hc _)),
      ← conj, mul_assoc]
    exact (congrArg σ (congrFun ha i)).trans ((map_mul σ _ _).trans (congrArg _ (congrFun hb i)))
  have F₀ : F y ≠ 0 := fun z => ne (funext fun i => σ.injective ((conj y i).trans (by simp [z])))
  obtain ⟨a, ha⟩ := value y
  obtain ⟨P, q, hAnalyticP, -, -, chart2⟩ :=
    IsProjectiveLatticeEmbedding.exists_local_analytic_inverse2 ⟨h.diff, h.ne, h.vanishing4, h.inj, h.exists_compact⟩ (W (Z (y 0) + Z (y 1)))
    (left_ne_zero_of_smul (ha.symm.trans_ne F₀))
  rw [← ha] at hAnalyticP chart2
  refine ⟨P ∘ F, hAnalyticP.comp A_le_next_scale, ?_⟩
  filter_upwards [A_le_next_scale.continuousAt.eventually chart2, A_le_next_scale.continuousAt.eventually_ne F₀] with x k x₀
  obtain ⟨b, hb⟩ := value x
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj _ _).1 ⟨b⁻¹ * q (F x), ?_⟩)
  rw [mul_smul, Function.comp_apply, ← k ⟨_, b, hb⟩, hb,
    inv_smul_smul₀ (left_ne_zero_of_smul (hb.symm.trans_ne x₀))]

theorem exists_additive_theta_conjugation (h : ProjectiveLatticeUniformization e Λ f) (polysMappingInto : ∀ z, ∃ w,
    thetaConjugate f σ z w) (hSurj28 : ∀ w, ∃ z, thetaConjugate f σ z w)
    (origin : thetaConjugate f σ 0 0) : ∃ φ : _ ⧸ Λ →+ _ ⧸ Λ, isThetaConjugation f σ φ := by
  refine exists_quotient_conjugation h polysMappingInto (fun z w z' w' a a' => ?_) fun _ _ => id
  choose W hW using polysMappingInto
  choose Z hDataZ using hSurj28
  have law {z z' u} (x : Fin 2 → Fin g → ℂ) (a : thetaConjugate f σ z (x 0))
    (a' : thetaConjugate f σ z' (x 1)) :
      thetaConjugate f σ (z + z') u ↔ (W (Z (x 0) + Z (x 1)) : _ ⧸ Λ) = u := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine thetaConjugate_iff_sub_mem_lattice h ((theta_conjugate_iff_sub_mem h (hW _)).2 ?_)
    rw [add_sub_add_comm]
    exact add_mem ((theta_conjugate_iff_sub_mem h (hDataZ _)).1 a) ((theta_conjugate_iff_sub_mem h (hDataZ _)).1 a')
  obtain ⟨C, hC, cover⟩ := h.exists_compact
  choose r hr cover using cover
  obtain ⟨T, hT⟩ := exists_affine_lift_of_periodic (Δ := .pi Set.univ fun _ : Fin 2 => Λ)
    (IsProjectiveLatticeEmbedding.eventually_eq_zero_of_mem ⟨h.diff, h.ne, h.vanishing4, h.inj, h.exists_compact⟩) (isCompact_univ_pi fun _ => hC)
    (fun x => ⟨r ∘ x, fun j _ => hr _, fun j _ => cover _⟩)
    (fun x v hWitness => (law (x + v) ((thetaConjugate_iff_sub_mem_lattice h (hDataZ _)).2 (by
      simpa using hWitness 0 trivial))
      ((thetaConjugate_iff_sub_mem_lattice h (hDataZ _)).2 (by
        simpa using hWitness 1 trivial))).1 (hW _)) (exists_analytic_lift_conjugate_add2 h hDataZ hW)
  have zero := (law (u := 0) 0 origin origin).1 (by rwa [add_zero])
  have left := (law (u := w) ![w, 0] a origin).1 (by rwa [add_zero])
  have right := (law (u := w') ![0, w'] origin a').1 (by rwa [zero_add])
  rw [hT, zero, QuotientAddGroup.mk_zero, zero_add] at left right
  rw [law ![w, w'] a a', hT, zero, QuotientAddGroup.mk_zero, zero_add, QuotientAddGroup.mk_add,
    ← left, ← right,
    ← QuotientAddGroup.mk_add, ← map_add]
  simp

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaAlgebraization
namespace Reduction24

theorem exists_abelian_variety_of_theta (K : AlgebraicIntermediateField2) [NumberField K] {e : AlgebraicClosureRat →+* ℂ} {g m : ℕ}
    {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : IsProjectiveLatticeEmbedding f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, RepresentsPoint3 e y (f z))
    (hFixed67 : ∀ σ : pointwiseFixingSubgroup2 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : AbelianVariety5 K) (F : AnalyticUniformization2 A e g) (c : importedCharts A.X (Fin m)) (T : (Fin g →
      ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, RepresentsPoint3 e y (f z) → ∃ P,
        Points4.mapPoints A e rfl P = F.exp (T z)) ∧
        (∀ (P : GeometricPoints2 A) y z, Points4.mapPoints A e rfl P = F.exp (T z) →
          (c.HasChartCoordinates P.toSchemeHom y ↔ RepresentsPoint3 e y (f z))) ∧
        ∀ (P : GeometricPoints2 A) (y : Fin m → AlgebraicClosureRat) (s : absoluteFixingGroup2 K),
          c.HasChartCoordinates P.toSchemeHom y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : ProjectiveLatticeUniformization e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.exists_abelianVariety_realization K fun σ hσ => by
    let τ : pointwiseFixingSubgroup2 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine exists_additive_theta_conjugation tor (hFixed67 τ).2 (fun w => ?_) (hFixed67 τ).1
    obtain ⟨z, a, q⟩ := (hFixed67 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul,
      eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (conjugate_scalar_ne_zero tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dimension6 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.dimension_eq_complex_finrank tor).trans (by simp)
  obtain ⟨F⟩ := ((exists_period_data_and_finite_fixers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.exists_linear_equiv_from_exp tor (w := F.exp) ⟨F.exponential.1, F.exponential.2, F.exponential.3, F.exponential.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.hSegment, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP =>
      ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.HasProjectiveCoords P.toSchemeHom y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.geometric_point_iff_algebraic_coords z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ :=
      ((hP.trans (rep z)).symm ▸ hu.co z).coordinates_iff_unit_smul.1 (ProjectiveCoordinateCover.HasProjectiveCoords.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ :=
      ProjectiveCoordinateCover.HasProjectiveCoords.descend4 c (algebraMap K AlgebraicClosureRat) e (P := (u z).toOverHom)
      ((hu.co z).coordinates_iff_unit_smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P :=
      geometric_point_embedding_injective B e ((Points2.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.HasProjectiveCoords (s • P).toSchemeHom fun i => s.1 (y i) :=
      ProjectiveCoordinateCover.HasProjectiveCoords.map c (s.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) k
    refine ⟨fun q i j => ?_, fun q => ProjectiveCoordinateCover.HasProjectiveCoords.ext c (P := (s • P).toOverHom)
      (Q := P.toOverHom) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.coordinates_iff_unit_smul.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.coordinates_iff_unit_smul.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero),
        funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix NumberField IntermediateField

def IsDominatedAtLargePrimes (n : ℕ) (u : AlgebraicClosureRat) (v : Set AlgebraicClosureRat) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p),
  n < p → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def ThetaNullsDominated (n : ℕ) {g : ℕ} (y : BoundedCoordinatePair (Fin g) 8 → AlgebraicClosureRat) : Prop :=
  ∀ a b : BoundedCoordinatePair (Fin g) 8,
    IsDominatedAtLargePrimes n (y a) (y '' {b' | ∃ t, integerRepresentatives b' = integerRepresentatives b + 2 • t})

def InertiaFixesTorsionAbove (n : ℕ) (z : AlgebraicClosureRat) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p) (γ : RingAut AlgebraicClosureRat),
  n < p → IsResiduePowerAction2 ι 1 γ → γ z = z

def RealizesTorsionThetaTable {g N M s : ℕ} (w : BoundedCoordinatePair (Fin g) s → BoundedCoordinatePair (Fin g) N → AlgebraicClosureRat) : Prop :=
  ∃ (e : AlgebraicClosureRat →+* ℂ) (Ω : _) (κ : ℂ),
  IsPeriodMatrix Ω ∧ κ ≠ 0 ∧ ∀ l b, thetaCoordinate2 N Ω (scaledLatticePoint M (integerRepresentatives l)) b = κ * e (w l b)

structure ThetaCertificate2 (g k m : ℕ) where
  classes : Set (BoundedCoordinatePair (Fin g) k)
  table : BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k) → BoundedCoordinatePair (Fin g) (16 * k) → AlgebraicClosureRat
  thetaNullValue : BoundedCoordinatePair (Fin g) 8 → AlgebraicClosureRat
  value : Fin m → BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k) → AlgebraicClosureRat
  origin : Fin m → AlgebraicClosureRat
  forms2 : List ((Fin (relationDegree2 g (16 * k)) → Fin m) → AlgebraicClosureRat)

namespace ThetaCertificate2

variable {g k m : ℕ} (c : ThetaCertificate2 g k m)

def IsSymplecticOrthogonal2 (b : BoundedCoordinatePair (Fin g) (16 * k)) : Prop :=
  ∀ a ∈ c.classes, (k : ℤ) ∣ (integerRepresentatives b).1 ⬝ᵥ (integerRepresentatives a).2 - (integerRepresentatives b).2 ⬝ᵥ
    (integerRepresentatives a).1

structure IsValidCertificate3 (K : AlgebraicIntermediateField2) (n : ℕ) : Prop where
  ne_zero : k ≠ 0
  zero_mem : ∃ a ∈ c.classes, integerRepresentatives a = 0
  isThetaValueTable : RealizesTorsionThetaTable (M := certificateDenominator g k) c.table
  hSpanning4 : Submodule.span AlgebraicClosureRat (Set.range c.value) = Submodule.span AlgebraicClosureRat ((fun b l =>
    c.table l b) '' {b | c.IsSymplecticOrthogonal2 b})
  kernel : ∀ v, (∀ l, ∑ μ, v μ * ∏ j, c.value (μ j) l = 0) ↔
    v ∈ Submodule.span AlgebraicClosureRat {Q | Q ∈ c.forms2}
  hLattice15 : (∀ i, c.origin i ∈ K) ∧ ∀ Q ∈ c.forms2, ∀ μ, Q μ ∈ K
  zero : ∀ l, integerRepresentatives l = 0 → (∀ i, c.value i l = c.origin i) ∧
    ∀ b b', integerRepresentatives b' = (2 * k) • integerRepresentatives b → c.table l b' = c.thetaNullValue b
  dist_reduction_is_little_o : ThetaNullsDominated n c.thetaNullValue
  exists_bad_primes : ∀ l, ∀ a ∈ c.classes, ∀ t,
    integerRepresentatives l = (4 * certificateDenominator g k) • (integerRepresentatives a + k • t) →
    ∀ i j, InertiaFixesTorsionAbove n (c.value i l / c.value j l)

def Small2 (H : ℕ) : Prop :=
  k + m + c.forms2.length ≤ H ∧ ∀ z, (∃ l b, c.table l b = z) ∨ (∃ i l, c.value i l = z) ∨
  (∃ Q ∈ c.forms2, ∃ μ, Q μ = z) → ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
    (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

def PresentsVariety2 {K : AlgebraicIntermediateField2} (A : AbelianVariety5 K) : Prop :=
  ∃ ch : importedCharts A.X (Fin m), ch.HasChartCoordinates (0 : GeometricPoints2 A).toSchemeHom c.origin ∧
  ∀ y : Fin m → AlgebraicClosureRat, (∃ P : GeometricPoints2 A, ch.HasChartCoordinates P.toSchemeHom y) ↔ y ≠ 0 ∧
    ∀ Q ∈ c.forms2, ∑ μ, Q μ * ∏ j, y (μ j) = 0

end ThetaCertificate2

def GoodReductionThetaCriterion : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (e : AlgebraicClosureRat →+* ℂ) g
  (F : AnalyticUniformization2 A e g) Ω k n
  (y : BoundedCoordinatePair (Fin g) 8 → AlgebraicClosureRat), 2 ≤ n → k ≠ 0 → IsCommensuratePeriodLattice F.exp.ker Ω k →
    RepresentsPoint3 e y (thetaNullValue 8 Ω) →
  (HasBoundedReduction g n A ↔ ThetaNullsDominated n y ∧
    ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w) (s : absoluteFixingGroup2 K) (P : GeometricPoints2 A), n < E.p →
    IsResiduePowerAction2 E.e 1 s.1 → 4 • P = 0 → s • P = P)

def LatticeThetaSpanning : Prop :=
  ∀ (g k : ℕ) (C : Type) [AddCommGroup C] Γ (X : GaloisThetaSystem2 g k C Γ) F, X.IsThetaForm3 F →
  F ∈ Submodule.span ℂ (Set.range X.translatedTheta)

def UnramifiedCriterion : Prop := ∀ (L : AlgebraicIntermediateField2) [NumberField L] (n : ℕ),
  (∀ z ∈ L, InertiaFixesTorsionAbove n z) ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr L

end Reduction24

end
