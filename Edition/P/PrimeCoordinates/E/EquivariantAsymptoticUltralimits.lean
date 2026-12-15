/- Reading edition
Constructs an equivariant ultralimit for eventually invariant base sequences and transfers
distance bounds, first moments, addition identities, and cancellation properties for
admissible sequences.
-/

module

public import P.PrimeCoordinates.A.AsymptoticFiberInterpolationTransfer
import P.PrimeCoordinates.O.OppositeTranslationAndUltralimitActions
import P.PrimeCoordinates.F.FiberInterpolationUnderUltralimits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ]

def IsAdmissibleExtension (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂differenceMeasure (x d) (V d) ≤ ε

structure EquivariantAsymptoticLimit (a : GroupAction2 Γ M) (V : ℕ → M.F) where
  N : FiniteRankModel.{0} (PrimeFieldClosure p)
  mass : N.mass2 = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  inducedMap : FiniteRankModel.DimensionPreservingMap M N
  low : (ℕ → M.F) → N.F
  hDist15 : ∀ x y, IsAdmissibleExtension V x → IsAdmissibleExtension V y → dist (low x) (low y) = exists_ultrafilter_limit U fun d => asymptoticDist (V d) (x d) (y d)
  graphSpec : ∀ u, inducedMap.toFiltration3 u = low fun d => u ⊞₂ V d
  b : GroupAction2 Γ N
  hLowerMap : ∀ g x, IsAdmissibleExtension V x → b.toFiltration3 g (low x) = low fun d => a.toFiltration3 g (x d)
  hHomApp : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (inducedMap.inducedMap ι S) = inducedMap.inducedMap ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, pairing2 (V d) (fibreInterp p C z s) ≤ ∑ v ∈ C, pairing2 (V d) (z v)) →
    inducedMap.toFiltration3 (fibreInterp p C z s) = fibreInterp p C (fun v => inducedMap.toFiltration3 (z v)) s

private theorem IsAdmissibleExtension.uniformly_approximable_translates {V x : ℕ → M.F} (hx : IsAdmissibleExtension V x) {N : ℕ → FiniteRankModel.{0} (PrimeFieldClosure p)} {inducedMap : ∀ d, FiniteRankModel.DimensionPreservingMap M (N d)}
    {V' : ∀ d, (N d).F} (h : ∀ d, FiniteRankModel.AsymptoticCompatibility (inducedMap d) (V d) (V' d)) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : Filtration2.uniformlyApproximableAlong 𝒰 fun d => (inducedMap d).toFiltration3 (x d) ⊞₂ V' d := fun ε hε => by
  obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
  exact ⟨A.toNNReal, h𝒰 <| hA.mono fun d hd =>
    (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ((AsymptoticFiltrationGeometry.dist_sq_map_box_opposite_truncate_le (h d) (x d) A).trans hd)⟩

theorem exists_equivariant_asymptotic_limit (hM : M.mass2 = 1) (a : GroupAction2 Γ M) (V : ℕ → M.F) (h : ∀ g, ∀ᶠ d in atTop, a.toFiltration3 g (V d) = V d) :
    Nonempty (EquivariantAsymptoticLimit a V) := by
  let H : ℕ → Subgroup Γ := fun d => @MulAction.stabilizer Γ M.F _ (AsymptoticFiltrationGeometry.toF a).toMulAction2 (V d)
  choose N inducedMap V' b segmentPoint fix hEquivariant bot using fun d => exists_equivariant_fibre_transfer (a.comp (H d).subtype) (V d) fun g => g.2
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := FiniteRankModel.exists_ultraproduct_of_bdd (hyperfilter ℕ) N M.mass2 fun d => (inducedMap d).mass2.le
  obtain ⟨B, π, hπ, hB⟩ := AsymptoticFiltrationGeometry.exists_ultralimit_group_action U H (fun g => h𝒰 (h g)) fun d => AsymptoticFiltrationGeometry.toF (b d)
  have hUltraAll : ∀ g, ∀ᶠ d in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      ((b d).hom (π g d)).app ι ((inducedMap d).inducedMap ι S) = (inducedMap d).inducedMap ι ((a.hom g).app ι S) :=
    fun g => (hπ g).mono fun d hd ι _ S =>
      (hEquivariant d (π g d) ι S).trans (congrArg (fun γ => (inducedMap d).inducedMap ι ((a.hom γ).app ι S)) hd)
  refine ⟨{
    N := Ω
    mass := (U.pushforward2 inducedMap).mass2.trans hM
    U := hyperfilter ℕ
    hU := h𝒰
    inducedMap := U.pushforward2 inducedMap
    low := fun x => U.ultralimitFiltration fun d => (inducedMap d).toFiltration3 (x d) ⊞₂ V' d
    hDist15 := fun x y hx hy => ?_
    graphSpec := fun u => ?_
    b := AsymptoticFiltrationGeometry.ofF B
    hLowerMap := fun g x hx => ?_
    hHomApp := fun g ι _ S => (hB g ι _).trans (U.class_eq_of_eventually_eq ((hUltraAll g).mono fun d hd => hd ι S))
    bot := fun C z s hz => AsymptoticFiltrationGeometry.fiberInterp_ultralimit_of_eventually C z s U inducedMap (h𝒰 (hz.mono fun d hd => bot d C z s hd)) }⟩
  · refine (ultrafilterLimit_eq_of_tendsto ?_).symm
    simpa only [AsymptoticFiltrationGeometry.dist_low_eq_of_additivity (segmentPoint _)] using (U.latticeUltraproduct Unit).tendsto_dist_ultraproduct (hx.uniformly_approximable_translates segmentPoint h𝒰) (hy.uniformly_approximable_translates segmentPoint h𝒰)
  · simp only [AsymptoticFiltrationGeometry.low_box_of_eventual_box_eq (segmentPoint _), U.induced_eq_graded_filtration]
  · refine (U.action_ultralimitFiltration (b := B) (fun d => (b d).size2 (π g d)) (hB g Unit) (hx.uniformly_approximable_translates segmentPoint h𝒰)).trans ?_
    refine (U.latticeUltraproduct Unit).ultraproduct_congr ((hUltraAll g).mono fun d hd => ?_)
    rw [FiniteRankModel.isoTransfer_add]
    exact congrArg₂ _ (Filtration2.ext (funext fun c => hd Unit _)) (fix d (π g d))

theorem admissible_of_eventual_measure_eq {V x : ℕ → M.F} {y y' : M.F} (h : ∀ᶠ d in atTop, differenceMeasure (x d) (V d) = differenceMeasure y y') :
    IsAdmissibleExtension V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((AsymptoticFiltrationGeometry.tendsto_dist_truncate2 (AsymptoticFiltrationGeometry.memLp_id_differenceMeasure y y')).eventually_le_const hε).exists
  exact ⟨A, h.mono fun d hd => by rwa [hd]⟩
theorem admissible_constant_translate (V : ℕ → M.F) (u : M.F) : IsAdmissibleExtension V fun d => u ⊞₂ V d :=
  admissible_of_eventual_measure_eq (.of_forall fun d => AsymptoticFiltrationGeometry.differenceMeasure_box_self (V d) u)
theorem IsAdmissibleExtension.congr {V x y : ℕ → M.F} (h : IsAdmissibleExtension V x) (e : ∀ᶠ d in atTop, x d = y d) : IsAdmissibleExtension V y := fun ε hε => by
  obtain ⟨A, hA⟩ := h ε hε
  exact ⟨A, (hA.and e).mono fun d hd => hd.2 ▸ hd.1⟩

private theorem admissible_base (V : ℕ → M.F) : IsAdmissibleExtension V V := by simpa only [zero_box] using admissible_constant_translate V 0

private theorem IsAdmissibleExtension.exists_bounded_dist {V x : ℕ → M.F} (h : IsAdmissibleExtension V x) : ∃ C, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := h 1 one_pos
  refine ⟨√(2 * 1 + 2 * A ^ 2 * M.mass2), hA.mono fun d hd => Real.le_sqrt_of_sq_le ?_⟩
  linarith [AsymptoticFiltrationGeometry.dist_sq_le_tail_integral_add_mass (x d) (V d) A]

namespace EquivariantAsymptoticLimit
variable {a : GroupAction2 Γ M} {V : ℕ → M.F} (T : EquivariantAsymptoticLimit a V)

private theorem tendsto_dist_ultraproduct {x y : ℕ → M.F} (hx : IsAdmissibleExtension V x) (hy : IsAdmissibleExtension V y) :
    Tendsto (fun d => asymptoticDist (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := hx.exists_bounded_dist
  obtain ⟨D, hD⟩ := hy.exists_bounded_dist
  rw [T.hDist15 x y hx hy]
  refine tendsto_ultrafilterLimit_of_bounded (C := C + D) _ (T.hU ((hC.and hD).mono fun d hd => ?_))
  rw [abs_of_nonneg (asymptotic_dist_nonneg _ _ _)]
  linarith [asymptotic_dist_le_dist (V d) (x d) (y d), dist_triangle_right (x d) (y d) (V d), hd.1, hd.2]

private theorem limit_eq_of_eventually_const {f : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 s)) (e : ∀ᶠ d in atTop, f d = r) : s = r :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (T.hU (e.mono fun _ hd => hd.symm)))

private theorem limit_le_of_eventually_le {f g : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 r)) (h' : Tendsto g T.U (𝓝 s))
    (e : ∀ᶠ d in atTop, f d ≤ g d) : r ≤ s := le_of_tendsto_of_tendsto h h' (T.hU e)

theorem low_congr {x y : ℕ → M.F} (h : IsAdmissibleExtension V x) (e : ∀ᶠ d in atTop, x d = y d) : T.low x = T.low y :=
  dist_eq_zero.1 <| T.limit_eq_of_eventually_const (T.tendsto_dist_ultraproduct h (h.congr e)) <| e.mono fun d hd =>
    le_antisymm (by simpa only [hd, dist_self] using asymptotic_dist_le_dist (V d) (y d) (y d)) (asymptotic_dist_nonneg _ _ _)
theorem low_base : T.low V = 0 := by simpa only [zero_box, FiniteRankModel.DimensionPreservingMap.transfer_zero] using (T.graphSpec 0).symm
theorem transfer_equivariant (g : Γ) (u : M.F) : T.b.toFiltration3 g (T.inducedMap.toFiltration3 u) = T.inducedMap.toFiltration3 (a.toFiltration3 g u) :=
  Filtration2.ext (funext fun c => T.hHomApp g Unit (u.step c))

private theorem tendsto_dist_to_norm_low {x : ℕ → M.F} (h : IsAdmissibleExtension V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (norm2 (T.low x))) := by
  simpa only [AsymptoticFiltrationGeometry.asymptoticDist_self_right, T.low_base, norm2] using T.tendsto_dist_ultraproduct h (admissible_base V)

theorem norm_low_of_eventual_dist_eq {x : ℕ → M.F} (h : IsAdmissibleExtension V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    norm2 (T.low x) = r := T.limit_eq_of_eventually_const (T.tendsto_dist_to_norm_low h) e

private theorem tendsto_polarization_to_gram_low {x : ℕ → M.F} (hx : IsAdmissibleExtension V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + norm2 u ^ 2 - asymptoticDist (V d) (x d) (u ⊞₂ V d) ^ 2) / 2) T.U
      (𝓝 (pairing2 (T.low x) (T.inducedMap.toFiltration3 u))) := by
  rw [pairing2, FiniteRankModel.DimensionPreservingMap.normOf_transfer, T.graphSpec]
  exact ((((T.tendsto_dist_to_norm_low hx).pow 2).add_const _).sub ((T.tendsto_dist_ultraproduct hx (admissible_constant_translate V u)).pow 2)).div_const 2

theorem le_gram_low_transfer {x : ℕ → M.F} (hx : IsAdmissibleExtension V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ pairing2 (x d) u - pairing2 (V d) u) : r ≤ pairing2 (T.low x) (T.inducedMap.toFiltration3 u) :=
  T.limit_le_of_eventually_le tendsto_const_nhds (T.tendsto_polarization_to_gram_low hx u) (h.mono fun _ hd => hd.trans (AsymptoticFiltrationGeometry.gram_sub_le_of_asymptoticDist _ _ _))
theorem first_moment_low_of_eventual_sub_eq {x : ℕ → M.F} (h : IsAdmissibleExtension V x) {r : ℝ} (e : ∀ᶠ d in atTop, (x d).mean2 - (V d).mean2 = r) :
    (T.low x).mean2 = r := by
  have key : ∀ c : ℝ, c * r ≤ c * (T.low x).mean2 := fun c => by
    have := T.le_gram_low_transfer h (Filtration2.const c) (r := c * r) <| e.mono fun d hd => by
      rw [inner_comm, inner_comm (V d), Filtration2.inner_const_left, Filtration2.inner_const_left, ← hd, mul_sub]
    rwa [FiniteRankModel.DimensionPreservingMap.toFiltration3, Filtration2.map_const2, inner_comm, Filtration2.inner_const_left] at this
  linarith [key 1, key (-1)]
theorem transfer_dist_box_of_additivity {u u' : M.F} (h : ∀ᶠ d in atTop, pairing2 (V d) (u ⊞₂ u') = pairing2 (V d) u + pairing2 (V d) u') :
    dist (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = dist u u' ∧ T.inducedMap.toFiltration3 (u ⊞₂ u') = T.inducedMap.toFiltration3 u ⊞₂ T.inducedMap.toFiltration3 u' := by
  have iso : dist (T.inducedMap.toFiltration3 u) (T.inducedMap.toFiltration3 u') = dist u u' := by
    rw [T.graphSpec, T.graphSpec]
    exact T.limit_eq_of_eventually_const (T.tendsto_dist_ultraproduct (admissible_constant_translate V u) (admissible_constant_translate V u')) (h.mono fun _ => AsymptoticFiltrationGeometry.asymptoticDist_box_eq_of_gram_add)
  exact ⟨iso, Filtration2.map_box_of_dist_eq2 _ _ _ iso⟩
theorem transfer_smul2 (c : ℝ≥0) (u : M.F) : T.inducedMap.toFiltration3 (c • u) = c • T.inducedMap.toFiltration3 u := T.inducedMap.transfer_smul c u
theorem dist_low_eq_of_additivity {x y : ℕ → M.F} (hx : IsAdmissibleExtension V x) (hy : IsAdmissibleExtension V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, pairing2 (V d) (x d ⊞₂ y d) = pairing2 (V d) (x d) + pairing2 (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  T.limit_eq_of_eventually_const (T.tendsto_dist_ultraproduct hx hy) (h.mono fun _ hd => (AsymptoticFiltrationGeometry.asymptoticDist_eq_of_gram_add hd.1).trans hd.2)
theorem dist_low_le_of_eventually_le {x y : ℕ → M.F} (hx : IsAdmissibleExtension V x) (hy : IsAdmissibleExtension V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  T.limit_le_of_eventually_le (T.tendsto_dist_ultraproduct hx hy) tendsto_const_nhds (h.mono fun _ hd => (asymptotic_dist_le_dist _ _ _).trans hd)
theorem low_box_of_eventual_box_eq {x y z : ℕ → M.F} (hx : IsAdmissibleExtension V x) (hy : IsAdmissibleExtension V y) (hz : IsAdmissibleExtension V z)
    (h : ∀ᶠ d in atTop, pairing2 (V d) (x d ⊞₂ y d) = pairing2 (V d) (x d) + pairing2 (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have norm : norm2 (T.low z) ^ 2 = norm2 (T.low x ⊞₂ T.low y) ^ 2 := by
    have lim := ((((T.tendsto_dist_to_norm_low hx).pow 2).const_mul 2).add (((T.tendsto_dist_to_norm_low hy).pow 2).const_mul 2)).sub
      ((T.tendsto_dist_ultraproduct hx hy).pow 2)
    have := tendsto_nhds_unique_of_eventuallyEq ((T.tendsto_dist_to_norm_low hz).pow 2) lim <| T.hU <| h.mono fun d hd => by
      simp only [AsymptoticFiltrationGeometry.asymptoticDist_eq_of_gram_add hd.1]
      exact AsymptoticFiltrationGeometry.dist_sq_of_box_eq_and_gram_add hd.1 hd.2
    rw [this, normOf_box_sq, dist_sq_eq_norm_sq_sub_inner]
    ring
  have h₁ : dist (T.low z) (T.low x) ≤ norm2 (T.low y) :=
    T.limit_le_of_eventually_le (T.tendsto_dist_ultraproduct hz hx) (T.tendsto_dist_to_norm_low hy) (h.mono fun _ hd => AsymptoticFiltrationGeometry.asymptoticDist_le_of_box_eq hd.2)
  have h₂ : dist (T.low z) (T.low y) ≤ norm2 (T.low x) :=
    T.limit_le_of_eventually_le (T.tendsto_dist_ultraproduct hz hy) (T.tendsto_dist_to_norm_low hx)
      (h.mono fun _ hd => AsymptoticFiltrationGeometry.asymptoticDist_le_of_box_eq ((box_comm _ _).trans hd.2))
  refine (eq_add_of_norm_le ?_ ?_).symm
  · exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 norm |>.le
  · have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
    rw [dist_sq_eq_norm_sq_sub_inner] at h₃ h₄
    linarith
theorem low_box_transfer {x : ℕ → M.F} {u : M.F} (hx : IsAdmissibleExtension V x) (hz : IsAdmissibleExtension V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, pairing2 (V d) (x d ⊞₂ u) = pairing2 (V d) (x d) + pairing2 (V d) u) :
    T.low x ⊞₂ T.inducedMap.toFiltration3 u = T.low fun d => x d ⊞₂ u := by
  rw [T.graphSpec]
  refine T.low_box_of_eventual_box_eq hx (admissible_constant_translate V u) hz (h.mono fun d hd => ?_)
  have e : x d ⊞₂ (u ⊞₂ V d) = x d ⊞₂ u ⊞₂ V d := by
    simpa only [MetricCone.zero_smul2, box_zero, zero_add, one_smul] using box_translates_of_additivity (V d) (x d) u hd 0 1
  exact ⟨by rw [e, AsymptoticFiltrationGeometry.gram_box_self_right, AsymptoticFiltrationGeometry.gram_box_self_right, hd, add_assoc], e⟩
theorem transfer_opposite_and_cancellation {n n' : M.F} (h : Filtration2.IsOpposite n n') (hk : ∀ᶠ d in atTop, Filtration2.CancelsOnSteps n n' (V d)) :
    Filtration2.IsOpposite (T.inducedMap.toFiltration3 n) (T.inducedMap.toFiltration3 n') ∧ (∀ u, Filtration2.CancelsOnSteps n n' u → Filtration2.CancelsOnSteps (T.inducedMap.toFiltration3 n) (T.inducedMap.toFiltration3 n') (T.inducedMap.toFiltration3 u)) ∧
    ∀ x, IsAdmissibleExtension V x → (∀ᶠ d in atTop, Filtration2.CancelsOnSteps n n' (x d)) → Filtration2.CancelsOnSteps (T.inducedMap.toFiltration3 n) (T.inducedMap.toFiltration3 n') (T.low x) := by
  have zero : n ⊞₂ n' = 0 := h
  have hFiltrationRel : Filtration2.IsOpposite (T.inducedMap.toFiltration3 n) (T.inducedMap.toFiltration3 n') := by
    have := (T.transfer_dist_box_of_additivity (u := n) (u' := n') <| hk.mono fun d hd => by
      rw [zero, inner_zero_right2, (h.compatible_iff_inner_add_eq_zero _).1 hd]).2
    rw [zero, FiniteRankModel.DimensionPreservingMap.transfer_zero] at this
    exact this.symm
  refine ⟨hFiltrationRel, fun u hu => (hFiltrationRel.compatible_iff_inner_add_eq_zero _).2 (le_antisymm (hFiltrationRel.inner_add_inner_nonpos _) ?_),
    fun x hx hx' => (hFiltrationRel.compatible_iff_inner_add_eq_zero _).2 (le_antisymm (hFiltrationRel.inner_add_inner_nonpos _) ?_)⟩
  · linarith [(h.compatible_iff_inner_add_eq_zero _).1 hu, T.inducedMap.inner_add_inner_nonpos u n, T.inducedMap.inner_add_inner_nonpos u n']
  · refine T.limit_le_of_eventually_le tendsto_const_nhds ((T.tendsto_polarization_to_gram_low hx n).add (T.tendsto_polarization_to_gram_low hx n')) ?_
    filter_upwards [hk, hx'] with d h₁ h₂
    linarith [(h.compatible_iff_inner_add_eq_zero _).1 h₁, (h.compatible_iff_inner_add_eq_zero _).1 h₂, AsymptoticFiltrationGeometry.gram_sub_le_of_asymptoticDist (V d) (x d) n, AsymptoticFiltrationGeometry.gram_sub_le_of_asymptoticDist (V d) (x d) n']
end EquivariantAsymptoticLimit

end AuxiliaryTheory.PrimeCoordinates
