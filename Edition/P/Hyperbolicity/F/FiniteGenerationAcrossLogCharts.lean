/- Reading edition
Proves finite generation of chart modules of boundary generators, logarithmic pairs and
dual forms, and transfers their elements between charts by clearing coordinate
denominators.
-/

import P.Hyperbolicity.A.ArithmeticChartData
import P.Hyperbolicity.L.LocalLogarithmicDerivationBasis
import P.Hyperbolicity.K.KaehlerRankOfSmoothCharts

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ImportedModel k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem eventually_ratio_pow_mul_mem_chart2 (Y : ImportedModel k K) (b c : Fin (Y.M + 1)) {r : K} (hr : r ∈ Y.chart2 b) :
    ∃ T : ℕ, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * r ∈ Y.chart2 c := by
  have hq : Y.x b / Y.x c ∈ Y.chart2 c := coord_ratio_mem_chart2 Y c b
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, fun e he => ?_⟩
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    have : (Y.x b / Y.x c) ^ (e + 1) * (Y.x i / Y.x b) = (Y.x b / Y.x c) ^ e * (Y.x i / Y.x c) := by
      rw [pow_succ]
      field_simp
    rw [this]
    exact mul_mem (pow_mem hq e) (coord_ratio_mem_chart2 Y c i)
  | algebraMap r => exact ⟨0, fun e _ => mul_mem (pow_mem hq e) (Subalgebra.algebraMap_mem _ r)⟩
  | add x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨thresholdY, h2⟩ := hy
    exact ⟨max T1 thresholdY, fun e he => by
      rw [mul_add]
      exact add_mem (h1 e (le_of_max_le_left he)) (h2 e (le_of_max_le_right he))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨thresholdY, h2⟩ := hy
    refine ⟨T1 + thresholdY, fun e he => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le he
    have : (Y.x b / Y.x c) ^ (T1 + thresholdY + m) * (x * y) =
        ((Y.x b / Y.x c) ^ (T1 + m) * x) * ((Y.x b / Y.x c) ^ thresholdY * y) := by ring
    rw [this]
    exact mul_mem (h1 _ (by omega)) (h2 _ le_rfl)

private theorem chart_mul_mem_submodule {c : Fin (Y.M + 1)} {N : Submodule (Y.chart2 c) K} {r w : K}
    (hr : r ∈ Y.chart2 c) (hw : w ∈ N) : r * w ∈ N :=
  N.smul_mem ⟨r, hr⟩ hw

theorem chart_isNoetherianRing (Y : ImportedModel k K) (b : Fin (Y.M + 1)) :
    IsNoetherianRing (Y.chart2 b) := by
  have : Algebra.FiniteType k (Y.chart2 b) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)
  exact Algebra.FiniteType.isNoetherianRing k _

theorem boundary_span_fg (b : Fin (Y.M + 1)) : (chartFunctionSpan Y₀ Y g d (b₀ b) b).FG :=
  Submodule.fg_span (Set.finite_range _)

theorem boundary_span_change_chart (hS : ProductCompatibility Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ chartFunctionSpan Y₀ Y g d (b₀ b) b,
      ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ chartFunctionSpan Y₀ Y g d (b₀ c) c := by
  intro w hw
  have hq : Y.x b / Y.x c ∈ Y.chart2 c := coord_ratio_mem_chart2 Y c b
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with hRhoDef
  have hρ : ρ ∈ Y.chart2 b := hS.hChartLe2 b (pow_mem (coord_ratio_mem_chart2 Y₀ (b₀ b) (b₀ c)) d)
  have hgen : ∀ l, chartFunction Y₀ g d (b₀ b) l = ρ * chartFunction Y₀ g d (b₀ c) l := by
    intro l
    have h1 := Y₀.x_ne (b₀ b)
    have h2 := Y₀.x_ne (b₀ c)
    simp only [chartFunction, hRhoDef, div_pow]
    field_simp
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨T, hT⟩ := eventually_ratio_pow_mul_mem_chart2 Y b c hρ
    refine ⟨T, ?_⟩
    rw [hgen, smul_eq_mul, ← mul_assoc]
    exact chart_mul_mem_submodule (hT T le_rfl) (Submodule.subset_span ⟨l, rfl⟩)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e1, h1⟩ := hx
    obtain ⟨e2, h2⟩ := hy
    refine ⟨e1 + e2, ?_⟩
    have : (Y.x b / Y.x c) ^ (e1 + e2) • (x + y) =
        (Y.x b / Y.x c) ^ e2 * ((Y.x b / Y.x c) ^ e1 • x) +
          (Y.x b / Y.x c) ^ e1 * ((Y.x b / Y.x c) ^ e2 • y) := by
      simp only [smul_eq_mul]; ring
    rw [this]
    exact add_mem (chart_mul_mem_submodule (pow_mem hq _) h1) (chart_mul_mem_submodule (pow_mem hq _) h2)
  | smul a x _ hx =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨T, hT⟩ := eventually_ratio_pow_mul_mem_chart2 Y b c a.2
    refine ⟨e + T, ?_⟩
    have : (Y.x b / Y.x c) ^ (e + T) • (a • x) =
        ((Y.x b / Y.x c) ^ T * (a : K)) * ((Y.x b / Y.x c) ^ e • x) := by
      simp only [smul_eq_mul, Subalgebra.smul_def]; ring
    rw [this]
    exact chart_mul_mem_submodule (hT T le_rfl) he

private theorem exists_uniform_threshold_finset {ι : Type*} (S : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ S, ∃ T, ∀ e, T ≤ e → P i e) : ∃ T, ∀ i ∈ S, ∀ e, T ≤ e → P i e := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S _ ih =>
    obtain ⟨T1, h1⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨thresholdY, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨max T1 thresholdY, fun i hi e he => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h1 e (le_of_max_le_left he)
    · exact h2 i hi e (le_of_max_le_right he)

private theorem fg_of_injective_chart_coordinates {ι M : Type} [Finite ι] [AddCommGroup M] {b : Fin (Y.M + 1)}
    [Module (Y.chart2 b) M] (N : Submodule (Y.chart2 b) M) (φ : M →ₗ[Y.chart2 b] (ι → K))
    (hφ : Function.Injective φ) (hN : ∀ w ∈ N, ∀ i, φ w i ∈ Y.chart2 b) : N.FG := by
  have := chart_isNoetherianRing Y b
  let ψ : (ι → Y.chart2 b) →ₗ[Y.chart2 b] (ι → K) :=
    LinearMap.pi fun i => Algebra.linearMap (Y.chart2 b) K ∘ₗ LinearMap.proj i
  have hfg : (LinearMap.range ψ).FG := by
    rw [LinearMap.range_eq_map]
    exact (Module.finite_def.mp inferInstance).map ψ
  have := isNoetherian_of_fg_of_noetherian _ hfg
  refine Submodule.fg_of_fg_map_injective φ hφ (isNoetherian_submodule.mp this _ ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨fun i => ⟨φ w i, hN w hw i⟩, funext fun i => rfl⟩

private theorem mem_chart_log_pairs_iff {b : Fin (Y.M + 1)} {J : Submodule (Y.chart2 b) K} {w : TwistedDerivation k K} :
    w ∈ preservingFields Y b J ↔ (∀ a ∈ Y.chart2 b, w.1 a ∈ Y.chart2 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.chart2 b := Iff.rfl

private theorem mem_chart_log_forms_iff {b : Fin (Y.M + 1)} {N : Submodule (Y.chart2 b) (TwistedDerivation k K)}
    {ω : Module.Dual K (TwistedDerivation k K)} : ω ∈ dualSubmodule2 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.chart2 b := Iff.rfl

private def logPairCoordinates (Y : ImportedModel k K) (b : Fin (Y.M + 1)) :
    TwistedDerivation k K →ₗ[Y.chart2 b] (Option (Fin (Y.M + 1)) → K) where
  toFun w o := o.elim (w.2 + w.1 (Y.x b) / Y.x b) fun i => w.1 (Y.x i / Y.x b)
  map_add' w w' := by
    funext o
    cases o with
    | none => simp [add_div]; ring
    | some i => simp
  map_smul' a w := by
    funext o
    cases o with
    | none => simp [Subalgebra.smul_def]; ring
    | some i => simp [Subalgebra.smul_def]

private theorem logPairCoordinates_injective (Y : ImportedModel k K) (b : Fin (Y.M + 1)) :
    Function.Injective (logPairCoordinates Y b) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h1 : ∀ i, w.1 (Y.x i / Y.x b) = 0 := fun i => congrFun hw (some i)
  have hA : Set.EqOn w.1 0 (Y.chart2 b : Set K) :=
    Derivation.eqOn_adjoin (D1 := w.1) (D2 := 0) (s := Set.range fun i => Y.x i / Y.x b)
      (by rintro _ ⟨i, rfl⟩; simpa using h1 i)
  have hD : w.1 = 0 := by
    have := JacobianRankCriterion.isFractionRing_chart Y b
    ext y
    obtain ⟨x, t, -, rfl⟩ := IsFractionRing.div_surjective (A := Y.chart2 b) y
    have hx : w.1 (x : K) = 0 := by simpa using hA x.2
    have ht : w.1 (t : K) = 0 := by simpa using hA t.2
    simp [Derivation.leibniz_div, hx, ht]
  have h2 : w.2 + w.1 (Y.x b) / Y.x b = 0 := congrFun hw none
  rw [hD] at h2
  simp only [Derivation.zero_apply, zero_div, add_zero] at h2
  exact Prod.ext hD h2

theorem log_pairs_on_fg (b : Fin (Y.M + 1)) : (fieldsOn Y₀ Y g d b₀ b).FG := by
  refine fg_of_injective_chart_coordinates _ (logPairCoordinates Y b) (logPairCoordinates_injective Y b) fun w hw o => ?_
  obtain ⟨hA, -, hE⟩ := mem_chart_log_pairs_iff.mp hw
  cases o with
  | none => exact hE
  | some i => exact hA _ (coord_ratio_mem_chart2 Y b i)

theorem log_pairs_change_chart (hS : ProductCompatibility Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ w ∈ fieldsOn Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • w ∈ fieldsOn Y₀ Y g d b₀ c := by
  intro w hw
  obtain ⟨hA, hIndexJ, hE⟩ := mem_chart_log_pairs_iff.mp hw
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.chart2 c := coord_ratio_mem_chart2 Y c b
  have hα : Y.x c / Y.x b ∈ Y.chart2 b := coord_ratio_mem_chart2 Y b c
  set D := w.1 with hDDef
  have det_ratio_mem : ∀ i ∈ (Finset.univ : Finset (Fin (Y.M + 1))), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) ∈ Y.chart2 c := by
    intro i _
    have hi := coord_ratio_mem_chart2 Y b i
    obtain ⟨T1, h1⟩ := eventually_ratio_pow_mul_mem_chart2 Y b c (mul_mem hi (hA _ hα))
    obtain ⟨thresholdY, h2⟩ := eventually_ratio_pow_mul_mem_chart2 Y b c (hA _ hi)
    refine ⟨max T1 thresholdY, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (Y.x i / Y.x c) = (Y.x b / Y.x c) ^ (e + 1) * D (Y.x i / Y.x b) -
        (Y.x b / Y.x c) ^ (e + 2) * ((Y.x i / Y.x b) * D (Y.x c / Y.x b)) := by
      rw [pow_add _ e 1, pow_add _ e 2]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact sub_mem (h2 _ (by omega)) (h1 _ (by omega))
  set ρ : K := (Y₀.x (b₀ c) / Y₀.x (b₀ b)) ^ d with hRhoDef
  have hρ : ρ ∈ Y.chart2 b := hS.hChartLe2 b (pow_mem (coord_ratio_mem_chart2 Y₀ (b₀ b) (b₀ c)) d)
  have hRhoBound2 : ρ⁻¹ ∈ Y.chart2 c := by
    rw [hRhoDef, ← inv_pow, inv_div]
    exact hS.hChartLe2 c (pow_mem (coord_ratio_mem_chart2 Y₀ (b₀ c) (b₀ b)) d)
  have hgen : ∀ l, chartFunction Y₀ g d (b₀ c) l = chartFunction Y₀ g d (b₀ b) l / ρ := by
    intro l
    have := Y₀.x_ne (b₀ b)
    have := Y₀.x_ne (b₀ c)
    simp only [chartFunction, hRhoDef, div_pow]
    field_simp
  have hRhoNeZero2 : ρ ≠ 0 := pow_ne_zero _ (div_ne_zero (Y₀.x_ne _) (Y₀.x_ne _))
  have extendedStep2 : ∀ l ∈ (Finset.univ : Finset (Fin s)), ∃ T, ∀ e, T ≤ e →
      (Y.x b / Y.x c) ^ e * D (chartFunction Y₀ g d (b₀ c) l) ∈ chartFunctionSpan Y₀ Y g d (b₀ c) c := by
    intro l _
    have hfb : chartFunction Y₀ g d (b₀ b) l ∈ chartFunctionSpan Y₀ Y g d (b₀ b) b :=
      Submodule.subset_span ⟨l, rfl⟩
    have hfc : chartFunction Y₀ g d (b₀ c) l ∈ chartFunctionSpan Y₀ Y g d (b₀ c) c :=
      Submodule.subset_span ⟨l, rfl⟩
    obtain ⟨e1, he1⟩ := boundary_span_change_chart hS b c _ (hIndexJ _ hfb)
    obtain ⟨T, hT⟩ := eventually_ratio_pow_mul_mem_chart2 Y b c (hA _ hρ)
    refine ⟨max e1 T, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * D (chartFunction Y₀ g d (b₀ c) l) =
        ρ⁻¹ * ((Y.x b / Y.x c) ^ (e - e1) *
          ((Y.x b / Y.x c) ^ e1 • D (chartFunction Y₀ g d (b₀ b) l))) -
        ((Y.x b / Y.x c) ^ e * D ρ * ρ⁻¹) * chartFunction Y₀ g d (b₀ c) l := by
      rw [smul_eq_mul, ← mul_assoc ((Y.x b / Y.x c) ^ (e - e1)), ← pow_add,
        Nat.sub_add_cancel (le_of_max_le_left he), hgen, Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    rw [this]
    exact sub_mem (chart_mul_mem_submodule hRhoBound2 (chart_mul_mem_submodule (pow_mem hq _) he1))
      (chart_mul_mem_submodule (mul_mem (hT e (le_of_max_le_right he)) hRhoBound2) hfc)
  have of_finitelyGenerated : ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) ∈ Y.chart2 c := by
    obtain ⟨T1, h1⟩ := eventually_ratio_pow_mul_mem_chart2 Y b c hE
    obtain ⟨thresholdY, h2⟩ := eventually_ratio_pow_mul_mem_chart2 Y b c (hA _ hα)
    refine ⟨max T1 thresholdY, fun e he => ?_⟩
    have : (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x c) / Y.x c) =
        (Y.x b / Y.x c) ^ e * (w.2 + D (Y.x b) / Y.x b) +
          (Y.x b / Y.x c) ^ (e + 1) * D (Y.x c / Y.x b) := by
      rw [pow_add _ e 1]
      generalize (Y.x b / Y.x c) ^ e = P
      simp only [Derivation.leibniz_div, smul_eq_mul]
      field_simp
      ring
    rw [this]
    exact add_mem (h1 _ (le_of_max_le_left he)) (h2 _ (by omega))
  obtain ⟨UniformBoundsAndPairImplication, hT4⟩ := exists_uniform_threshold_finset _ _ det_ratio_mem
  obtain ⟨boundedVectorComparison, hTB⟩ := exists_uniform_threshold_finset _ _ extendedStep2
  obtain ⟨ThreeCirclesBound, hTAux3⟩ := of_finitelyGenerated
  obtain ⟨E, hEA, hTowerMono, hChartInv⟩ : ∃ E, UniformBoundsAndPairImplication ≤ E ∧ boundedVectorComparison ≤ E ∧ ThreeCirclesBound ≤ E :=
    ⟨max UniformBoundsAndPairImplication (max boundedVectorComparison ThreeCirclesBound), by omega, by omega, by omega⟩
  have hCeilBound3 : ∀ a ∈ Y.chart2 c, (Y.x b / Y.x c) ^ E * D a ∈ Y.chart2 c := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hT4 i (Finset.mem_univ _) E hEA
    | algebraMap r => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | mul x y hx' hy' hx hy =>
      have : (Y.x b / Y.x c) ^ E * D (x * y) =
          x * ((Y.x b / Y.x c) ^ E * D y) + y * ((Y.x b / Y.x c) ^ E * D x) := by
        rw [Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
  have hWitness2 : ∀ h ∈ chartFunctionSpan Y₀ Y g d (b₀ c) c,
      (Y.x b / Y.x c) ^ E * D h ∈ chartFunctionSpan Y₀ Y g d (b₀ c) c := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact hTB l (Finset.mem_univ _) E hTowerMono
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, mul_add]
      exact add_mem hx hy
    | smul r x hx' hx =>
      have : (Y.x b / Y.x c) ^ E * D (r • x) =
          (r : K) * ((Y.x b / Y.x c) ^ E * D x) + ((Y.x b / Y.x c) ^ E * D r) * x := by
        rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      rw [this]
      exact add_mem (chart_mul_mem_submodule r.2 hx) (chart_mul_mem_submodule (hCeilBound3 _ r.2) hx')
  refine ⟨E, mem_chart_log_pairs_iff.mpr ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩⟩
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using hCeilBound3 a ha
  · simpa only [Prod.smul_fst, Derivation.smul_apply, smul_eq_mul] using hWitness2 h hh
  · simp only [Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul]
    rw [mul_div_assoc, ← mul_add]
    exact hTAux3 E hChartInv

theorem formsOn_fg [CharZero k] (hS : ProductCompatibility Y₀ Y g d n b₀) (b : Fin (Y.M + 1)) :
    (dualLatticeAt Y₀ Y g d b₀ b).FG := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Y.chart2 b)
  obtain ⟨z, a, l, hloc⟩ := hS.nonempty_local_of_prime b ⟨m, hm.isPrime⟩ hm
  obtain ⟨D, v, -, -, -, -, ht, -⟩ :=
    exists_local_log_basis hS.trdeg hloc
  choose t htNeZero3 ht using ht
  have htne : ∀ j, (t j : K) ≠ 0 := fun j h => htNeZero3 j (by
    rw [show t j = 0 from Subtype.ext h]
    exact Submodule.zero_mem _)
  let φ : Module.Dual K (TwistedDerivation k K) →ₗ[Y.chart2 b] (Fin (n + 1) → K) :=
    { toFun := fun ω j => ω ((t j : K) • v j)
      map_add' := fun ω ω' => by funext j; simp [mul_add]
      map_smul' := fun r ω => by funext j; simp [Subalgebra.smul_def, mul_left_comm] }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro ω hω
    refine v.ext fun j => ?_
    have h := congrFun hω j
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, Pi.zero_apply] at h
    simpa [htne j] using h
  exact fg_of_injective_chart_coordinates _ φ hφ fun ω hω j => (mem_chart_log_forms_iff.mp hω) _ (ht j)

theorem formsOn_change_chart (hS : ProductCompatibility Y₀ Y g d n b₀) (b c : Fin (Y.M + 1)) :
    ∀ ω ∈ dualLatticeAt Y₀ Y g d b₀ b, ∃ e : ℕ, (Y.x b / Y.x c) ^ e • ω ∈ dualLatticeAt Y₀ Y g d b₀ c := by
  intro ω hω
  have hb := Y.x_ne b
  have hc := Y.x_ne c
  have hq : Y.x b / Y.x c ∈ Y.chart2 c := coord_ratio_mem_chart2 Y c b
  have key : ∀ w ∈ fieldsOn Y₀ Y g d b₀ c,
      ∃ T, ∀ e, T ≤ e → (Y.x b / Y.x c) ^ e * ω w ∈ Y.chart2 c := by
    intro w hw
    obtain ⟨e1, he1⟩ := log_pairs_change_chart hS c b w hw
    have ha : (Y.x c / Y.x b) ^ e1 * ω w ∈ Y.chart2 b := by
      simpa [map_smul] using (mem_chart_log_forms_iff.mp hω) _ he1
    obtain ⟨T, hT⟩ := eventually_ratio_pow_mul_mem_chart2 Y b c ha
    refine ⟨T, fun e he => ?_⟩
    have h := hT (e + e1) (by omega)
    have : (Y.x b / Y.x c) ^ (e + e1) * ((Y.x c / Y.x b) ^ e1 * ω w) =
        (Y.x b / Y.x c) ^ e * ω w := by
      rw [pow_add, mul_assoc, ← mul_assoc ((Y.x b / Y.x c) ^ e1), ← mul_pow,
        div_mul_div_cancel₀ hc, div_self hb, one_pow, one_mul]
    rwa [this] at h
  obtain ⟨G, hG⟩ := log_pairs_on_fg (Y₀ := Y₀) (g := g) (d := d) (b₀ := b₀) c
  obtain ⟨T, hT⟩ := exists_uniform_threshold_finset G
    (fun w e => (Y.x b / Y.x c) ^ e * ω w ∈ Y.chart2 c)
    fun w hw => key w (hG ▸ Submodule.subset_span hw)
  refine ⟨T, mem_chart_log_forms_iff.mpr fun w hw => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul]
  rw [← hG] at hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact hT x hx T le_rfl
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, mul_add]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, map_smul, smul_eq_mul, mul_left_comm]
    exact mul_mem r.2 hx

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
