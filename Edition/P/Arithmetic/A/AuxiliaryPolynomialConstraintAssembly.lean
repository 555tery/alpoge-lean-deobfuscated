/- Reading edition
Converts weighted boundary and excess conditions into finite constraint sums and combines
counting, substitution and common kernel hypotheses to derive the auxiliary polynomial
assertion.
-/

module
public import P.Arithmetic.C.ChartTreeAndWittPolynomialHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials HeightEstimates2

namespace IsShiftInvariant
variable (p : ℕ) [Fact p.Prime] {s : ℕ} (m l c w₀ : ℕ)

theorem finite_chart_window_shell (y : ℕ) : {b : Fin s × Fin m →₀ ℕ | InChartWeightWindow p l y w₀ b ∧ ¬ InChartWeightWindow p l (y - 1) w₀ b}.Finite :=
  (finite_weight_le_of_pos s m w₀).subset fun _ h => h.1.2.1

theorem finite_chart_row_excess (e : (Fin s → ℤ) × Fin s) : {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧
    (l + c + ∑ i, (e.1 i).natAbs) * p ^ m < Finsupp.weight (rowPrimePowerWeight p e.2) b}.Finite :=
  (finite_weight_le_of_pos s m w₀).subset fun _ h => h.1

def windowShellFinset (s : ℕ) : Finset (Σ _ : ℕ, Fin s × Fin m →₀ ℕ) :=
  (Finset.Ioc c (w₀ + l)).sigma fun y => (finite_chart_window_shell p m l w₀ y).toFinset

def box (s w₀ : ℕ) : Finset (Fin s → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀

def rowExcessFinset (s : ℕ) : Finset (Σ _ : (Fin s → ℤ) × Fin s, Fin s × Fin m →₀ ℕ) :=
  (box s w₀ ×ˢ Finset.univ).sigma fun e => (finite_chart_row_excess p m l c w₀ e).toFinset

variable {m l c w₀}

theorem mem_box_of_weight_lt {e : Fin s → ℤ} {i₀ : Fin s} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (chartVariableWeight p) b ≤ w₀)
    (h : (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (rowPrimePowerWeight p i₀) b) : e ∈ box s w₀ := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h₁ := (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos m)).trans_lt
    (h.trans_le ((weight_mono2 (chart_row_weight_le_total i₀) b).trans hb))
  have h₂ := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem sum_window_shells_eq_finsum (F : ℕ → ℕ) : ∑ x ∈ windowShellFinset p m l c w₀ s, F x.1 =
    ∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | InChartWeightWindow p l y w₀ b ∧ ¬ InChartWeightWindow p l (y - 1) w₀ b}.ncard * F y := by
  rw [finsum_cond_eq_sum_of_cond_iff (t := Finset.Ioc c (w₀ + l)), windowShellFinset, Finset.sum_sigma]
  · exact Finset.sum_congr rfl fun y _ => by
      rw [Set.ncard_eq_toFinset_card _ (finite_chart_window_shell p m l w₀ y), ← smul_eq_mul, ← Finset.sum_const]
  · intro y hy
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hy)
    refine ⟨fun h => Finset.mem_Ioc.2 ⟨h, ?_⟩, fun h => (Finset.mem_Ioc.1 h).1⟩
    by_contra hle
    exact hb' (minimalWeight_mono p l (by omega) (minimal_weight_add_bound p l hb.2.1))

theorem sum_row_excess_eq_finsum (F : ℕ) : ∑ _x ∈ rowExcessFinset p m l c w₀ s, F =
    ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ w₀ ∧
      (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (rowPrimePowerWeight p i₀) b}.ncard * F := by
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := box s w₀), rowExcessFinset, Finset.sum_sigma, Finset.sum_product]
  · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
      rw [Set.ncard_eq_toFinset_card _ (finite_chart_row_excess p m l c w₀ (e, i)), Finset.sum_const, smul_eq_mul]
  · intro e he
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hi)
    exact mem_box_of_weight_lt p hb hb'

end IsShiftInvariant
open IsShiftInvariant

theorem auxiliary_polynomials_of_inputs : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], AuxiliaryPolynomialsReduction p K := by
  classical
  intro p _ K _ _ hInput pair_estimates hLog hDiscrAux hCount hCountAux hComp s g H l c' B R _ _ _ Φ 𝒯 hs hg hH hp hc m c
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨𝒯.root⟩
  obtain ⟨w₀, hw⟩ := hCount s g (Fintype.card B * H) l c' hs hg (Nat.mul_pos hB hH) hp (by rwa [← mul_assoc])
  have c0 : 0 < c := by
    refine Nat.mul_pos four_pos (Nat.pos_of_ne_zero fun h => ?_)
    rw [h, pow_zero, Nat.lt_one_iff] at hc
    exact absurd hc (by positivity)
  have hPPowPos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  choose chosenLift2 hLogBound5 hLiftSpec18 using fun β h => hInput s g H m R Φ _ _ (𝒯.E β h) hg
  obtain ⟨η, hη⟩ : ∃ η : B → Fin m → ChartPolynomial R s m, ∀ β h, η β = chosenLift2 β h :=
    ⟨fun β => if h : β = 𝒯.root then 0 else chosenLift2 β h, fun β h => dif_neg h⟩
  have hFiniteIndices : {b : Fin s × Fin m →₀ ℕ | InChartWeightWindow p l c w₀ b}.Finite := (finite_weight_le_of_pos s m w₀).subset fun _ h => h.2.1
  choose L hL using fun β => exists_linear_extension 𝒯 η (l * p ^ m) (𝒯.rk β) β
  obtain ⟨E, hE⟩ : ∃ E : B → (hFiniteIndices.toFinset × (Fin s → Fin (p ^ m + 1)) → K) →ₗ[K] ChartPolynomial R s m, ∀ β u, E β u =
      iterateChartSubstitution p K 𝒯 η (l * p ^ m) (truncWittPolynomial K hFiniteIndices.toFinset (p ^ m) (𝒯.ξ 𝒯.root) u) (𝒯.rk β) β :=
    ⟨fun β => (L β).restrictScalars K ∘ₗ truncWittPolynomial K hFiniteIndices.toFinset (p ^ m) (𝒯.ξ 𝒯.root), fun β u => (hL β _).symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : B → (Fin s → ℤ) × Fin s → ChartPolynomial R s m →ₗ[R] ChartPolynomial R s m, ∀ β e Q,
      Z β e Q = wittPowerSubstitution p R m e.1 e.2 (normalizeChartVariables p (𝒯.ξ β) (𝒯.compositeMap β) (l * p ^ m) Q) :=
    ⟨fun β e => (wittPowerSubstitution p R m e.1 e.2).toLinearMap ∘ₗ LinearMap.mulLeft R (C ((∏ i, 𝒯.compositeMap β i) ^ (l * p ^ m))) ∘ₗ
      (aeval fun v : Fin s × Fin m => (C (𝒯.ξ β v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v : ChartPolynomial R s m)).toLinearMap, fun _ _ _ => rfl⟩
  let supportCondition := fun u β => (∀ b ∈ (E β u).support, InChartWeightWindow p l c w₀ b) ∧
    ∀ b, (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m))
  have pre : ∀ u β, (∀ β', 𝒯.rk β' < 𝒯.rk β → supportCondition u β') → WeightedDegeneration (chartVariableWeight p) w₀ (E β u) ∧
      (∀ y ≥ c, ∀ b, InChartWeightWindow p l y w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 25 * g * s ^ 2 * y * p ^ m)) ∧
      ∀ b, InChartWeightWindow p l c w₀ b → (E β u).coeff b ∈ Φ.F (s * p ^ m + 𝒯.rk β * (25 * g * s * c * p ^ m)) := by
    intro u β ih
    by_cases h : β = 𝒯.root
    · have co := space_prod_mem K Φ hFiniteIndices.toFinset (p ^ m) (fun i => (𝒯.inv 𝒯.root i).2.1) u
      rw [h, hE, stage_polynomial_root]
      exact ⟨fun b hb => (hFiniteIndices.mem_toFinset.1 (not_not.1 fun hA => mem_support_iff.1 hb ((co b).2 hA))).2.1,
        fun y _ b _ => Φ.mono (Nat.le_add_right _ _) (co b).1, fun b _ => Φ.mono (Nat.le_add_right _ _) (co b).1⟩
    · obtain ⟨lt, hi, -⟩ := 𝒯.step β h
      obtain ⟨e1, e2⟩ := pair_estimates s H m g l c w₀ _ R Φ (𝒯.pos β) _ _ (η β) _ (unit_mul_inv Φ (𝒯.E β h))
        (exchange_value_mem_space Φ _ hg) (exchange_coeff_mem_space Φ _ hg) (by simpa only [hη β h, hi] using hLogBound5 β h) (ih _ lt).1 (ih _ lt).2
      rw [hE, tree_poly_at_depth 𝒯 η _ _ h, ← hE]
      refine ⟨e1, fun y hy b hb => Φ.mono (depth_degree_bound (lt.trans_le (𝒯.rank_le_s β)) hy) (e2 y hy b hb),
        fun b hb => Φ.mono ?_ (e2 c le_rfl b hb)⟩
      rw [add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  have good : ∀ u r β, 𝒯.rk β < r → (∀ β', 𝒯.rk β' < r → ∀ x ∈ windowShellFinset p m l c w₀ s, (E β' u).coeff x.2 = 0) → supportCondition u β := by
    intro u r
    induction r with
    | zero => exact fun β h => absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro β hβ hEarlier
      obtain ⟨p1, -, hPreAux⟩ := pre u β fun β' h => ih β' (by omega) fun β'' h' => hEarlier β'' (by omega)
      have sh : ∀ b ∈ (E β u).support, InChartWeightWindow p l c w₀ b := fun b hb => by
        by_contra hn
        obtain ⟨y, hOneLeY, y2, hCubeAux⟩ := exists_window_entry p l (p1 b hb) hn
        exact mem_support_iff.1 hb (hEarlier β hβ ⟨y, b⟩
          (Finset.mem_sigma.2 ⟨Finset.mem_Ioc.2 ⟨hOneLeY, y2⟩, (Set.Finite.mem_toFinset _).2 hCubeAux⟩))
      refine ⟨sh, fun b => ?_⟩
      by_cases hb : b ∈ (E β u).support
      · exact hPreAux b (sh b hb)
      · rw [notMem_support_iff.1 hb]
        exact zero_mem _
  have twist := fun u β (h : supportCondition u β) => hLog s H m l c w₀ _ R Φ (𝒯.ξ β) (𝒯.compositeMap β) _ (𝒯.inv β) h.1 h.2
  have small : ∀ u β, supportCondition u β → ∀ b, (normalizeChartVariables p (𝒯.ξ β) (𝒯.compositeMap β) (l * p ^ m) (E β u)).coeff b ∈
      Φ.F (27 * g * s ^ 2 * c * p ^ m) := fun u β h b =>
    Φ.mono (depth_bound_mono (𝒯.rank_le_s β) hs hg c0) ((twist u β h).2.1 b)
  obtain ⟨u, u0, hu⟩ := hCountAux _ R (B × (windowShellFinset p m l c w₀ s ⊕ rowExcessFinset p m l c w₀ s))
    (fun n => n.2.elim (fun _ => 𝒯.rk n.1) fun _ => s + 1)
    (fun n => n.2.elim (fun x => (lcoeff R x.1.2).restrictScalars K ∘ₗ E n.1)
      fun x => (lcoeff R x.1.2 ∘ₗ Z n.1 x.1.1).restrictScalars K ∘ₗ E n.1)
    (fun n => Φ.F (n.2.elim (fun x => s * p ^ m + 25 * g * s ^ 2 * x.1.1 * p ^ m) fun _ => 27 * g * s ^ 2 * c * p ^ m))
    (fun n => (Φ.fin _).1)
    (by
      rintro ⟨β, x | x⟩ u hEarlier
      · obtain ⟨x1, hFiberMem⟩ := Finset.mem_sigma.1 x.2
        exact (pre u β fun β' h => good u _ β' h fun β'' h' x hx => hEarlier (β'', .inl ⟨x, hx⟩) h').2.1 _
          (Finset.mem_Ioc.1 x1).1.le _ ((Set.Finite.mem_toFinset _).1 hFiberMem).1
      · have := (hDiscrAux s m R x.1.1.1 x.1.1.2 _).2.1 _ (small u β (good u (s + 1) β (Nat.lt_succ_of_le (𝒯.rank_le_s β))
          fun β'' h' x hx => hEarlier (β'', .inl ⟨x, hx⟩) h')) x.1.2
        rwa [← hZ] at this)
    (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ hFiniteIndices]
      refine lt_of_le_of_lt ?_ hw
      rw [← sum_window_shells_eq_finsum p fun y => (52 * g * s ^ 2 * y * p ^ m) ^ s, ← sum_row_excess_eq_finsum p, Fintype.sum_prod_type,
        mul_assoc (Fintype.card B)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [Fintype.sum_sum_type, mul_add H, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort (windowShellFinset p _ l _ w₀ s),
        ← Finset.sum_coe_sort (rowExcessFinset p _ l _ w₀ s)]
      refine Nat.add_le_add (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
        (Finset.sum_le_sum fun x _ => (Φ.fin _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      · exact positive_parameter_bound hs hg hPPowPos (c0.trans (Finset.mem_Ioc.1 (Finset.mem_sigma.1 x.2).1).1)
      · have : 0 < g * s ^ 2 * c * p ^ m := by positivity
        change 27 * g * s ^ 2 * c * p ^ m + 1 ≤ 52 * g * s ^ 2 * c * p ^ m
        linarith)
  have all : ∀ β, supportCondition u β := fun β =>
    good u (s + 1) β (Nat.lt_succ_of_le (𝒯.rank_le_s β)) fun β' _ x hx => hu (β', .inl ⟨x, hx⟩)
  obtain ⟨⟨a, -⟩, -⟩ := Function.ne_iff.1 u0
  have hw₀ := initial_weight_le p l (hFiniteIndices.mem_toFinset.1 a.2)
  refine ⟨wittMonomialLinearMap K _ _ u, fun β => normalizeChartVariables p (𝒯.ξ β) (𝒯.compositeMap β) (l * p ^ m) (E β u), auxiliary_polynomial_ne_zero K _ _ u0,
    frobenius_support_bound K p (fun b hb i => ?_) u,
    fun β => ⟨small u β (all β), fun b hb => ((twist u β (all β)).1 b hb).trans hw₀, fun e i₀ b hb => ?_⟩, fun A _ _ z β => ?_⟩
  · have h := (abs_le.1 ((hFiniteIndices.mem_toFinset.1 hb).1 i)).2
    have : ((Finsupp.weight (rowPrimePowerWeight p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  · by_contra hlt
    have h₁ := (hDiscrAux s m R e i₀ _).1 _ (twist u β (all β)).1 b hb
    have h₂ := hu (β, .inr ⟨⟨(e, i₀), b⟩, Finset.mem_sigma.2 ⟨Finset.mem_product.2
      ⟨mem_box_of_weight_lt p h₁ (not_le.1 hlt), Finset.mem_univ _⟩, (Set.Finite.mem_toFinset _).2 ⟨h₁, not_le.1 hlt⟩⟩⟩)
    exact mem_support_iff.1 hb ((congrArg (·.coeff b) (hZ β (e, i₀) (E β u))).symm.trans h₂)
  · rw [witt_eval_coeff_zero K p _ _ (𝒯.ξ 𝒯.root) z.f _ (z.level2 𝒯.root),
      hComp s g H m (l * p ^ m) B R Φ 𝒯 η (fun β h => by rw [hη β h]; exact hLiftSpec18 β h) _ A z β, ← hE,
      (twist u β (all β)).2.2 A z.f.toRingHom, map_mul, mul_pow, mul_assoc]
    rfl

end ArithmeticCore.UniformSelection.AuxVar
