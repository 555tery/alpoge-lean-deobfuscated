/- Reading edition
Combines finite counts of chart weight shells and excessive row weights with numerical
estimates to establish the auxiliary polynomial construction statement in prime
characteristic.
-/

import P.ExplicitBounds.B.BoundedWittExchangePolynomials
import P.ExplicitBounds.S.ScaledChartRowSubstitution
import P.ExplicitBounds.C.ChartVariableNormalization
import P.ExplicitBounds.W.WeightedWittSubstitutionInvariance
import P.ExplicitBounds.W.WeightedExceptionalMonomialCounts
import P.ExplicitBounds.I.IteratedChartSubstitution
import P.ExplicitBounds.W.WittMonomialAssemblyAndSpecialization
import P.ExplicitBounds.C.CommonKernelOfStagedLinearMaps

noncomputable section

namespace ArithBounds.WeightedMonomials


open WittAuxiliary MvPolynomial

section Estimates3

variable (p : ℕ) [Fact p.Prime] {s : ℕ} (m l c w₀ : ℕ)

private theorem finite_boundary_admissible (y : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | AdmissibleExponent p l y w₀ b ∧ ¬ AdmissibleExponent p l (y - 1) w₀ b}.Finite :=
  (finite_weight_le2 p s m w₀).subset fun _ h => h.1.2.1

private theorem finite_weight_le_chart_gt (e : (Fin s → ℤ) × Fin s) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (Construction6.chartLevelWeight p) b ≤ w₀ ∧
      (l + c + ∑ i, (e.1 i).natAbs) * p ^ m < Finsupp.weight (Construction6.wittBlockWeight p e.2)
          b}.Finite :=
  (finite_weight_le2 p s m w₀).subset fun _ h => h.1

private def chartWindowShellIndices (s : ℕ) : Finset (Σ _ : ℕ, Fin s × Fin m →₀ ℕ) :=
  (Finset.Ioc c (w₀ + l)).sigma fun y => (finite_boundary_admissible p m l w₀ y).toFinset

private def boxSet (s w₀ : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀

private def chartRowExcessIndices (s : ℕ) : Finset (Σ _ : (Fin s → ℤ) × Fin s, Fin s × Fin m →₀ ℕ) :=
  (boxSet s w₀ ×ˢ Finset.univ).sigma fun e => (finite_weight_le_chart_gt p m l c w₀ e).toFinset

variable {m l c w₀}

private theorem mem_boxSet_of_lt {e : Fin s → ℤ} {i₀ : Fin s} {b : Fin s × Fin m →₀ ℕ}
    (hb : Finsupp.weight (Construction6.chartLevelWeight p) b ≤ w₀)
    (h : (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (Construction6.wittBlockWeight p i₀) b) :
    e ∈ boxSet s w₀ := by
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
  have h₁ := (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos m)).trans_lt
    (h.trans_le ((weight_le_weight_of_le (chartWeight_le_totalWeight p i₀) b).trans hb))
  have h₂ := Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega

private theorem sum_chart_window_shell_indices (F : ℕ → ℕ) :
    ∑ x ∈ chartWindowShellIndices p m l c w₀ s, F x.1 = ∑ᶠ (y : ℕ) (_ : c < y),
      {b : Fin s × Fin m →₀ ℕ | AdmissibleExponent p l y w₀ b ∧ ¬ AdmissibleExponent p l (y - 1) w₀ b}.ncard * F y := by
  rw [finsum_cond_eq_sum_of_cond_iff (t := Finset.Ioc c (w₀ + l)), chartWindowShellIndices,
    Finset.sum_sigma]
  · exact Finset.sum_congr rfl fun y _ => by
      rw [Set.ncard_eq_toFinset_card _ (finite_boundary_admissible p m l w₀ y), ← smul_eq_mul,
        ← Finset.sum_const]
  · intro y hy
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hy)
    refine ⟨fun h => Finset.mem_Ioc.2 ⟨h, ?_⟩, fun h => (Finset.mem_Ioc.1 h).1⟩
    by_contra hle
    exact hb' (admissible_mono2 p l (by omega) (admissible_of_weight_le p l hb.2.1))

private theorem sum_chart_row_excess_indices (F : ℕ) : ∑ _x ∈ chartRowExcessIndices p m l c w₀ s, F =
    ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (Construction6.chartLevelWeight
        p) b ≤ w₀ ∧
      (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (Construction6.wittBlockWeight p i₀) b}.ncard *
          F := by
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset (s := boxSet s w₀), chartRowExcessIndices, Finset.sum_sigma,
    Finset.sum_product]
  · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => by
      rw [Set.ncard_eq_toFinset_card _ (finite_weight_le_chart_gt p m l c w₀ (e, i)), Finset.sum_const,
        smul_eq_mul]
  · intro e he
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨b, hb, hb'⟩ := Set.nonempty_of_ncard_ne_zero (left_ne_zero_of_mul hi)
    exact mem_boxSet_of_lt p hb hb'

end Estimates3

section Arithmetic

private theorem sum_bound_le {s g T r c y : ℕ} (hr : r + 1 ≤ s) (hcLe5 : c ≤ y) :
    s * T + r * (25 * g * s * c * T) + 25 * g * s * y * T ≤ s * T + 25 * g * s ^ 2 * y * T := by
  have h₁ : r * (25 * g * s * c * T) ≤ r * (25 * g * s * y * T) := by gcongr
  have h₂ : (r + 1) * (25 * g * s * y * T) ≤ s * (25 * g * s * y * T) := by gcongr
  nlinarith

private theorem linear_bound_succ_le {s g T y : ℕ} (hs : 0 < s) (hg : 0 < g) (hT : 0 < T) (hy : 0 < y) :
    s * T + 25 * g * s ^ 2 * y * T + 1 ≤ 52 * g * s ^ 2 * y * T := by
  have h₁ : 1 ≤ g * s * y := Nat.mul_pos (Nat.mul_pos hg hs) hy
  have h₂ : 1 ≤ s * T := Nat.mul_pos hs hT
  have : s * T ≤ g * s * y * (s * T) := Nat.le_mul_of_pos_left _ h₁
  nlinarith [Nat.mul_pos h₁ h₂]

private theorem linear_bound_le {s g T r c : ℕ} (hr : r ≤ s) (hg : 0 < g) (hc : 0 < c) :
    s * T + r * (25 * g * s * c * T) + s * c * T ≤ 27 * g * s ^ 2 * c * T := by
  have h₁ : s * T ≤ s * c * T := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hc)
  have h₂ : r * (25 * g * s * c * T) ≤ s * (25 * g * s * c * T) := Nat.mul_le_mul_right _ hr
  have h₃ : s * c * T ≤ g * s ^ 2 * c * T := by
    have : s ≤ g * s ^ 2 := (Nat.le_self_pow two_ne_zero s).trans (Nat.le_mul_of_pos_left _ hg)
    gcongr
  nlinarith

end Arithmetic

theorem auxiliary_polynomial_existence (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    Construction6.wittFramePolynomialExists p K := by
  classical
  intro s g H l c' B R _ _ _ Φ 𝒯 hs hg hH hp hc m c
  have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨𝒯.root⟩
  obtain ⟨w₀, hw⟩ := combined_exception_count_bound p s g (Fintype.card B * H) l c' hs hg
    (Nat.mul_pos hB hH) hp (by rwa [← mul_assoc])
  have c0 : 0 < c := by
    refine Nat.mul_pos four_pos (Nat.pos_of_ne_zero fun h => ?_)
    rw [h, pow_zero, Nat.lt_one_iff] at hc
    exact absurd hc (by positivity)
  have hPPowPos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  choose eta2 hLogBound5 hEta9 using
      fun β (h : β ≠ 𝒯.root) => exists_bounded_exchange_polynomials (m := m) (𝒯.exchange β h) hg
  obtain ⟨η, hη⟩ : ∃ η : B → Fin m → Construction6.WittChartPoly R s m, ∀ β h, η β = eta2 β h :=
    ⟨fun β => if h : β = 𝒯.root then 0 else eta2 β h, fun β h => by simp [h]⟩
  have hFiniteExponents : {b : Fin s × Fin m →₀ ℕ | AdmissibleExponent p l c w₀ b}.Finite :=
    (finite_weight_le2 p s m w₀).subset fun _ h => h.2.1
  choose L hL using fun β => exists_linearMap_treeSubstitution 𝒯 η (l * p ^ m) (𝒯.depth β) β
  obtain ⟨E, hE⟩ : ∃ E : B → (hFiniteExponents.toFinset × (Fin s → Fin (p ^ m + 1)) → K) →ₗ[K]
      Construction6.WittChartPoly R s m,
      ∀ β u, E β u = treeSubstitution p K 𝒯 η (l * p ^ m)
        (specializedCombination K hFiniteExponents.toFinset (p ^ m) (𝒯.ξ 𝒯.root) u) (𝒯.depth β) β :=
    ⟨fun β => (L β).restrictScalars K ∘ₗ specializedCombination K hFiniteExponents.toFinset (p ^ m) (𝒯.ξ 𝒯.root),
      fun β u => (hL β _).symm⟩
  obtain ⟨Z, hZSpec⟩ : ∃ Z : B → (Fin s → ℤ) × Fin s → Construction6.WittChartPoly R s m →ₗ[R]
      Construction6.WittChartPoly R s m, ∀ β e Q,
      Z β e Q = Construction6.wittMonomialSubstitution p R m e.1 e.2 (rescale4 p (𝒯.ξ β) (𝒯.compositeMap β) (l * p ^ m) Q) :=
    ⟨fun β e => (Construction6.wittMonomialSubstitution p R m e.1 e.2).toLinearMap ∘ₗ
      LinearMap.mulLeft R (C ((∏ i, 𝒯.compositeMap β i) ^ (l * p ^ m))) ∘ₗ
      (aeval fun v : Fin s × Fin m => (C (𝒯.ξ β v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v :
        Construction6.WittChartPoly R s m)).toLinearMap, fun _ _ _ => rfl⟩
  let supportCondition := fun u β => (∀ b ∈ (E β u).support, AdmissibleExponent p l c w₀ b) ∧
    ∀ b, (E β u).coeff b ∈ Φ.space (s * p ^ m + 𝒯.depth β * (25 * g * s * c * p ^ m))
  have pre : ∀ u β, (∀ β', 𝒯.depth β' < 𝒯.depth β → supportCondition u β') →
      WeightedDegeneration (Construction6.chartLevelWeight p) w₀ (E β
      u) ∧
      (∀ y ≥ c, ∀ b, AdmissibleExponent p l y w₀ b →
        (E β u).coeff b ∈ Φ.space (s * p ^ m + 25 * g * s ^ 2 * y * p ^ m)) ∧
      ∀ b, AdmissibleExponent p l c w₀ b →
        (E β u).coeff b ∈ Φ.space (s * p ^ m + 𝒯.depth β * (25 * g * s * c * p ^ m)) := by
    intro u β ih
    by_cases h : β = 𝒯.root
    · have co := coeff_specializedCombination_mem K Φ hFiniteExponents.toFinset (p ^ m) (fun i => (𝒯.inv 𝒯.root i).2.1) u
      rw [h, hE, treeSubstitution_root]
      exact ⟨fun b hb => (hFiniteExponents.mem_toFinset.1
          (not_not.1 fun hA => mem_support_iff.1 hb ((co b).2 hA))).2.1,
        fun y _ b _ => Φ.mono (Nat.le_add_right _ _) (co b).1,
        fun b _ => Φ.mono (Nat.le_add_right _ _) (co b).1⟩
    · obtain ⟨lt, hi, -⟩ := 𝒯.step β h
      obtain ⟨e₁, e₂⟩ := scaled_row_substitution_bounds Φ (𝒯.pos β) (η β) _
        (mul_inverse_eq_one (𝒯.exchange β h)) (unit_mem_space _ hg) (inverse_mem_space _ hg)
        (by simpa only [hη β h, hi] using hLogBound5 β h) (ih _ lt).1 (ih _ lt).2
      rw [hE, treeSubstitution_depth 𝒯 η _ _ h, ← hE]
      refine ⟨e₁, fun y hy b hb => Φ.mono (sum_bound_le (lt.trans_le (𝒯.depth_le β)) hy)
        (e₂ y hy b hb), fun b hb => Φ.mono ?_ (e₂ c le_rfl b hb)⟩
      rw [add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  have good : ∀ u r β, 𝒯.depth β < r → (∀ β', 𝒯.depth β' < r →
      ∀ x ∈ chartWindowShellIndices p m l c w₀ s, (E β' u).coeff x.2 = 0) → supportCondition u β := by
    intro u r
    induction r with
    | zero => exact fun β h => absurd h (Nat.not_lt_zero _)
    | succ r ih =>
      intro β hβ hEarlier
      obtain ⟨p₁, -, p₃⟩ := pre u β fun β' h => ih β' (by omega) fun β'' h' => hEarlier β'' (by omega)
      have sh : ∀ b ∈ (E β u).support, AdmissibleExponent p l c w₀ b := fun b hb => by
        by_contra hn
        obtain ⟨y, y₁, y₂, y₃⟩ := exists_minimal_admissible p l (p₁ b hb) hn
        exact mem_support_iff.1 hb (hEarlier β hβ ⟨y, b⟩
          (Finset.mem_sigma.2 ⟨Finset.mem_Ioc.2 ⟨y₁, y₂⟩, (Set.Finite.mem_toFinset _).2 y₃⟩))
      refine ⟨sh, fun b => ?_⟩
      by_cases hb : b ∈ (E β u).support
      · exact p₃ b (sh b hb)
      · rw [notMem_support_iff.1 hb]
        exact zero_mem _
  have twist := fun u β (h : supportCondition u β) =>
    normalize_chart_variables_spec Φ (𝒯.ξ β) (𝒯.compositeMap β) (E β u) (𝒯.inv β) h.1 h.2
  have small : ∀ u β, supportCondition u β → ∀ b, (rescale4 p (𝒯.ξ β) (𝒯.compositeMap β) (l * p ^ m) (E β u)).coeff b ∈
      Φ.space (27 * g * s ^ 2 * c * p ^ m) := fun u β h b =>
    Φ.mono (linear_bound_le (𝒯.depth_le β) hg c0) ((twist u β h).2.1 b)
  obtain ⟨u, u0, hu⟩ := exists_nonzero_staged_common_kernel (R := R)
    (ι := B × (chartWindowShellIndices p m l c w₀ s ⊕ chartRowExcessIndices p m l c w₀ s))
    (fun n => n.2.elim (fun _ => 𝒯.depth n.1) fun _ => s + 1)
    (fun n => n.2.elim (fun x => (lcoeff R x.1.2).restrictScalars K ∘ₗ E n.1)
      fun x => (lcoeff R x.1.2 ∘ₗ Z n.1 x.1.1).restrictScalars K ∘ₗ E n.1)
    (fun n => Φ.space (n.2.elim (fun x => s * p ^ m + 25 * g * s ^ 2 * x.1.1 * p ^ m)
      fun _ => 27 * g * s ^ 2 * c * p ^ m))
    (fun n => (Φ.finite _).1)
    (by
      rintro ⟨β, x | x⟩ u hEarlier
      · obtain ⟨x₁, x₂⟩ := Finset.mem_sigma.1 x.2
        exact (pre u β fun β' h => good u _ β' h fun β'' h' x hx =>
          hEarlier (β'', .inl ⟨x, hx⟩) h').2.1 _
          (Finset.mem_Ioc.1 x₁).1.le _ ((Set.Finite.mem_toFinset _).1 x₂).1
      · have := (witt_substitution_preservation p K s m R x.1.1.1 x.1.1.2 _).2.1 _
          (small u β (good u (s + 1) β (Nat.lt_succ_of_le (𝒯.depth_le β))
            fun β'' h' x hx => hEarlier (β'', .inl ⟨x, hx⟩) h')) x.1.2
        rwa [← hZSpec] at this)
    (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Set.ncard_eq_toFinset_card _ hFiniteExponents]
      refine lt_of_le_of_lt ?_ hw
      rw [← sum_chart_window_shell_indices p fun y => (52 * g * s ^ 2 * y * p ^ m) ^ s,
        ← sum_chart_row_excess_indices p, Fintype.sum_prod_type, mul_assoc (Fintype.card B)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => ?_).trans_eq (smul_eq_mul _ _)
      rw [Fintype.sum_sum_type, mul_add H, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_coe_sort (chartWindowShellIndices p _ l _ w₀ s),
        ← Finset.sum_coe_sort (chartRowExcessIndices p _ l _ w₀ s)]
      refine Nat.add_le_add (Finset.sum_le_sum fun x _ => (Φ.finite _).2.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
        (Finset.sum_le_sum fun x _ => (Φ.finite _).2.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))
      · exact linear_bound_succ_le hs hg hPPowPos (c0.trans (Finset.mem_Ioc.1 (Finset.mem_sigma.1 x.2).1).1)
      · have : 0 < g * s ^ 2 * c * p ^ m := by positivity
        change 27 * g * s ^ 2 * c * p ^ m + 1 ≤ 52 * g * s ^ 2 * c * p ^ m
        linarith)
  have all : ∀ β, supportCondition u β := fun β =>
    good u (s + 1) β (Nat.lt_succ_of_le (𝒯.depth_le β)) fun β' _ x hx => hu (β', .inl ⟨x, hx⟩)
  obtain ⟨⟨a, -⟩, -⟩ := Function.ne_iff.1 u0
  have hw₀ := le_of_admissible p l (hFiniteExponents.mem_toFinset.1 a.2)
  refine ⟨monomialCombination K _ _ u, fun β => rescale4 p (𝒯.ξ β) (𝒯.compositeMap β) (l * p ^ m) (E β u),
    monomialCombination_ne_zero K _ _ u0, monomialCombination_mem_weightAtMost K p (fun b hb i => ?_) u,
    fun β => ⟨small u β (all β), fun b hb => ((twist u β (all β)).1 b hb).trans hw₀,
      fun e i₀ b hb => ?_⟩, fun A _ _ z β => ?_⟩
  · have h := (abs_le.1 ((hFiniteExponents.mem_toFinset.1 hb).1 i)).2
    have : ((Finsupp.weight (Construction6.wittBlockWeight p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) :=
        by
      push_cast
      linarith
    exact_mod_cast this
  · by_contra hlt
    have h₁ := (witt_substitution_preservation p K s m R e i₀ _).1 _ (twist u β (all β)).1 b hb
    have h₂ := hu (β, .inr ⟨⟨(e, i₀), b⟩, Finset.mem_sigma.2 ⟨Finset.mem_product.2
      ⟨mem_boxSet_of_lt p h₁ (not_le.1 hlt), Finset.mem_univ _⟩,
        (Set.Finite.mem_toFinset _).2 ⟨h₁, not_le.1 hlt⟩⟩⟩)
    exact mem_support_iff.1 hb ((congrArg (·.coeff b) (hZSpec β (e, i₀) (E β u))).symm.trans h₂)
  · rw [ev_monomialCombination K p _ _ (𝒯.ξ 𝒯.root) z.f _ (z.coeff_zero 𝒯.root),
      eval_iterate_chart_substitution 𝒯 η (l * p ^ m)
        (fun β h => by rw [hη β h]; exact hEta9 β h) _ A z β, ← hE,
      (twist u β (all β)).2.2 A z.f.toRingHom, map_mul, mul_pow, mul_assoc]
    rfl

end ArithBounds.WeightedMonomials
