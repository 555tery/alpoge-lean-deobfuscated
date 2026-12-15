/- Reading edition
Combines place-wise norm estimates for generating sections and a partition of unity with
the product formula to bound the difference between an ample local height and the
logarithmic height of section values.
-/

module
public import P.Arithmetic.W.WeilFunctionReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry CategoryTheory NumberField Module TopologicalSpace ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 Variety2

namespace AmpleHeightComparisonReduction

private theorem exceptional_mono {e e' : ℕ} {ι F : Type} [CommRing F] {t : ι → F} (h : Exceptional2 e t)
    (he : e ≤ e') : Exceptional2 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem setOf_bounded_finite3 (n e : ℕ) : {H : MvPolynomial (Fin n) ℤ | Bounded2 e H}.Finite := by
  classical
  let S : Finset (Fin n →₀ ℕ) := (Finset.univ : Finset (Fin n → Fin (e + 1))).image
    fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have hS : ∀ H : MvPolynomial (Fin n) ℤ, Bounded2 e H → ∀ m ∈ H.support, m ∈ S := by
    intro H hH m hm
    refine Finset.mem_image.2 ⟨fun i => ⟨m i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact ((MvPolynomial.le_degreeOf_of_mem_support i hm).trans
        (MvPolynomial.degreeOf_le_totalDegree H i)).trans hH.1
    · ext i
      simp
  have hc : ∀ H : MvPolynomial (Fin n) ℤ, Bounded2 e H → ∀ m, |H.coeff m| ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · have h1 : (H.coeff m).natAbs ≤ 2 ^ e :=
        (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hH.2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [MvPolynomial.notMem_support_iff.1 hm, abs_zero]
      positivity
  let φ : MvPolynomial (Fin n) ℤ → S → ℤ := fun H m => H.coeff m
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : S => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩
    exact Set.mem_univ_pi.2 fun m => abs_le.1 (hc H hH m)
  · intro H hH H' hHReal h
    ext m
    by_cases hm : m ∈ S
    · exact congrFun h ⟨m, hm⟩
    · rw [MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H hH m h'),
        MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H' hHReal m h')]

private theorem atlas_exists_size (hHeightSum : DualBasisAndAlgebraicRelations) {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ}
    (𝒜 : V.Atlas2 q s) : ∃ g, 𝒜.Size2 g := by
  choose e he using fun i j => (hHeightSum k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
  refine ⟨q + s + ∑ i, ∑ j, e i j, by omega, fun i j => exceptional_mono (he i j) ?_⟩
  calc e i j ≤ ∑ j, e i j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, e i j :=
      Finset.single_le_sum (f := fun i => ∑ j, e i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ _ := by omega

private theorem exists_closed_bounded_polys_units (hFamilyAux4 : GenericProperClosedFacts) {k : Type} [Field k] [NumberField k] (V : Variety2 k)
    {n : ℕ} (τ : Fin n → V.K) (hτ : AlgebraicIndependent ℚ τ) (e : ℕ) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ x ∉ Z, ∀ H : MvPolynomial (Fin n) ℤ, H ≠ 0 → Bounded2 e H → IsUnitAt2 x (MvPolynomial.aeval τ H) := by
  obtain ⟨Z, hDataZ, h⟩ := (hFamilyAux4 k V).1 ((fun H => MvPolynomial.aeval τ H) '' {H | H ≠ 0 ∧ Bounded2 e H})
    (((setOf_bounded_finite3 n e).subset fun H hH => hH.2).image _) (by
      rintro ⟨H, ⟨hH, -⟩, h0⟩
      apply hH
      have h1 : MvPolynomial.aeval τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
        rw [MvPolynomial.aeval_map_algebraMap]
        exact h0
      exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
        ((hτ.eq_zero_of_aeval_eq_zero _ h1).trans (map_zero _).symm))
  exact ⟨Z, hDataZ, fun x hx H hH he => h x hx _ ⟨H, ⟨hH, he⟩, rfl⟩⟩

private theorem exists_regular_coeffs_sum_mul_eq_one {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {ι : Type} [Fintype ι] (g : ι → X.functionField) (hg : ∀ j, ∀ x ∈ U, IsRegularAt2 x (g j))
    (hu : ∀ x ∈ U, ∃ j, g j ≠ 0 ∧ IsRegularAt2 x (g j)⁻¹) :
    ∃ c : ι → X.functionField, (∀ j, ∀ x ∈ U, IsRegularAt2 x (c j)) ∧ ∑ j, c j * g j = 1 := by
  choose s hs using fun j => (mem_range_germ_to_function_field_iff hU (g j)).2 (hg j)
  by_cases hI : Ideal.span (Set.range s) = ⊤
  · have h1 : (1 : Γ(X, U)) ∈ Ideal.span (Set.range s) := hI ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    refine ⟨fun j => X.germToFunctionField U (c j),
      fun j => (mem_range_germ_to_function_field_iff hU _).1 ⟨c j, rfl⟩, ?_⟩
    have h2 := congrArg (X.germToFunctionField U) hc
    simpa [map_sum, map_mul, hs] using h2
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨j, hj0, hj⟩ := hu _ (from_spec_mem hU ⟨m, hm.isPrime⟩)
    obtain ⟨a, ha, b, hb⟩ := (is_regular_at_from_spec_iff hU ⟨m, hm.isPrime⟩ _).1 hj
    exfalso
    apply ha
    have hab : a = b * s j := by
      apply Scheme.germToFunctionField_injective X U
      rw [map_mul, hb, hs j, inv_mul_cancel_right₀ hj0]
    rw [hab]
    exact m.mul_mem_left _ (hIm (Ideal.subset_span ⟨j, rfl⟩))

section Values
variable {k : Type} [Field k] {V : Variety2 k} {F : Type} [Field F] [Algebra k F] (P : V.RationalPoint2 F)

private theorem isRegularAt_aeval_and_value_aeval {ι : Type} (y : ι → V.K) (hy : ∀ i, IsRegularAt2 P.pt (y i))
    (H : MvPolynomial ι ℤ) : IsRegularAt2 P.pt (MvPolynomial.aeval y H) ∧
      P.value2 (MvPolynomial.aeval y H) = MvPolynomial.aeval (P.value2 ∘ y) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : (MvPolynomial.aeval y (MvPolynomial.C a) : V.K) = algebraMap k V.K (a : k) := by simp
    refine ⟨h ▸ isRegularAt_algebraMap _ _, ?_⟩
    rw [h, P.value_algebraMap]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.value_add5 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(localRing2 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.value_mul7 hp.1 (hy i), hp.2]
    exact ⟨(localRing2 P.pt).mul_mem hp.1 (hy i), rfl⟩

private theorem value_one : P.value2 1 = 1 := by
  have h := P.value_algebraMap 1
  rwa [map_one, map_one] at h

private theorem value_sum2 {ι : Type} (s : Finset ι) (f : ι → V.K) (hf : ∀ j, IsRegularAt2 P.pt (f j)) :
    IsRegularAt2 P.pt (∑ j ∈ s, f j) ∧ P.value2 (∑ j ∈ s, f j) = ∑ j ∈ s, P.value2 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := P.value_algebraMap 0
    rw [map_zero, map_zero] at h
    exact ⟨(localRing2 P.pt).zero_mem, by simpa using h⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, P.value_add5 (hf j) ih.1, ih.2]
    exact ⟨(localRing2 P.pt).add_mem (hf j) ih.1, rfl⟩

end Values

section Norms
variable (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F]
include hPL

private theorem norm_one2 (w : IndexSet F) : w.norm 1 = 1 := by
  have h := (hPL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
  have h1 := h.1
  rw [mul_one] at h1
  exact mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)

private theorem norm_zero3 (w : IndexSet F) : w.norm 0 = 0 := ((hPL F).1 w 0 0).2.2.2.1.2 rfl

private theorem norm_sum_le_bound_pow_card (w : IndexSet F) {ι : Type} (s : Finset ι) (z : ι → F) (T : ℝ)
    (hz : ∀ j ∈ s, w.norm (z j) ≤ T) (hT : 0 ≤ T) : w.norm (∑ j ∈ s, z j) ≤ w.bound 2 ^ s.card * T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [norm_zero3 hPL w] using hT
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    have hb : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 2).1
    have h1 := ((hPL F).1 w (z j) (∑ i ∈ s, z i)).2.2.2.2
    have ih' := ih fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have hMapZ := hz j (Finset.mem_insert_self j s)
    have hp : 1 ≤ w.bound 2 ^ s.card := one_le_pow₀ hb
    calc _ ≤ w.bound 2 * max (w.norm (z j)) (w.norm (∑ i ∈ s, z i)) := h1
      _ ≤ w.bound 2 * (w.bound 2 ^ s.card * T) := by
        gcongr
        exact max_le (hMapZ.trans (le_mul_of_one_le_left hT hp)) ih'
      _ = _ := by ring

private theorem bound_one (w : IndexSet F) : w.bound 1 = 1 := by
  have h := ((hPL F).2.1 w 1 1)
  rw [mul_one] at h
  have h0 : w.bound 1 ≠ 0 := by linarith [h.1]
  exact mul_right_cancel₀ h0 (h.2.1.symm.trans (one_mul _).symm)

private theorem bound_pow (w : IndexSet F) (N : ℕ+) (m : ℕ) : w.bound (N ^ m) = w.bound N ^ m := by
  induction m with
  | zero => simpa using bound_one hPL w
  | succ m ih => rw [pow_succ, ((hPL F).2.1 w _ _).2.1, ih, pow_succ]

private theorem bound_le_bound_of_dvd2 (w : IndexSet F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, rfl⟩ := h
  rw [((hPL F).2.1 w N c).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hPL F).2.1 w N c).1) ((hPL F).2.1 w c N).1

end Norms

private theorem abs_log_sub_le_of_bounds {L y S β β₂ : ℝ} {M : ℕ} (hy : 0 < y) (hβ : 1 ≤ β) (hBetaTwo : 1 ≤ β₂)
    (hl : |L + Real.log y| ≤ Real.log β) (hInd2 : S * y ≤ β) (affine_height_le_projection_add_const : 1 ≤ β₂ ^ M * (β * (S * y))) :
    0 < S ∧ |L - Real.log S| ≤ Real.log (β₂ ^ M * β ^ 3) := by
  have hOneLeBetaPow : 1 ≤ β₂ ^ M := one_le_pow₀ hBetaTwo
  have hSum7 : 0 < S * y := by
    by_contra h
    push_neg at h
    have : β₂ ^ M * (β * (S * y)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (by linarith) h)
    linarith
  have hS : 0 < S := pos_of_mul_pos_left hSum7 hy.le
  refine ⟨hS, ?_⟩
  have hlog : Real.log S = Real.log (S * y) - Real.log y := by
    rw [Real.log_mul hS.ne' hy.ne']
    ring
  have hu : Real.log (S * y) ≤ Real.log β := Real.log_le_log hSum7 hInd2
  have hd : 0 < β₂ ^ M * β := by positivity
  have hl' : 0 ≤ Real.log (β₂ ^ M * β) + Real.log (S * y) := by
    rw [← Real.log_mul hd.ne' hSum7.ne']
    exact Real.log_nonneg (by rw [mul_assoc]; exact affine_height_le_projection_add_const)
  have hBetaLog : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hMAux4 : 0 ≤ (M : ℝ) * Real.log β₂ := mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg hBetaTwo)
  have e1 : Real.log (β₂ ^ M * β ^ 3) = M * Real.log β₂ + 3 * Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (β₂ ^ M * β) = M * Real.log β₂ + Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [e2] at hl'
  rw [e1, hlog]
  rw [abs_le] at hl ⊢
  constructor <;> linarith [hl.1, hl.2]

private theorem exists_isMaximizingPair {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ} (𝒜 : V.Atlas2 q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F)
    (hP : ∀ i, P.pt ∈ (𝒜.U i).1) : ∃ i, 𝒜.IsMaximizingPair P w i := by
  let m : Fin (q + 1) → ℝ := fun i => max 1 (⨆ j, w.norm (P.value2 (𝒜.t i j)))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB hB' j => ?_⟩
  have h1 : m i' ≤ B := max_le hB (Real.iSup_le hB' (zero_le_one.trans hB))
  exact (le_ciSup (f := fun j => w.norm (P.value2 (𝒜.t i j))) (Set.finite_range _).bddAbove j).trans
    ((le_max_right _ _).trans ((hi i' (Finset.mem_univ _)).trans h1))

private theorem local_weil_vs_log_sup_norm (hPL : ProductFormulaProperties) {k : Type} [Field k] {V : Variety2 k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (l : V.LocalHeight2) {M : ℕ} (σ : Fin M → V.K) (P : V.RationalPoint2 F) (w : IndexSet F)
    (a : V.K) (c : Fin M → V.K) (levelPowerOperator : ℕ+) (hσ : ∀ j, IsRegularAt2 P.pt (σ j)) (ha : IsUnitAt2 P.pt a)
    (hc : ∀ j, IsRegularAt2 P.pt (c j)) (hsum : ∑ j, c j * (σ j * a) = 1)
    (hl : |l F P w + Real.log (w.norm (P.value2 a))| ≤ Real.log (w.bound levelPowerOperator))
    (hInd2 : ∀ j, w.norm (P.value2 (σ j * a)) ≤ w.bound levelPowerOperator) (hcb : ∀ j, w.norm (P.value2 (c j)) ≤ w.bound levelPowerOperator) :
    0 < ⨆ j, w.norm (P.value2 (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.value2 (σ j)))| ≤ Real.log (w.bound (2 ^ M * levelPowerOperator ^ 3)) := by
  have additionLawsExistIff := (hPL F).1 w
  have hβ : 1 ≤ w.bound levelPowerOperator := ((hPL F).2.1 w levelPowerOperator 1).1
  have hBetaTwo : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 1).1
  have hy0 : P.value2 a ≠ 0 := P.value_ne_zero_iff_isUnitAt.2 ha
  have hy : 0 < w.norm (P.value2 a) :=
    lt_of_le_of_ne (additionLawsExistIff (P.value2 a) 0).2.2.1 (fun h => hy0 ((additionLawsExistIff (P.value2 a) 0).2.2.2.1.1 h.symm))
  have hnorm : ∀ j, w.norm (P.value2 (σ j * a)) = w.norm (P.value2 (σ j)) * w.norm (P.value2 a) := fun j => by
    rw [P.value_mul7 (hσ j) ha.2.1, (additionLawsExistIff _ _).1]
  have hTermLeSup : ∀ j, w.norm (P.value2 (σ j)) ≤ ⨆ j, w.norm (P.value2 (σ j)) :=
    fun j => le_ciSup (f := fun j => w.norm (P.value2 (σ j))) (Set.finite_range _).bddAbove j
  have hS0 : 0 ≤ ⨆ j, w.norm (P.value2 (σ j)) := Real.iSup_nonneg fun j => (additionLawsExistIff _ 0).2.2.1
  have hFix2 : (⨆ j, w.norm (P.value2 (σ j))) * w.norm (P.value2 a) ≤ w.bound levelPowerOperator :=
    (le_div_iff₀ hy).1 (Real.iSup_le (fun j => (le_div_iff₀ hy).2 (hnorm j ▸ hInd2 j))
      (div_nonneg (zero_le_one.trans hβ) hy.le))
  have affine_height_le_projection_add_const : 1 ≤ w.bound 2 ^ M * (w.bound levelPowerOperator * ((⨆ j, w.norm (P.value2 (σ j))) * w.norm (P.value2 a))) := by
    have hreg : ∀ j, IsRegularAt2 P.pt (c j * (σ j * a)) :=
      fun j => (localRing2 P.pt).mul_mem (hc j) ((localRing2 P.pt).mul_mem (hσ j) ha.2.1)
    have h1 := (value_sum2 P Finset.univ _ hreg).2
    rw [hsum, value_one] at h1
    have h2 := norm_sum_le_bound_pow_card hPL w Finset.univ (fun j => P.value2 (c j * (σ j * a)))
      (w.bound levelPowerOperator * ((⨆ j, w.norm (P.value2 (σ j))) * w.norm (P.value2 a))) (fun j _ => by
        rw [P.value_mul7 (hc j) ((localRing2 P.pt).mul_mem (hσ j) ha.2.1), (additionLawsExistIff _ _).1, hnorm j]
        exact mul_le_mul (hcb j) (mul_le_mul_of_nonneg_right (hTermLeSup j) hy.le)
          (mul_nonneg (additionLawsExistIff _ 0).2.2.1 hy.le) (zero_le_one.trans hβ)) (by positivity)
    rw [← h1, norm_one2 hPL w, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  have h := abs_log_sub_le_of_bounds hy hβ hBetaTwo hl hFix2 affine_height_le_projection_add_const
  rw [((hPL F).2.1 w _ _).2.1, bound_pow hPL w, bound_pow hPL w]
  exact h

private theorem weil_sum_sub_height_le (hPL : ProductFormulaProperties) {k : Type} [Field k] [NumberField k] {F : Type} [Field F]
    [NumberField F] [Algebra k F] {M : ℕ} (x : Fin M → F) (lam : IndexSet F → ℝ) (N : ℕ+)
    (h : ∀ w, 0 < ⨆ j, w.norm (x j) ∧ |lam w - Real.log (⨆ j, w.norm (x j))| ≤ Real.log (w.bound N)) :
    |(∑ᶠ w, lam w) / finrank k F - Height.logHeight x / finrank k F| ≤ 2 * finrank ℚ k * Real.log (N : ℕ) := by
  classical
  have additionLawsExistIff := hPL F
  obtain ⟨hInvJNonneg, hj0⟩ : ∃ j, x j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have w : IndexSet F := Sum.inl (Classical.arbitrary _)
    have h0 : (⨆ j, w.norm (x j)) ≤ 0 :=
      Real.iSup_le (fun j => by rw [hcon j, norm_zero3 hPL w]) le_rfl
    linarith [(h w).1]
  have hx : x ≠ 0 := fun h0 => hj0 (congrFun h0 hInvJNonneg)
  have hSFinite : (Function.support fun w : IndexSet F => Real.log (⨆ j, w.norm (x j))).Finite := by
    have hE : ∀ j, {w : IndexSet F | x j ≠ 0 ∧ w.norm (x j) ≠ 1}.Finite := fun j => by
      by_cases hj : x j = 0
      · simp [hj]
      · exact (additionLawsExistIff.2.2.1 (x j) hj).1.subset fun w hw => hw.2
    refine (Set.finite_iUnion hE).subset fun w hw => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
    have hle : ∀ j, w.norm (x j) ≤ 1 := fun j => by
      by_cases hj : x j = 0
      · rw [hj, norm_zero3 hPL w]
        exact zero_le_one
      · exact (hno j hj).le
    have h1 : (⨆ j, w.norm (x j)) = 1 := le_antisymm (Real.iSup_le hle zero_le_one)
      (le_ciSup_of_le (f := fun j => w.norm (x j)) (Set.finite_range _).bddAbove hInvJNonneg (hno hInvJNonneg hj0).ge)
    exact hw (by simp only [h1, Real.log_one])
  have hNCastNeZero : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hB := (additionLawsExistIff.2.2.1 _ hNCastNeZero).1
  have hBAux5 : ∀ w : IndexSet F, w ∉ {w : IndexSet F | w.norm ((N : ℕ) : F) ≠ 1} → Real.log (w.bound N) = 0 := by
    intro w hw
    simp only [Set.mem_setOf_eq, not_not] at hw
    simp [IndexSet.bound, hw]
  set d : IndexSet F → ℝ := fun w => lam w - Real.log (⨆ j, w.norm (x j)) with hd
  have hBBound2 : Function.support d ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    have := (h w).2
    rw [hBAux5 w hno] at this
    exact hw (abs_nonpos_iff.1 this)
  have hbBound : (Function.support fun w : IndexSet F => Real.log (w.bound N)) ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    exact hw (hBAux5 w hno)
  have hsplit : (∑ᶠ w, lam w) = (∑ᶠ w, d w) + ∑ᶠ w : IndexSet F, Real.log (⨆ j, w.norm (x j)) := by
    rw [← finsum_add_distrib ((hB.toFinset.finite_toSet).subset hBBound2) hSFinite]
    exact finsum_congr fun w => by simp [hd]
  have hsum : |∑ᶠ w, d w| ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
    rw [← additionLawsExistIff.2.2.2.1 N, finsum_eq_sum_of_support_subset _ hBBound2, finsum_eq_sum_of_support_subset _ hbBound]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => (h w).2)
  rw [additionLawsExistIff.2.2.2.2 (Fin M) x hx, hsplit, ← sub_div, add_sub_cancel_right, abs_div, Nat.abs_cast]
  have hLogNormBound : 0 ≤ Real.log (N : ℕ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    refine hsum.trans (le_of_eq ?_)
    rw [← Module.finrank_mul_finrank ℚ k F]
    push_cast
    ring

end AmpleHeightComparisonReduction

open AmpleHeightComparisonReduction in
theorem ample_height_comparison : AmpleHeightComparisonReduction := by
  intro hPL hAE hHeightSum hBControl hCharAux3 hFamilyAux4 G hBC k _ _ V A l M σ hl hσ hCases10
  obtain ⟨q, s, 𝒜, hNonzero, hA⟩ := hAE k V Unit fun _ => A
  choose a ha using hA ()
  obtain ⟨g, hg⟩ := atlas_exists_size hHeightSum 𝒜
  have hUnitAux5 : ∀ x, x ∉ A.support2 → IsUnitAt2 x (A.eqn x) := fun x hx => not_not.1 hx
  have hAux : ∀ i j x, σ j * a i = σ j * A.eqn x * (a i / A.eqn x) := fun i j x => by
    have he := A.eqn_ne_zero x
    field_simp
  have hAnalytic : ∀ i j, ∀ x ∈ (𝒜.U i).1, IsRegularAt2 x (σ j * a i) := fun i j x hx => by
    rw [hAux i j x]
    have h := hσ j x
    rw [pow_one] at h
    exact (localRing2 x).mul_mem h (ha i x hx).2.1
  have hunit : ∀ i, ∀ x ∈ (𝒜.U i).1, ∃ j, σ j * a i ≠ 0 ∧ IsRegularAt2 x (σ j * a i)⁻¹ := fun i x hx => by
    obtain ⟨j, hj⟩ := hCases10 x
    have h := hj.mul (ha i x hx)
    rw [← hAux i j x] at h
    exact ⟨j, h.1, h.2.2⟩
  have hSlice : ∀ i, ∃ c : Fin M → V.K, (∀ j, ∀ x ∈ (𝒜.U i).1, IsRegularAt2 x (c j)) ∧
      ∑ j, c j * (σ j * a i) = 1 := fun i => by
    obtain ⟨x, hx⟩ := hNonzero i
    have : Nonempty (𝒜.U i).1 := ⟨⟨x, hx⟩⟩
    exact exists_regular_coeffs_sum_mul_eq_one (𝒜.U i).2 (fun j => σ j * a i) (hAnalytic i) (hunit i)
  choose c hc hSumNonneg24 using hSlice
  choose hNPos4 hN1 using fun i => hCharAux3 k V A l (𝒜.U i) (a i) s (𝒜.t i) hl (ha i) (𝒜.embedCoordVars i)
    (factorialPNat (G g))
  choose N2 hN2 using fun i j => hBControl k V (Fin s) (𝒜.t i) (σ j * a i) ((𝒜.embedCoordVars i _).1 (hAnalytic i j))
    (factorialPNat (G g))
  choose zeroOneInfinity hNCubeLe using fun i j => hBControl k V (Fin s) (𝒜.t i) (c i j) ((𝒜.embedCoordVars i _).1 (hc i j))
    (factorialPNat (G g))
  obtain ⟨levelPowerOperator, hNAux⟩ : ∃ levelPowerOperator : ℕ+, levelPowerOperator = ∏ i, (hNPos4 i * ∏ j, (N2 i j * zeroOneInfinity i j)) := ⟨_, rfl⟩
  have hBasicBound : ∀ i, hNPos4 i ∣ levelPowerOperator := fun i => hNAux ▸
    (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem (fun i => hNPos4 i * ∏ j, (N2 i j * zeroOneInfinity i j)) (Finset.mem_univ i))
  have hC23LtC02 : ∀ i j, N2 i j * zeroOneInfinity i j ∣ levelPowerOperator := fun i j => hNAux ▸
    (Finset.dvd_prod_of_mem (fun j => N2 i j * zeroOneInfinity i j) (Finset.mem_univ j)).trans ((dvd_mul_left _ _).trans
      (Finset.dvd_prod_of_mem (fun i => hNPos4 i * ∏ j, (N2 i j * zeroOneInfinity i j)) (Finset.mem_univ i)))
  obtain ⟨TraceOrthogonalAndProjectionBounds, hOneLeZ, hUpperBound24⟩ := (hFamilyAux4 k V).2.1 A
  obtain ⟨OrbitVanishing, hCubeBound, hCubeAux5⟩ := exists_closed_bounded_polys_units hFamilyAux4 V 𝒜.τ 𝒜.independent (G g)
  let MatrixSubspaceSizeProperties : Fin (q + 1) → Closeds V.X := fun i => ⟨((𝒜.U i).1 : Set V.X)ᶜ, (𝒜.U i).1.isOpen.isClosed_compl⟩
  have hZ2 : ∀ i, MatrixSubspaceSizeProperties i ≠ ⊤ := fun i h => by
    obtain ⟨x, hx⟩ := hNonzero i
    have hx' : x ∈ (MatrixSubspaceSizeProperties i : Set V.X) := by
      rw [h, Closeds.coe_top]
      trivial
    exact hx' hx
  obtain ⟨Z, hDataZ, hZLePow⟩ := (hFamilyAux4 k V).2.2 (Option (Option (Fin (q + 1))))
    (fun o => o.elim TraceOrthogonalAndProjectionBounds fun o' => o'.elim OrbitVanishing MatrixSubspaceSizeProperties) (by rintro (_ | _ | i); exacts [hOneLeZ, hCubeBound, hZ2 i])
  refine ⟨Z, 2 ^ M * levelPowerOperator ^ 3, 2 * finrank ℚ k * Real.log ((2 ^ M * levelPowerOperator ^ 3 : ℕ+) : ℕ), hDataZ, ?_⟩
  intro F _ _ _ P hPCast
  have hmem : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact hPCast (hZLePow (some (some i)) h)
  have hsupp : P.pt ∉ A.support2 := fun h => hPCast (hZLePow none (hUpperBound24 h))
  have hgen : ¬ Exceptional2 (G g) (P.value2 ∘ 𝒜.τ) := by
    rintro ⟨H, hHNonneg, hErrorBound, hH⟩
    have hu := hCubeAux5 P.pt (fun h => hPCast (hZLePow (some none) h)) H hHNonneg hErrorBound
    have hτ : ∀ b, IsRegularAt2 P.pt (𝒜.τ b) :=
      fun b => (𝒜.embedCoordVars 0 _).2 (Algebra.subset_adjoin ⟨_, rfl⟩) _ (hmem 0)
    exact (P.value_ne_zero_iff_isUnitAt.2 hu) ((isRegularAt_aeval_and_value_aeval P 𝒜.τ hτ H).2.trans hH)
  have hLocal3 := (hBC g k V q s 𝒜 hg F P hmem).resolve_left hgen
  have hE := hUnitAux5 _ hsupp
  have hSigmaSpec15 : ∀ j, IsRegularAt2 P.pt (σ j) := fun j => by
    have h := (localRing2 P.pt).mul_mem (hσ j P.pt) hE.2.2
    rwa [pow_one, mul_inv_cancel_right₀ (A.eqn_ne_zero _)] at h
  have hKey2 : ∀ w : IndexSet F, 0 < ⨆ j, w.norm (P.value2 (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.value2 (σ j)))| ≤ Real.log (w.bound (2 ^ M * levelPowerOperator ^ 3)) := by
    intro w
    obtain ⟨i, hi⟩ := exists_isMaximizingPair 𝒜 P w hmem
    have hti := hLocal3 w i hi
    have htRegular : ∀ j, IsRegularAt2 P.pt (𝒜.t i j) :=
      fun j => (𝒜.embedCoordVars i _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hmem i)
    have hau : IsUnitAt2 P.pt (a i) := by
      have h := (ha i _ (hmem i)).mul hE
      rwa [div_mul_cancel₀ _ (A.eqn_ne_zero _)] at h
    have hpos : 0 < w.bound levelPowerOperator := zero_lt_one.trans_le ((hPL F).2.1 w levelPowerOperator 1).1
    refine local_weil_vs_log_sup_norm hPL l σ P w (a i) (c i) levelPowerOperator hSigmaSpec15 hau (fun j => hc i j _ (hmem i)) (hSumNonneg24 i) ?_
      (fun j => ?_) (fun j => ?_)
    · exact (hN1 i F P w (hmem i) hsupp hti).trans
        (Real.log_le_log (zero_lt_one.trans_le ((hPL F).2.1 w _ 1).1) (bound_le_bound_of_dvd2 hPL w (hBasicBound i)))
    · exact (hN2 i j F P w htRegular hti).2.trans
        (bound_le_bound_of_dvd2 hPL w ((dvd_mul_right _ _).trans (hC23LtC02 i j)))
    · exact (hNCubeLe i j F P w htRegular hti).2.trans
        (bound_le_bound_of_dvd2 hPL w ((dvd_mul_left _ _).trans (hC23LtC02 i j)))
  exact ⟨fun w => (hKey2 w).2, weil_sum_sub_height_le hPL (P.value2 ∘ σ) (l F P) _ hKey2⟩

end ArithmeticCore.Complete2
