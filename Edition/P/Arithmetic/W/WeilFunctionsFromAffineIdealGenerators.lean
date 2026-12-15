/- Reading edition
Compares norms of ideal generators on overlapping bounded affine charts using regular
linear combinations and constructs a Weil function from a finite atlas.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.A.AffineValuationCenter
public import P.Arithmetic.V.ValuativeCenterUniqueness
public import P.Arithmetic.R.RegularFractionOnAffine
public import P.Arithmetic.M.MaximizingAtlasChartExistence
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

noncomputable section

namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open AlgebraicGeometry NumberField Finset ArithmeticCore.V.SchemeSetting2 Variety2

namespace finiteWeilFromAtlas

section Norms
variable (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F)
include hL

theorem bound_le_bound_of_dvd5 {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

theorem bound_two_pow_mul (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n * N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

theorem norm_finset_sum_le_bound_two_pow {ι : Type} (S : Finset ι) (x : ι → F) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i ∈ S, w.norm (x i) ≤ M) : w.norm (∑ i ∈ S, x i) ≤ w.bound 2 ^ S.card * M := by
  classical
  have hb := ((hL F).2.1 w 2 2).1
  induction S using Finset.induction_on with
  | empty => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | insert a S ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    calc w.norm (x a + ∑ i ∈ S, x i)
        ≤ w.bound 2 * max (w.norm (x a)) (w.norm (∑ i ∈ S, x i)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ S.card * M) :=
          mul_le_mul_of_nonneg_left (max_le ((hx a (mem_insert_self a S)).trans
            (le_mul_of_one_le_left hM (one_le_pow₀ hb)))
            (ih fun i hi => hx i (mem_insert_of_mem hi))) (zero_le_one.trans hb)
      _ = w.bound 2 ^ (S.card + 1) * M := by ring

end Norms

theorem abs_log_diff_le_of_mutual_bounds {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 1 ≤ B) (hab : a ≤ B * b)
    (hba : b ≤ B * a) : |-Real.log a + Real.log b| ≤ Real.log B := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 0 := le_antisymm (by simpa using hba) hb
    simp [this, Real.log_nonneg hB]
  have hb' : 0 < b := by
    by_contra h
    have : b = 0 := le_antisymm (not_lt.1 h) hb
    rw [this, mul_zero] at hab
    exact absurd hab (not_le.2 ha')
  rw [abs_le]
  constructor
  · have := Real.log_le_log ha' hab
    rw [Real.log_mul hB0.ne' hb'.ne'] at this
    linarith
  · have := Real.log_le_log hb' hba
    rw [Real.log_mul hB0.ne' ha'.ne'] at this
    linarith

section importedCharts
variable {k : Type} [Field k] {V : Variety2 k}

theorem isRegularAt_of_affineCoordinates2 {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : AffineCoordinates U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : IsRegularAt2 x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem regular_of_mem_ideal_germs {Y : V.X.IdealSheafData} {x : V.X} {f : V.K}
    (hf : f ∈ idealGerms Y x) : IsRegularAt2 x f := by
  obtain ⟨U, hx, a, -, rfl⟩ := hf
  exact ⟨_, rfl⟩

theorem generator_mem_ideal_germs {Y : V.X.IdealSheafData} {U : V.X.affineOpens} {n : ℕ}
    {h : Fin n → V.K} (hh : GeneratesIdealOn Y U h) {x : V.X} (hx : x ∈ U.1) (l : Fin n) :
    h l ∈ idealGerms Y x := by
  classical
  refine (hh x hx (h l)).2 ⟨Pi.single l 1, fun i => ?_, by simp [Pi.single_apply]⟩
  by_cases hi : i = l
  · rw [hi, Pi.single_eq_same]
    exact (localRing2 x).one_mem
  · rw [Pi.single_eq_of_ne hi]
    exact (localRing2 x).zero_mem

theorem exists_common_center_of_adjoin_le (hC : AffineValuationCenter) (hU : ValuativeCenterUnique) {U U' : V.X.affineOpens}
    {s s' : ℕ} {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : AffineCoordinates U t)
    (ht' : AffineCoordinates U' t') (hNonzero : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (O : ValuationSubring V.K)
    (hO : (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring ≤ O.toSubring) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, IsRegularAt2 x g → g ∈ O := by
  have hsub : ∀ {r : ℕ} (u : Fin r → V.K), Set.range u ⊆ Set.range (Sum.elim t t') →
      ∀ f ∈ Algebra.adjoin k (Set.range u), f ∈ O :=
    fun u hu f hf => hO (Algebra.adjoin_mono hu hf)
  obtain ⟨x, hx, hdx⟩ := hC k V U O hNonzero fun f hf =>
    hsub t (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inl j, rfl⟩) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hsub t' (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr j, rfl⟩) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

theorem is_unit_at_finset_prod {x : V.X} {ι : Type} (S : Finset ι) (b : ι → V.K)
    (hb : ∀ i ∈ S, IsUnitAt2 x (b i)) : IsUnitAt2 x (∏ i ∈ S, b i) := by
  refine Finset.prod_induction b (IsUnitAt2 x) (fun _ _ h h' => h.mul h') ?_ hb
  have h1 : IsRegularAt2 x 1 := (localRing2 x).one_mem
  exact ⟨one_ne_zero, h1, by simpa using h1⟩

theorem exists_adjoin_coeffs_generator_combination (hC : AffineValuationCenter) (hU : ValuativeCenterUnique) (hS : RegularFractionOnAffine)
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : AffineCoordinates U t)
    (ht' : AffineCoordinates U' t') (hNonzero : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : GeneratesIdealOn Y U h) (hh' : GeneratesIdealOn Y U' h') (j : Fin n') :
    ∃ a : Fin n → V.K, (∀ l, a l ∈ Algebra.adjoin k (Set.range (Sum.elim t t'))) ∧
      h' j = ∑ l, a l * h l := by
  classical
  let R : Subring V.K := (Algebra.adjoin k (Set.range (Sum.elim t t'))).toSubring
  let N : Submodule R V.K := Submodule.span R (Set.range h)
  suffices hmem : h' j ∈ N by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
    exact ⟨fun l => c l, fun l => (c l).2, by rw [← hc]; rfl⟩
  by_contra hnot
  have htop : N.colon {h' j} ≠ ⊤ := fun htop =>
    hnot (by simpa using Submodule.mem_colon_singleton.1 (htop ▸ Submodule.mem_top : (1 : R) ∈ _))
  obtain ⟨B, hRRestrict, hCB⟩ := Ideal.image_subset_nonunits_valuationSubring _ htop
  obtain ⟨x, hx, hx', hxB⟩ := exists_common_center_of_adjoin_le hC hU ht ht' hNonzero hne' B hRRestrict
  obtain ⟨c, hc, hfc⟩ := (hh x hx (h' j)).1 (generator_mem_ideal_germs hh' hx' j)
  choose a b hab hb hba using fun l => hS k V U x (c l) hx (hc l)
  have hR : ∀ f, (∀ y ∈ U.1, IsRegularAt2 y f) → f ∈ R := fun f hf =>
    Algebra.adjoin_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) ((ht f).1 hf)
  have hβ : IsUnitAt2 x (∏ l, b l) := is_unit_at_finset_prod _ _ fun l _ => hb l
  have hBetaMulBound : (∏ l, b l) ∈ R := R.prod_mem fun l _ => hR _ fun y hy => (hab l y hy).2
  have hBetaBound7 : (⟨_, hBetaMulBound⟩ : R) ∈ N.colon {h' j} := by
    refine Submodule.mem_colon_singleton.2 ?_
    have : (∏ l, b l) * h' j = ∑ l, ((∏ m ∈ univ.erase l, b m) * a l) * h l := by
      rw [hfc, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [← hba l, ← prod_erase_mul _ _ (mem_univ l)]
      ring
    change (∏ l, b l) * h' j ∈ N
    rw [this]
    refine N.sum_mem fun l _ => ?_
    have hCoeffBound : (∏ m ∈ univ.erase l, b m) * a l ∈ R :=
      R.mul_mem (R.prod_mem fun m _ => hR _ fun y hy => (hab m y hy).2) (hR _ fun y hy => (hab l y hy).1)
    exact N.smul_mem (⟨_, hCoeffBound⟩ : R) (Submodule.subset_span ⟨l, rfl⟩)
  have hnon := hCB ⟨_, hBetaBound7, rfl⟩
  rcases (ValuationSubring.mem_nonunits_iff_or B).1 hnon with h0 | hinv
  · exact hβ.1 h0
  · exact hinv (hxB _ hβ.2.2)

end importedCharts

section Values
variable {k : Type} [Field k] {V : Variety2 k} {F : Type} [Field F] [Algebra k F]

theorem value_sum5 (P : V.RationalPoint2 F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, IsRegularAt2 P.pt (u i)) : P.value2 (∑ i ∈ S, u i) = ∑ i ∈ S, P.value2 (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), RationalPoint2.value_algebraMap, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha,
      P.value_add5 (hu a) ((localRing2 P.pt).sum_mem fun i _ => hu i), ih]

end Values

theorem generator_sup_bound_on_overlap (hL : ProductFormulaProperties) (hRegularLift2 : AdjoinBoundedValues) (hC : AffineValuationCenter)
    (hU : ValuativeCenterUnique) (hS : RegularFractionOnAffine) {k : Type} [Field k] [NumberField k] {V : Variety2 k}
    {Y : V.X.IdealSheafData} {U U' : V.X.affineOpens} {s s' n n' : ℕ} {t : Fin s → V.K}
    {t' : Fin s' → V.K} {h : Fin n → V.K} {h' : Fin n' → V.K} (ht : AffineCoordinates U t)
    (ht' : AffineCoordinates U' t') (hNonzero : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1)
    (hh : GeneratesIdealOn Y U h) (hh' : GeneratesIdealOn Y U' h') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.value2 (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.value2 (t' j)) ≤ w.bound N) →
          (⨆ j, w.norm (P.value2 (h' j))) ≤ w.bound M * ⨆ l, w.norm (P.value2 (h l)) := by
  choose a ha hsum using exists_adjoin_coeffs_generator_combination hC hU hS ht ht' hNonzero hne' hh hh'
  choose denoms3 hDenomSpec3 using fun j l => hRegularLift2 k V _ (Sum.elim t t') (a j l) (ha j l) N
  refine ⟨2 ^ n * ∏ j, ∏ l, denoms3 j l, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have hLocalBound34 := (hL F).1 w
  have hreg : ∀ i, IsRegularAt2 P.pt (Sum.elim t t' i) := by
    rintro (i | i)
    · exact isRegularAt_of_affineCoordinates2 ht i hP
    · exact isRegularAt_of_affineCoordinates2 ht' i hP'
  have hNormLe50 : ∀ i, w.norm (P.value2 (Sum.elim t t' i)) ≤ w.bound N := by
    rintro (i | i)
    · exact hb i
    · exact hb' i
  have hRegularAtPt : ∀ l, IsRegularAt2 P.pt (h l) := fun l =>
    regular_of_mem_ideal_germs (generator_mem_ideal_germs hh hP l)
  set S := ⨆ l, w.norm (P.value2 (h l))
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun l => (hLocalBound34 _ 0).2.2.1
  have hle : ∀ l, w.norm (P.value2 (h l)) ≤ S := fun l =>
    le_ciSup (Set.finite_range fun l => w.norm (P.value2 (h l))).bddAbove l
  have hM1 := ((hL F).2.1 w (∏ j, ∏ l, denoms3 j l) 1).1
  refine Real.iSup_le (fun j => ?_) (mul_nonneg (zero_le_one.trans ((hL F).2.1 w _ 1).1) hS0)
  rw [hsum j, value_sum5 P _ fun l => (localRing2 P.pt).mul_mem (hDenomSpec3 j l F P w hreg hNormLe50).1 (hRegularAtPt l),
    ← bound_two_pow_mul hL, mul_assoc]
  have := norm_finset_sum_le_bound_two_pow hL w univ (fun l => P.value2 (a j l * h l))
    (mul_nonneg (zero_le_one.trans hM1) hS0) fun l _ => by
      rw [P.value_mul7 (hDenomSpec3 j l F P w hreg hNormLe50).1 (hRegularAtPt l), (hLocalBound34 _ _).1]
      refine mul_le_mul ((hDenomSpec3 j l F P w hreg hNormLe50).2.trans (bound_le_bound_of_dvd5 hL w ?_)) (hle l)
        (hLocalBound34 _ 0).2.2.1 (zero_le_one.trans hM1)
      exact (dvd_prod_of_mem (fun l => denoms3 j l) (mem_univ l)).trans
        (dvd_prod_of_mem (fun j => ∏ l, denoms3 j l) (mem_univ j))
  simpa using this

end finiteWeilFromAtlas

open finiteWeilFromAtlas in
theorem weil_function_exists_reduction : finiteWeilFromAtlas := by
  intro hL hApprox hRegularLift2 hRepr2 k _ _ V Y
  obtain ⟨q, s, 𝒜, hNonzero, -⟩ := hApprox k V Empty Empty.elim
  choose n₀ g hg₀ hgen using fun i => (hRepr2 k V Y).2 (𝒜.U i)
  clear hg₀
  let H : Fin (q + 1) → Fin (∑ i, n₀ i) → V.K := fun i l => g i l
  have hH : ∀ i, GeneratesIdealOn Y (𝒜.U i) (H i) := fun i =>
    hgen i _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hLocal3 := fun (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F) =>
    AtlasMainInequalityReduction.exists_isMaximizingPair2 𝒜 P (𝒜.covers P.pt) w
  refine ⟨fun F _ _ _ P w => -Real.log (⨆ l, w.norm (P.value2 (H (hLocal3 F P w).choose l))),
    fun x => ?_⟩
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, _, H i₀, s, 𝒜.t i₀, hx, hH i₀, 𝒜.embedCoordVars i₀, fun N => ?_⟩
  choose M hM using fun i => generator_sup_bound_on_overlap hL hRegularLift2 affine_valuation_center valuative_center_unique
    regular_fraction_on_affine (𝒜.embedCoordVars i₀) (𝒜.embedCoordVars i) (hNonzero i₀) (hNonzero i) (hH i₀) (hH i) N
  choose M' hM' using fun i => generator_sup_bound_on_overlap hL hRegularLift2 affine_valuation_center valuative_center_unique
    regular_fraction_on_affine (𝒜.embedCoordVars i) (𝒜.embedCoordVars i₀) (hNonzero i) (hNonzero i₀) (hH i) (hH i₀) N
  refine ⟨∏ i, M i * M' i, fun F _ _ _ P w hP _ hNormLe50 => ?_⟩
  obtain ⟨hc, hLocalSpec11⟩ := (hLocal3 F P w).choose_spec
  set c := (hLocal3 F P w).choose
  have hNormBound19 : ∀ j, w.norm (P.value2 (𝒜.t c j)) ≤ w.bound N :=
    hLocalSpec11 i₀ hP _ ((hL F).2.1 w N 1).1 hNormLe50
  have hLocalBound34 := (hL F).1 w
  have hdvd : ∀ {m : ℕ+}, m ∣ M c * M' c → w.bound m ≤ w.bound (∏ i, M i * M' i) := fun hm =>
    bound_le_bound_of_dvd5 hL w (hm.trans (dvd_prod_of_mem (fun i => M i * M' i) (mem_univ c)))
  have h₁ := hM c F P w hP hc hNormLe50 hNormBound19
  have h₂ := hM' c F P w hc hP hNormBound19 hNormLe50
  refine abs_log_diff_le_of_mutual_bounds (Real.iSup_nonneg fun l => (hLocalBound34 _ 0).2.2.1)
    (Real.iSup_nonneg fun l => (hLocalBound34 _ 0).2.2.1) ((hL F).2.1 w _ 1).1 ?_ ?_
  · exact h₁.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_right _ _))
      (Real.iSup_nonneg fun l => (hLocalBound34 _ 0).2.2.1))
  · exact h₂.trans (mul_le_mul_of_nonneg_right (hdvd (dvd_mul_left _ _))
      (Real.iSup_nonneg fun l => (hLocalBound34 _ 0).2.2.1))

end ArithmeticCore.Complete2.IdealSheafHeightBounds
