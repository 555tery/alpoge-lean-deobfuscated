/- Reading edition
Constructs a basis respecting a filtration and combines invariance of minors under lower
level row additions with rational place estimates to bound its height.
-/

module
public import P.Vojta.D.DerivativeSpanHeightsAndFirstIntegrals

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.AbcCriteria
open Fintype (card)

private theorem place_norm_eq_absolute_value (hPL : stages2.ProductFormulaProperties) (w : Option Nat.Primes) (x : ℚ) :
    placeNorm w x = stages2.stageFactor w x :=
  (hPL.1 w x).symm

private theorem place_norm_mul (hPL : stages2.ProductFormulaProperties) (w : Option Nat.Primes) (x y : ℚ) :
    placeNorm w (x * y) = placeNorm w x * placeNorm w y := by
  simp only [place_norm_eq_absolute_value hPL, map_mul]

private theorem place_norm_nonneg2 (hPL : stages2.ProductFormulaProperties) (w : Option Nat.Primes) (x : ℚ) :
    0 ≤ placeNorm w x := by
  rw [place_norm_eq_absolute_value hPL]
  exact AbsoluteValue.nonneg _ _

private theorem place_norm_pos (hPL : stages2.ProductFormulaProperties) (w : Option Nat.Primes) {x : ℚ}
    (hx : x ≠ 0) : 0 < placeNorm w x := by
  rw [place_norm_eq_absolute_value hPL]
  exact AbsoluteValue.pos _ hx

private theorem iSup_place_norm_mul (hPL : stages2.ProductFormulaProperties) {ι : Type} (w : Option Nat.Primes)
    (c : ℚ) (x : ι → ℚ) : ⨆ a, placeNorm w (c * x a) = placeNorm w c * ⨆ a, placeNorm w (x a) := by
  simp_rw [place_norm_mul hPL]
  exact (Real.mul_iSup_of_nonneg (place_norm_nonneg2 hPL w c) _).symm

private theorem place_norm_le_iSup {ι : Type} [Finite ι] (w : Option Nat.Primes) (x : ι → ℚ)
    (a : ι) : placeNorm w (x a) ≤ ⨆ b, placeNorm w (x b) :=
  le_ciSup (f := fun b => placeNorm w (x b)) (Set.finite_range fun b => placeNorm w (x b)).bddAbove a

private theorem iSup_place_norm_pos (hPL : stages2.ProductFormulaProperties) {ι : Type} [Finite ι]
    (w : Option Nat.Primes) {x : ι → ℚ} (hx : x ≠ 0) : 0 < ⨆ a, placeNorm w (x a) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  exact (place_norm_pos hPL w ha).trans_le (place_norm_le_iSup w x a)

private theorem exists_primitive_integer_scaling {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℚ}
    (hx : x ≠ 0) :
    ∃ (c : ℚ) (y : ι → ℤ), c ≠ 0 ∧ c • x = ((↑) : ℤ → ℚ) ∘ y ∧ Finset.univ.gcd y = 1 := by
  classical
  set D : ℕ := ∏ a, (x a).den with hDDef
  have hD : (D : ℚ) ≠ 0 := by
    rw [hDDef]; push_cast
    exact Finset.prod_ne_zero_iff.mpr fun a _ => by exact_mod_cast (x a).den_nz
  have hint : ∀ a, ∃ n : ℤ, (D : ℚ) * x a = n := fun a => by
    obtain ⟨k, hk⟩ : (x a).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    refine ⟨(x a).num * k, ?_⟩
    calc (D : ℚ) * x a = (k : ℚ) * (x a * (x a).den) := by rw [hk]; push_cast; ring
      _ = (((x a).num * k : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  choose y₀ hy₀ using hint
  obtain ⟨y, hy, hg⟩ := Finset.extract_gcd y₀ Finset.univ_nonempty
  have hg0 : Finset.univ.gcd y₀ ≠ 0 := by
    intro h
    apply hx
    funext a
    have h1 := Finset.gcd_eq_zero_iff.mp h a (Finset.mem_univ a)
    have h2 := hy₀ a
    rw [h1, Int.cast_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hD
  refine ⟨D / ((Finset.univ.gcd y₀ : ℤ) : ℚ), y, div_ne_zero hD (by exact_mod_cast hg0), ?_, hg⟩
  funext a
  have hDenNe : ((Finset.univ.gcd y₀ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg0
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [div_mul_eq_mul_div, hy₀ a, hy a (Finset.mem_univ a)]
  push_cast
  field_simp

private theorem iSup_padic_norm_primitive_eq_one {ι : Type} [Fintype ι] [Nonempty ι]
    (q : Nat.Primes) {y : ι → ℤ} (hy : Finset.univ.gcd y = 1) :
    ⨆ a, placeNorm (some q) (y a : ℚ) = 1 := by
  have := Fact.mk q.2
  have hle : ∀ a, placeNorm (some q) (y a : ℚ) ≤ 1 := fun a => by
    change ((padicNorm q (y a : ℚ) : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (y a)
  obtain ⟨a, ha⟩ : ∃ a, ¬ ((q : ℕ) : ℤ) ∣ y a := by
    by_contra! h
    have : ((q : ℕ) : ℤ) ∣ Finset.univ.gcd y := Finset.dvd_gcd fun a _ => h a
    rw [hy] at this
    exact q.2.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  refine le_antisymm (ciSup_le hle)
    ((le_of_eq ?_).trans (place_norm_le_iSup (some q) (fun b => (y b : ℚ)) a))
  change (1 : ℝ) = ((padicNorm q (y a : ℚ) : ℚ) : ℝ)
  rw [(padicNorm.int_eq_one_iff (y a)).mpr ha]
  simp

private theorem primitive_log_sum_eq_log_max {ι : Type} [Fintype ι] [Nonempty ι] {y : ι → ℤ}
    (hy : Finset.univ.gcd y = 1) : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, placeNorm w (y a : ℚ)) =
      Real.log ((⨆ a, |y a| : ℤ) : ℝ) := by
  rw [finsum_eq_single _ none fun w hw => ?_]
  · congr 1
    rw [Finite.map_iSup_of_monotone _ (Int.cast_mono (R := ℝ))]
    refine iSup_congr fun a => ?_
    change |((y a : ℚ) : ℝ)| = ((|y a| : ℤ) : ℝ)
    push_cast
    rfl
  · obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    rw [iSup_padic_norm_primitive_eq_one q hy, Real.log_one]

private theorem finite_support_log_iSup_place_norm (hPL : stages2.ProductFormulaProperties) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    (Function.support fun w : Option Nat.Primes => Real.log (⨆ a, placeNorm w (x a))).Finite := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, hPrimitive7, hy⟩ := exists_primitive_integer_scaling hx
  have hfin := (hPL.2.2 c hc).1
  refine (hfin.union (Set.finite_singleton (none : Option Nat.Primes))).subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, Set.mem_singleton_iff, not_or, not_not] at hnot
  apply hw
  obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.mp hnot.2
  have h1 : ⨆ a, placeNorm (some q) (c * x a) = 1 := by
    have := iSup_padic_norm_primitive_eq_one q hy
    rw [← this]
    refine iSup_congr fun a => ?_
    rw [show c * x a = (c • x) a from rfl, hPrimitive7]
    rfl
  rw [iSup_place_norm_mul hPL] at h1
  have hpos := place_norm_pos hPL (some q) hc
  have hc1 : placeNorm (some q) c = 1 := by
    have := hnot.1
    rcases lt_trichotomy (placeNorm (some q) c) 1 with h | h | h
    · exact absurd this (Real.log_neg hpos h).ne
    · exact h
    · exact absurd this (Real.log_pos h).ne'
  rw [hc1, one_mul] at h1
  change Real.log (⨆ a, placeNorm (some q) (x a)) = 0
  rw [h1, Real.log_one]

private theorem finsum_log_iSup_eq_log_height (hPL : stages2.ProductFormulaProperties) {ι : Type} [Finite ι]
    {x : ι → ℚ} (hx : x ≠ 0) :
    ∑ᶠ w : Option Nat.Primes, Real.log (⨆ a, placeNorm w (x a)) = logHeight x := by
  classical
  have := Fintype.ofFinite ι
  have : Nonempty ι := by
    obtain ⟨a, -⟩ := Function.ne_iff.mp hx
    exact ⟨a⟩
  obtain ⟨c, y, hc, hPrimitive7, hy⟩ := exists_primitive_integer_scaling hx
  obtain ⟨hfin, hsum, -⟩ := hPL.2.2 c hc
  have hy' : (fun a => (y a : ℚ)) = c • x := by rw [hPrimitive7]; rfl
  have hPoint4 : ∀ w : Option Nat.Primes,
      Real.log (⨆ a, placeNorm w (x a)) = Real.log (⨆ a, placeNorm w (y a : ℚ)) - Real.log (placeNorm w c) := by
    intro w
    have : ⨆ a, placeNorm w (y a : ℚ) = placeNorm w c * ⨆ a, placeNorm w (x a) := by
      rw [← iSup_place_norm_mul hPL]
      refine iSup_congr fun a => ?_
      rw [show (y a : ℚ) = (fun b => (y b : ℚ)) a from rfl, hy']
      rfl
    rw [this, Real.log_mul (place_norm_pos hPL w hc).ne' (iSup_place_norm_pos hPL w hx).ne']
    ring
  have hyNeZero : (fun a => (y a : ℚ)) ≠ 0 := by
    rw [hy']
    exact smul_ne_zero hc hx
  simp_rw [hPoint4]
  rw [finsum_sub_distrib (finite_support_log_iSup_place_norm hPL hyNeZero) hfin, hsum, sub_zero,
    primitive_log_sum_eq_log_max hy, ← logHeight_smul_eq_logHeight x hc, hPrimitive7,
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hy]

private def FilteredGreedySelection {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) (S : Set τ) : Prop :=
  (∀ t ∈ S, n t < j) ∧
    (∀ t ∈ S, ∀ t', n t' < j → x t' ∉ Submodule.span ℚ (x '' S) → n t ≤ n t') ∧
    ∀ k, Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' S) →
      Submodule.span ℚ (x '' {t | n t < k}) ≤ Submodule.span ℚ (x '' {t | t ∈ S ∧ n t < k})

private theorem extend_filtered_greedy_selection {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) {m : ℕ}
    (c : Fin m → τ) (hli : LinearIndependent ℚ (x ∘ c)) (hg : FilteredGreedySelection x n j (Set.range c))
    (h : ¬ Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)) :
    ∃ t₀ : τ, LinearIndependent ℚ (x ∘ (Fin.cons t₀ c : Fin (m + 1) → τ)) ∧
      FilteredGreedySelection x n j (Set.range (Fin.cons t₀ c : Fin (m + 1) → τ)) := by
  classical
  set P := Submodule.span ℚ (x '' Set.range c) with hP
  have hex : ∃ k, ∃ t, n t = k ∧ n t < j ∧ x t ∉ P := by
    rw [Submodule.span_le] at h
    obtain ⟨v, ⟨t, ht, rfl⟩, hWitness⟩ := Set.not_subset.mp h
    exact ⟨n t, t, rfl, ht, hWitness⟩
  obtain ⟨t₀, hk₀, hjZero, hP₀⟩ := Nat.find_spec hex
  have hMin2 : ∀ t, n t < j → x t ∉ P → n t₀ ≤ n t := fun t ht hWitness => by
    rw [hk₀]
    exact Nat.find_min' hex ⟨t, rfl, ht, hWitness⟩
  have hrange : Set.range (Fin.cons t₀ c : Fin (m + 1) → τ) = insert t₀ (Set.range c) :=
    Fin.range_cons t₀ c
  refine ⟨t₀, ?_, ?_⟩
  · rw [Fin.comp_cons, linearIndependent_finCons]
    exact ⟨hli, by rwa [Set.range_comp]⟩
  rw [hrange]
  have hPBound3 : P ≤ Submodule.span ℚ (x '' insert t₀ (Set.range c)) :=
    Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
  refine ⟨?_, ?_, ?_⟩
  · rintro t (rfl | ht)
    · exact hjZero
    · exact hg.1 t ht
  · rintro t (rfl | ht) t' ht' hWitness
    · exact hMin2 t' ht' fun h => hWitness (hPBound3 h)
    · exact hg.2.1 t ht t' ht' fun h => hWitness (hPBound3 h)
  · intro k hk
    by_cases hKLe : k ≤ n t₀
    · have hLow4 : Submodule.span ℚ (x '' {t | n t < k}) ≤ P := by
        rw [Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        by_contra hWitness
        have := hMin2 t (lt_of_lt_of_le ht (hKLe.trans hjZero.le)) hWitness
        exact absurd (lt_of_lt_of_le ht hKLe) (not_lt.mpr this)
      refine (hg.2.2 k hLow4).trans (Submodule.span_mono (Set.image_mono ?_))
      rintro t ⟨ht, hStrictAtK⟩
      exact ⟨Set.mem_insert_of_mem _ ht, hStrictAtK⟩
    · refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
      intro t ht
      refine ⟨ht, ?_⟩
      rcases ht with rfl | ht
      · exact lt_of_not_ge hKLe
      · exact lt_of_le_of_lt (hg.2.1 t ht t₀ hjZero hP₀) (lt_of_not_ge hKLe)

private theorem complete_filtered_greedy_selection {ν τ : Type} [Fintype ν] (x : τ → ν → ℚ) (n : τ → ℕ)
    (j d : ℕ) : ∀ (m : ℕ) (c : Fin m → τ), card ν - m ≤ d → LinearIndependent ℚ (x ∘ c) →
      FilteredGreedySelection x n j (Set.range c) → ∃ (m' : ℕ) (c' : Fin m' → τ),
        LinearIndependent ℚ (x ∘ c') ∧ FilteredGreedySelection x n j (Set.range c') ∧
        Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c') := by
  induction d with
  | zero =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, hLinIndep, -⟩ := extend_filtered_greedy_selection x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using hLinIndep.fintype_card_le_finrank
    omega
  | succ d ih =>
    intro m c hd hli hg
    by_cases h : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c)
    · exact ⟨m, c, hli, hg, h⟩
    obtain ⟨t₀, hLinIndep, hg'⟩ := extend_filtered_greedy_selection x n j c hli hg h
    have hcard : m + 1 ≤ card ν := by simpa using hLinIndep.fintype_card_le_finrank
    exact ih (m + 1) (Fin.cons t₀ c) (by omega) hLinIndep hg'

private theorem exists_filtered_greedy_basis {ν τ : Type} [Finite ν] (x : τ → ν → ℚ) (n : τ → ℕ) (j : ℕ) :
    ∃ (m : ℕ) (c : Fin m → τ), LinearIndependent ℚ (x ∘ c) ∧ FilteredGreedySelection x n j (Set.range c) ∧
      Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c) := by
  have := Fintype.ofFinite ν
  refine complete_filtered_greedy_selection x n j (card ν) 0 Fin.elim0 (by omega)
    linearIndependent_empty_type ⟨?_, ?_, ?_⟩
  · rintro t ⟨i, -⟩
    exact i.elim0
  · rintro t ⟨i, -⟩
    exact i.elim0
  · intro k hk
    refine hk.trans (Submodule.span_mono (Set.image_mono ?_))
    rintro t ⟨i, -⟩
    exact i.elim0

private theorem image_filtered_selection_eq {ν τ : Type} (x : τ → ν → ℚ) (n : τ → ℕ) {m : ℕ} (c : Fin m → τ)
    (k : ℕ) : (x ∘ c) '' {i | n (c i) < k} = x '' {t | t ∈ Set.range c ∧ n t < k} := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, hk, rfl⟩
    exact ⟨c i, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
  · rintro ⟨t, ⟨⟨i, rfl⟩, hk⟩, rfl⟩
    exact ⟨i, hk, rfl⟩

private theorem lower_span_le_selected_lower_span {ν τ : Type} {x : τ → ν → ℚ} {n : τ → ℕ} {j m : ℕ} {c : Fin m → τ}
    (hg : FilteredGreedySelection x n j (Set.range c))
    (hSpanLe16 : Submodule.span ℚ (x '' {t | n t < j}) ≤ Submodule.span ℚ (x '' Set.range c))
    (i : Fin m) : Submodule.span ℚ (x '' {t | n t < n (c i)}) ≤
      Submodule.span ℚ ((x ∘ c) '' {k | n (c k) < n (c i)}) := by
  rw [image_filtered_selection_eq]
  refine hg.2.2 _ (le_trans (Submodule.span_mono (Set.image_mono ?_)) hSpanLe16)
  intro t ht
  exact lt_trans ht (hg.1 _ ⟨i, rfl⟩)

private theorem minor_eq_of_lower_span_row_changes {ν : Type} {m : ℕ} (X Y : Fin m → ν → ℚ)
    (b : Fin m → ℕ) (h : ∀ i, Y i - X i ∈ Submodule.span ℚ (X '' {k | b k < b i})) (I : Fin m → ν) :
    ((Matrix.of Y).submatrix id I).det = ((Matrix.of X).submatrix id I).det := by
  classical
  choose a ha using fun i => (Finsupp.mem_span_image_iff_linearCombination ℚ).mp (h i)
  let N : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i k => a i k
  have hN : ∀ i k, b i ≤ b k → N i k = 0 := fun i k hik => by
    by_contra hNonzero
    have := (Finsupp.mem_supported ℚ _).mp (ha i).1 (Finsupp.mem_support_iff.mpr hNonzero)
    exact absurd this (not_lt.mpr hik)
  have hY : Matrix.of Y = (1 + N) * Matrix.of X := by
    ext i l
    have hl := congrFun (ha i).2 l
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at hl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hl
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, N, add_mul,
      Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    linarith
  have hT : (1 + N)ᵀ.BlockTriangular b := by
    intro i k hki
    rw [transpose_apply, Matrix.add_apply, one_apply_ne (fun h => lt_irrefl _ (h ▸ hki)),
      hN k i hki.le, zero_add]
  have hDetAux4 : (1 + N).det = 1 := by
    rw [← det_transpose, hT.det]
    refine Finset.prod_eq_one fun a _ => ?_
    have : (1 + N)ᵀ.toSquareBlock b a = 1 := by
      ext ⟨i, hi⟩ ⟨k, hk⟩
      rw [toSquareBlock_def, of_apply, transpose_apply, Matrix.add_apply,
        hN k i (le_of_eq (hk.trans hi.symm)), add_zero]
      by_cases hik : i = k
      · subst hik
        simp
      · rw [one_apply_ne (Ne.symm hik), one_apply_ne fun h => hik (congrArg Subtype.val h)]
    rw [this, det_one]
  have hsub : (Matrix.of Y).submatrix id I = (1 + N) * (Matrix.of X).submatrix id I := by
    rw [hY]
    rfl
  rw [hsub, det_mul, hDetAux4, one_mul]

private theorem exists_submatrix_det_ne_zero {ν : Type} [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (hB : LinearIndependent ℚ B.row) : ∃ I : Fin m → ν, (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hinj : Function.Injective Bᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hWitness
    have hsum : ∑ i, v i • B.row i = 0 := by
      ext l
      have := congrFun hWitness l
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, transpose_apply,
        Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact funext (Fintype.linearIndependent_iff.mp hB v hsum)
  have hrank : Bᵀ.rank = m := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have htop : Submodule.span ℚ (Set.range Bᵀ.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, -, hSpan, hli⟩ := exists_linearIndependent' ℚ Bᵀ.row
  have : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hSpan, htop, finrank_top,
      Module.finrank_fin_fun]
  let σ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hLinIndep : LinearIndependent ℚ (Bᵀ.submatrix (a ∘ σ) id).row := hli.comp σ σ.injective
  have := ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hLinIndep)).ne_zero
  rwa [← det_transpose, transpose_submatrix, transpose_transpose] at this

private theorem placeNorm_det_le2 (hPL : stages2.ProductFormulaProperties) (w : Option Nat.Primes) {m : ℕ}
    (Z : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℝ) (hDataZ : ∀ i l, placeNorm w (Z i l) ≤ c i) :
    placeNorm w Z.det ≤ w.elim (m.factorial : ℝ) (fun _ => 1) * ∏ i, c i := by
  have hPointwise : ∀ σ : Equiv.Perm (Fin m),
      stages2.stageFactor w (((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, Z (σ i) i) ≤ ∏ i, c i := by
    intro σ
    have hs : stages2.stageFactor w ((Equiv.Perm.sign σ : ℤ) : ℚ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [map_mul, hs, one_mul, map_prod]
    calc ∏ i, stages2.stageFactor w (Z (σ i) i) ≤ ∏ i, c (σ i) :=
          Finset.prod_le_prod₀ (fun i _ => AbsoluteValue.nonneg _ _) fun i _ => by
            rw [← place_norm_eq_absolute_value hPL]
            exact hDataZ _ _
      _ = ∏ i, c i := Equiv.prod_comp σ c
  rw [place_norm_eq_absolute_value hPL, det_apply']
  rcases w with _ | q
  · refine (AbsoluteValue.sum_le _ _ _).trans ?_
    calc _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ i, c i := Finset.sum_le_sum fun σ _ => hPointwise σ
      _ = (m.factorial : ℝ) * ∏ i, c i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  · refine (IsNonarchimedean.apply_sum_univ_le (hPL.2.1 q)).trans ?_
    change _ ≤ 1 * ∏ i, c i
    rw [one_mul]
    exact ciSup_le hPointwise

private theorem log_factorial_le_sq4 {m N : ℕ} (hm : m ≤ N) :
    Real.log m.factorial ≤ (N : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one]
    positivity
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc Real.log m.factorial ≤ Real.log ((m : ℝ) ^ m) :=
        Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
    _ = m * Real.log m := Real.log_pow _ _
    _ ≤ m * m := mul_le_mul_of_nonneg_left (Real.log_le_self hm0) hm0
    _ ≤ (N : ℝ) ^ 2 := by nlinarith

theorem assemble_filtered_basis_height : FilteredBasisHeightAssembly := by
  intro hPL ν τ _ x n j ψ δ hψ hδ hyp
  classical
  obtain ⟨m, c, hli, hg, hSpanLe16⟩ := exists_filtered_greedy_basis x n j
  have hle : Submodule.span ℚ (x '' Set.range c) ≤ Submodule.span ℚ (x '' {t | n t < j}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact hg.1 _ ⟨i, rfl⟩
  refine ⟨m, c, fun i => hg.1 _ ⟨i, rfl⟩, hli, by rw [Set.range_comp]; exact le_antisymm hle hSpanLe16,
    ?_⟩
  set S : ℕ := ∑ i, n (c i) with hS
  set D : (Fin m → ν) → ℚ := fun I => ((Matrix.of (x ∘ c)).submatrix id I).det with hDDef
  have hD : D ≠ 0 := by
    obtain ⟨I, hI⟩ := exists_submatrix_det_ne_zero (Matrix.of (x ∘ c)) hli
    exact fun h => hI (congrFun h I)
  have hCardLe27 : m ≤ card ν := by simpa using hli.fintype_card_le_finrank
  set E : ℝ := Real.log m.factorial + S * Real.log δ with hE
  have hloc : ∀ w : Option Nat.Primes, Real.log (⨆ I, placeNorm w (D I)) ≤
      m * Real.log (⨆ l, placeNorm w (ψ l)) + w.elim E fun _ => 0 := by
    intro w
    obtain ⟨M, hM⟩ : ∃ M, M = ⨆ l, placeNorm w (ψ l) := ⟨_, rfl⟩
    rw [← hM]
    have hMPos : 0 < M := hM ▸ iSup_place_norm_pos hPL w hψ
    have hPsiAux15 : ∀ l, placeNorm w (ψ l) ≤ M := fun l => hM ▸ place_norm_le_iSup w ψ l
    choose y hy1 hy2 using fun i => hyp w M hPsiAux15 (c i) (hg.1 _ ⟨i, rfl⟩)
    have hbound : ∀ I, placeNorm w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      intro I
      have heq : D I = ((Matrix.of y).submatrix id I).det :=
        (minor_eq_of_lower_span_row_changes (x ∘ c) y (n ∘ c) (fun i => lower_span_le_selected_lower_span hg hSpanLe16 i (hy1 i)) I).symm
      rw [heq]
      have := placeNorm_det_le2 hPL w ((Matrix.of y).submatrix id I)
        (fun i => M * (w.elim δ fun _ => 1) ^ n (c i)) (fun i l => hy2 i (I l))
      rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum] at this
    have hsup : ⨆ I, placeNorm w (D I) ≤ w.elim (m.factorial : ℝ) (fun _ => 1) *
        (M ^ m * (w.elim δ fun _ => 1) ^ S) := by
      obtain ⟨I₀, -⟩ := Function.ne_iff.mp hD
      have : Nonempty (Fin m → ν) := ⟨I₀⟩
      exact ciSup_le hbound
    have hpos : 0 < ⨆ I, placeNorm w (D I) := iSup_place_norm_pos hPL w hD
    refine (Real.log_le_log hpos hsup).trans (le_of_eq ?_)
    rcases w with _ | q
    · change Real.log ((m.factorial : ℝ) * (M ^ m * δ ^ S)) = (m : ℝ) * Real.log M + E
      rw [Real.log_mul (by exact_mod_cast (Nat.factorial_pos m).ne')
          (mul_pos (pow_pos hMPos _) (pow_pos hδ _)).ne',
        Real.log_mul (pow_pos hMPos _).ne' (pow_pos hδ _).ne', Real.log_pow, Real.log_pow, hE]
      ring
    · change Real.log (1 * (M ^ m * 1 ^ S)) = (m : ℝ) * Real.log M + 0
      rw [one_mul, one_pow, mul_one, Real.log_pow, add_zero]
  have hFinite17 := finite_support_log_iSup_place_norm hPL hD
  have hPsiAux10 := finite_support_log_iSup_place_norm hPL hψ
  have hFinDim4 :
      (Function.support fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)).Finite := by
    refine (Set.finite_singleton none).subset fun w hw => ?_
    rcases w with _ | q
    · rfl
    · exact absurd rfl hw
  have hSupport17 : (Function.support fun w : Option Nat.Primes =>
      (m : ℝ) * Real.log (⨆ l, placeNorm w (ψ l))).Finite :=
    hPsiAux10.subset (Function.support_mul_subset_right (fun _ => (m : ℝ))
      fun w => Real.log (⨆ l, placeNorm w (ψ l)))
  have hsum := finsum_le_finsum hFinite17 (hSupport17.union hFinDim4 |>.subset (Function.support_add _ _)) hloc
  rw [finsum_add_distrib hSupport17 hFinDim4, ← mul_finsum, finsum_log_iSup_eq_log_height hPL hψ,
    finsum_eq_single (fun w : Option Nat.Primes => w.elim E fun _ => (0 : ℝ)) none
    fun w hw => ?_] at hsum
  · have hFactor2 := log_factorial_le_sq4 hCardLe27
    change logHeight D ≤ _
    rw [← finsum_log_iSup_eq_log_height hPL hD]
    have hsum' : ∑ᶠ w : Option Nat.Primes, Real.log (⨆ I, placeNorm w (D I)) ≤
        m * logHeight ψ + E := hsum
    rw [hE] at hsum'
    linarith
  · rcases w with _ | q
    · exact absurd rfl hw
    · rfl

end ArithmeticCore.V.AtlasAssembly
