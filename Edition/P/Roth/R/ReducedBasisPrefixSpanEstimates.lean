/- Reading edition
Develops integral and complex prefix spans, proves closure and embedding properties, and
constructs bounded corrections that annihilate earlier permuted matrix coordinates.
-/

module
public import P.Roth.S.SuccessiveMinimaAndSubspaceReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2.ReducedBasis
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def integralInitialSpan (x : Fin n → Fin n → K) (k : ℕ) : Set (Fin n → K) :=
  {z | ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i : Fin n, k ≤ i.val → t i = 0) ∧
    z = ∑ i, t i • x i}

theorem zero_mem_integral_initial_span (x : Fin n → Fin n → K) (k : ℕ) : (0 : Fin n → K) ∈ integralInitialSpan x k :=
  ⟨0, fun _ => isIntegral_zero, fun _ _ => rfl, by simp⟩

theorem add_mem_integral_initial_span {x : Fin n → Fin n → K} {k : ℕ} {y z : Fin n → K}
    (hy : y ∈ integralInitialSpan x k) (hz : z ∈ integralInitialSpan x k) : y + z ∈ integralInitialSpan x k := by
  obtain ⟨t, ht, hPos12, rfl⟩ := hy
  obtain ⟨u, hu, hu0, rfl⟩ := hz
  refine ⟨t + u, fun i => (ht i).add (hu i), fun i hi => by simp [hPos12 i hi, hu0 i hi], ?_⟩
  simp [add_smul, Finset.sum_add_distrib]

theorem integral_smul_mem_integral_initial_span {x : Fin n → Fin n → K} {k : ℕ} {c : K} (hc : IsIntegral ℤ c)
    {z : Fin n → K} (hz : z ∈ integralInitialSpan x k) : c • z ∈ integralInitialSpan x k := by
  obtain ⟨t, ht, hPos12, rfl⟩ := hz
  refine ⟨c • t, fun i => hc.mul (ht i), fun i hi => by simp [hPos12 i hi], ?_⟩
  simp [Finset.smul_sum, smul_smul]

theorem sum_mem_integral_initial_span {x : Fin n → Fin n → K} {k : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → Fin n → K) (h : ∀ i ∈ s, f i ∈ integralInitialSpan x k) : ∑ i ∈ s, f i ∈ integralInitialSpan x k :=
  Finset.sum_induction f (· ∈ integralInitialSpan x k) (fun _ _ => add_mem_integral_initial_span) (zero_mem_integral_initial_span x k) h

theorem integral_initial_span_mono {x : Fin n → Fin n → K} {k k' : ℕ} (h : k ≤ k') :
    integralInitialSpan x k ⊆ integralInitialSpan x k' := by
  rintro z ⟨t, ht, hPos12, rfl⟩
  exact ⟨t, ht, fun i hi => hPos12 i (h.trans hi), rfl⟩

theorem mem_integral_initial_span_succ (x : Fin n → Fin n → K) (l : Fin n) : x l ∈ integralInitialSpan x (l.val + 1) := by
  refine ⟨Pi.single l 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = l
    · subst h; simpa using isIntegral_one
    · simpa [Pi.single_apply, h] using isIntegral_zero
  · have : i ≠ l := by rintro rfl; omega
    simp [Pi.single_apply, this]
  · simp [Pi.single_apply, ite_smul]

theorem finite_place_nonneg (v : FinitePlace K) (c : K) : 0 ≤ v c := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]; exact norm_nonneg _

theorem finite_place_le_one_of_is_integral10 (v : FinitePlace K) {c : K} (hc : IsIntegral ℤ c) :
    v c ≤ 1 := by
  obtain ⟨r, rfl⟩ : ∃ r : 𝓞 K, (r : K) = c := ⟨⟨c, hc⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K v.maximalIdeal r

theorem zero_mem_local_shift_point (A : Scheme2 K n) (a : FinitePlace K → Fin n → ℕ) : (0 : Fin n → K) ∈ localShiftPoint A a := by
  refine ⟨fun _ => isIntegral_zero, fun v _ i => ?_⟩
  simp only [mulVec_zero, Pi.zero_apply, map_zero]
  exact zpow_nonneg (Nat.cast_nonneg _) _

theorem add_mem_local_shift_point {A : Scheme2 K n} {a : FinitePlace K → Fin n → ℕ} {y z : Fin n → K}
    (hy : y ∈ localShiftPoint A a) (hz : z ∈ localShiftPoint A a) : y + z ∈ localShiftPoint A a := by
  refine ⟨fun j => (hy.1 j).add (hz.1 j), fun v hWitness i => ?_⟩
  rw [mulVec_add, Pi.add_apply]
  exact (FinitePlace.add_le v _ _).trans (max_le (hy.2 v hWitness i) (hz.2 v hWitness i))

theorem integral_smul_mem_local_shift_point {A : Scheme2 K n} {a : FinitePlace K → Fin n → ℕ} {c : K} (hc : IsIntegral ℤ c)
    {z : Fin n → K} (hz : z ∈ localShiftPoint A a) : c • z ∈ localShiftPoint A a := by
  refine ⟨fun j => hc.mul (hz.1 j), fun v hWitness i => ?_⟩
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  calc v c * v ((A.fin v *ᵥ z) i) ≤ 1 * v ((A.fin v *ᵥ z) i) :=
        mul_le_mul_of_nonneg_right (finite_place_le_one_of_is_integral10 v hc) (finite_place_nonneg v _)
    _ ≤ _ := by rw [one_mul]; exact hz.2 v hWitness i

theorem sum_mem_local_shift_point {A : Scheme2 K n} {a : FinitePlace K → Fin n → ℕ} {ι : Type} (s : Finset ι)
    (f : ι → Fin n → K) (h : ∀ i ∈ s, f i ∈ localShiftPoint A a) : ∑ i ∈ s, f i ∈ localShiftPoint A a :=
  Finset.sum_induction f (· ∈ localShiftPoint A a) (fun _ _ => add_mem_local_shift_point) (zero_mem_local_shift_point A a) h

def initialSpan (X : Fin n → Fin n → ℂ) (k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (X '' {i | i.val < k})

theorem initial_span_mono2 (X : Fin n → Fin n → ℂ) {k k' : ℕ} (h : k ≤ k') :
    initialSpan X k ≤ initialSpan X k' :=
  Submodule.span_mono (Set.image_mono fun i (hi : i.val < k) => lt_of_lt_of_le hi h)

theorem mem_initial_span_succ (X : Fin n → Fin n → ℂ) (l : Fin n) : X l ∈ initialSpan X (l.val + 1) :=
  Submodule.subset_span ⟨l, Nat.lt_succ_self _, rfl⟩

theorem sum_smul_mem_initial_span (X : Fin n → Fin n → ℂ) {k : ℕ} (c : Fin n → ℂ)
    (hc : ∀ i : Fin n, k ≤ i.val → c i = 0) : ∑ i, c i • X i ∈ initialSpan X k := by
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : i.val < k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
  · rw [hc i (not_lt.mp h), zero_smul]; exact Submodule.zero_mem _

theorem exists_sum_smul_of_mem_initial_span {X : Fin n → Fin n → ℂ} {k : ℕ} {u : Fin n → ℂ}
    (hu : u ∈ initialSpan X k) :
    ∃ c : Fin n → ℂ, (∀ i : Fin n, k ≤ i.val → c i = 0) ∧ u = ∑ i, c i • X i := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hu
  refine ⟨l, fun i hi => (Finsupp.mem_supported' ℂ l).mp hl i (by simp; omega), ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]

theorem initial_span_le_of_sub_mem_initial_span (X Y : Fin n → Fin n → ℂ)
    (h : ∀ l : Fin n, Y l - X l ∈ initialSpan X l.val) (k : ℕ) : initialSpan X k ≤ initialSpan Y k := by
  have key : ∀ m, ∀ l : Fin n, l.val = m → X l ∈ initialSpan Y (l.val + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro l hl
      have hsub : initialSpan X l.val ≤ initialSpan Y (l.val + 1) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        have hi' : i.val < l.val := hi
        exact initial_span_mono2 Y (by omega) (ih i.val (by omega) i rfl)
      have hXY : X l = Y l - (Y l - X l) := by abel
      rw [hXY]
      exact Submodule.sub_mem _ (mem_initial_span_succ Y l) (hsub (h l))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  have hi' : i.val < k := hi
  exact initial_span_mono2 Y (by omega) (key _ i rfl)

def weightedArchimedeanMatrix (A : Scheme2 K n) (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K) :
    Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun i => (Real.exp (-b w i) : ℂ)) * (A.inf w).map w.embedding

def embedVector2 (w : InfinitePlace K) (z : Fin n → K) : Fin n → ℂ := fun k => w.embedding (z k)

theorem norm_weighted_matrix_mul_vec_apply (A : Scheme2 K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ‖(weightedArchimedeanMatrix A b w *ᵥ embedVector2 w z) i‖ = Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) := by
  have hz : embedVector2 w z = w.embedding ∘ z := rfl
  rw [weightedArchimedeanMatrix, ← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, hz, ← RingHom.map_mulVec,
    InfinitePlace.norm_embedding_eq]

theorem embed_vector_add (w : InfinitePlace K) (y z : Fin n → K) :
    embedVector2 w (y + z) = embedVector2 w y + embedVector2 w z := by
  funext k; simp [embedVector2]

theorem embed_vector_sub (w : InfinitePlace K) (y z : Fin n → K) :
    embedVector2 w (y - z) = embedVector2 w y - embedVector2 w z := by
  funext k; simp [embedVector2]

theorem embed_vector_sum_smul (w : InfinitePlace K) (t : Fin n → K) (x : Fin n → Fin n → K) :
    embedVector2 w (∑ i, t i • x i) = ∑ i, w.embedding (t i) • embedVector2 w (x i) := by
  funext k; simp [embedVector2, Finset.sum_apply, map_sum]

theorem embedding_im_eq_zero_of_is_real2 {w : InfinitePlace K} (hw : w.IsReal) (c : K) :
    (w.embedding c).im = 0 := by
  rw [← InfinitePlace.embedding_of_isReal_apply hw]; exact Complex.ofReal_im _

theorem weighted_matrix_im_eq_zero_of_is_real (A : Scheme2 K n) (b : InfinitePlace K → Fin n → ℝ)
    {w : InfinitePlace K} (hw : w.IsReal) (r k : Fin n) : (weightedArchimedeanMatrix A b w r k).im = 0 := by
  rw [weightedArchimedeanMatrix, diagonal_mul, Matrix.map_apply, Complex.mul_im, Complex.ofReal_im,
    embedding_im_eq_zero_of_is_real2 hw]
  simp

theorem is_unit_weighted_archimedean_matrix (A : Scheme2 K n) (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K)
    (hA : IsUnit (A.inf w)) : IsUnit (weightedArchimedeanMatrix A b w) := by
  refine IsUnit.mul ?_ (hA.map w.embedding.mapMatrix)
  rw [isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

theorem linear_independent_embed_vector {x : Fin n → Fin n → K} (hx : LinearIndependent K x)
    (w : InfinitePlace K) : LinearIndependent ℂ fun l => embedVector2 w (x l) := by
  have h1 : IsUnit (Matrix.of x) := Matrix.linearIndependent_rows_iff_isUnit.mp hx
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr (h1.map w.embedding.mapMatrix)

def IsReducingPermutation (M : Matrix (Fin n) (Fin n) ℂ) (X : Fin n → Fin n → ℂ) (π : Equiv.Perm (Fin n)) :
    Prop :=
  ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
    ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • X i) (π j)‖ ≤
      2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • X l) (π i)‖ else 0

theorem IsReducingPermutation.norm_le_of_mem_initial_span {M : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → Fin n → ℂ}
    {π : Equiv.Perm (Fin n)} (h : IsReducingPermutation M X π) {k : ℕ} {u : Fin n → ℂ}
    (hu : u ∈ initialSpan X k) (j : Fin n) (hj : k ≤ j.val) :
    ‖(M *ᵥ u) (π j)‖ ≤ 2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ u) (π i)‖ else 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_sum_smul_of_mem_initial_span hu
  exact h k c hc j hj

theorem exists_initial_span_correction_with_bound {M : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → Fin n → ℂ}
    {π : Equiv.Perm (Fin n)} (hM : IsUnit M) (hX : LinearIndependent ℂ X) (hπ : IsReducingPermutation M X π)
    (J : Fin n) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ r, ‖(M *ᵥ X J) r‖ ≤ μ) :
    ∃ u ∈ initialSpan X J.val, (∀ i : Fin n, i.val < J.val → (M *ᵥ (X J + u)) (π i) = 0) ∧
      ∀ i : Fin n, ‖(M *ᵥ (X J + u)) (π i)‖ ≤ (1 + 2 ^ n * n) * μ := by
  have hj : J.val ≤ n := J.isLt.le
  let e : Fin J.val → Fin n := Fin.castLE hj
  let Q : Matrix (Fin J.val) (Fin J.val) ℂ := fun i l => (M *ᵥ X (e l)) (π (e i))
  have hQ : ∀ (c : Fin J.val → ℂ) (i : Fin J.val),
      (Q *ᵥ c) i = (M *ᵥ ∑ l, c l • X (e l)) (π (e i)) := by
    intro c i
    show ∑ l, Q i l * c l = _
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hmem : ∀ c : Fin J.val → ℂ, ∑ l, c l • X (e l) ∈ initialSpan X J.val := fun c =>
    Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e l, l.isLt, rfl⟩)
  have hz : ∀ c : Fin J.val → ℂ, Q *ᵥ c = 0 → c = 0 := by
    intro c hc
    set u := ∑ l, c l • X (e l)
    have h0 : ∀ i : Fin n, i.val < J.val → (M *ᵥ u) (π i) = 0 := by
      intro i hi
      have hIndexEq11 : e ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← hIndexEq11, ← hQ, hc, Pi.zero_apply]
    have h1 : ∀ i : Fin n, (M *ᵥ u) (π i) = 0 := by
      intro i
      by_cases hi : i.val < J.val
      · exact h0 i hi
      · have hle := hπ.norm_le_of_mem_initial_span (hmem c) i (not_lt.mp hi)
        have hs : (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0) = 0 :=
          Finset.sum_eq_zero fun i' _ => by by_cases h : i'.val < J.val <;> simp [h, h0]
        rw [hs, mul_zero] at hle
        exact norm_le_zero_iff.mp hle
    have h2 : M *ᵥ u = 0 := by
      funext r
      rw [← π.apply_symm_apply r]
      exact h1 _
    have h3 : u = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hM) (by rw [h2, mulVec_zero])
    funext i
    exact Fintype.linearIndependent_iff.mp (hX.comp e (Fin.castLE_injective hj)) c h3 i
  have hinj : Function.Injective Q.mulVec := fun c c' h =>
    sub_eq_zero.mp (hz _ (by rw [mulVec_sub, h, sub_self]))
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)) (fun i => -(M *ᵥ X J) (π (e i)))
  set u := ∑ l, c l • X (e l)
  have hEntryZero : ∀ i : Fin n, i.val < J.val → (M *ᵥ (X J + u)) (π i) = 0 := by
    intro i hi
    have hIndexEq11 : e ⟨i.val, hi⟩ = i := Fin.ext rfl
    have h := congr_fun hc ⟨i.val, hi⟩
    rw [hQ, hIndexEq11] at h
    rw [mulVec_add, Pi.add_apply, h, add_neg_cancel]
  refine ⟨u, hmem c, hEntryZero, fun i => ?_⟩
  have hC : 0 ≤ (1 + 2 ^ n * n : ℝ) * μ := by positivity
  by_cases hi : i.val < J.val
  · rw [hEntryZero i hi, norm_zero]; exact hC
  have hs : (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0) ≤ n * μ := by
    calc (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0)
        ≤ ∑ _i' : Fin n, μ := by
          refine Finset.sum_le_sum fun i' _ => ?_
          split_ifs with h
          · have h' := hEntryZero i' h
            rw [mulVec_add, Pi.add_apply, add_eq_zero_iff_neg_eq] at h'
            rw [← h', norm_neg]; exact hμ _
          · exact hμ0
      _ = n * μ := by simp
  have hp : (2 : ℝ) ^ (i.val - J.val) ≤ 2 ^ n :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hu' := hπ.norm_le_of_mem_initial_span (hmem c) i (not_lt.mp hi)
  rw [mulVec_add, Pi.add_apply]
  calc ‖(M *ᵥ X J) (π i) + (M *ᵥ u) (π i)‖ ≤ μ + 2 ^ n * (n * μ) := by
        refine (norm_add_le _ _).trans (add_le_add (hμ _) (hu'.trans ?_))
        exact mul_le_mul hp hs (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp)
          (by positivity)
    _ = (1 + 2 ^ n * n) * μ := by ring

theorem mul_vec_add_sum_re_smul_eq_re {M : Matrix (Fin n) (Fin n) ℂ} {Y : Fin n → ℂ} {V : Fin n → Fin n → ℂ}
    (τ : Fin n → ℂ) (hM : ∀ r k, (M r k).im = 0) (hY : ∀ k, (Y k).im = 0)
    (hV : ∀ l k, (V l k).im = 0) (r : Fin n) :
    (M *ᵥ (Y + ∑ l, ((τ l).re : ℂ) • V l)) r = (((M *ᵥ (Y + ∑ l, τ l • V l)) r).re : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Complex.mul_re, Complex.mul_im, hM, hY, hV,
      Complex.re_sum, Complex.im_sum]

end ArithmeticCore.Roth2.Subspace2.ReducedBasis
