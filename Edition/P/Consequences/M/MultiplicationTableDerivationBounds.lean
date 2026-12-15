/- Reading edition
Encodes the Leibniz rule for a multiplication table as a linear system and combines
nonzero minor and determinant estimates to control degrees and coefficient heights.
-/

module
public import P.Consequences.B.BasisHeightBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

private def leibnizMatrix {R : Type*} [CommRing R] {m : ℕ}
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → R) :
    Matrix (Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) R :=
  Matrix.of fun r j => (if j.1 = r.1 then T j.2 r.2.1 r.2.2 else 0) +
    (if j.1 = r.2.1 then T r.1 j.2 r.2.2 else 0) - (if j.2 = r.2.2 then T r.1 r.2.1 j.1 else 0)

private lemma leibniz_defect_eq_mul_vec {L K : Type*} [Field L] [Field K] [Algebra L K] {m : ℕ}
    (ω : Fin (m + 1) → K) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → L)
    (hmul : ∀ l l', ω l * ω l' = ∑ a, algebraMap L K (T l l' a) * ω a)
    (y : Fin (m + 1) × Fin (m + 1) → L) (v : Fin (m + 1) → K)
    (hWitness : ∀ l, v l = ∑ b, algebraMap L K (y (l, b)) * ω b) (l l' : Fin (m + 1)) :
    v l * ω l' + ω l * v l' - ∑ c, algebraMap L K (T l l' c) * v c =
      ∑ a, algebraMap L K (Matrix.mulVec (leibnizMatrix T) y (l, l', a)) * ω a := by
  have h1 : v l * ω l' = ∑ a, ∑ b, algebraMap L K (T b l' a) * algebraMap L K (y (l, b)) * ω a := by
    rw [hWitness, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, hmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : ω l * v l' = ∑ a, ∑ b, algebraMap L K (T l b a) * algebraMap L K (y (l', b)) * ω a := by
    rw [hWitness, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_left_comm, hmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h3 : ∑ c, algebraMap L K (T l l' c) * v c =
      ∑ a, ∑ c, algebraMap L K (T l l' c) * algebraMap L K (y (c, a)) * ω a := by
    simp only [hWitness, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mulVec, dotProduct, leibnizMatrix, Matrix.of_apply, Fintype.sum_prod_type,
    add_mul, sub_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_sum, map_add, map_sub,
    map_mul, Finset.sum_mul]
  simp only [apply_ite (algebraMap L K), map_mul, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x i =>
        if x = l then algebraMap L K (T i l' a) * algebraMap L K (y (x, i)) * ω a else 0),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x i =>
        if x = l' then algebraMap L K (T l i a) * algebraMap L K (y (x, i)) * ω a else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma exists_nonzero_minor_of_ker_eq_zero {L ρ ι : Type*} [Field L] [Fintype ι]
    [DecidableEq ι] (M : Matrix ρ ι L) (h : ∀ y, Matrix.mulVec M y = 0 → y = 0) :
    ∃ σ : ι → ρ, (M.submatrix σ id).det ≠ 0 := by
  have hSpan : Submodule.span L (Set.range fun r => M r) = ⊤ := by
    by_contra hNonzero
    obtain ⟨f, hfNeZero2, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNonzero)
    set y : ι → L := fun j => f fun j' => if j = j' then 1 else 0 with hy
    have hMulVecY : Matrix.mulVec M y = 0 := by
      funext r
      have hr : f (M r) = 0 := hle (Submodule.subset_span ⟨r, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at hr
      simpa [Matrix.mulVec, dotProduct, hy, smul_eq_mul] using hr
    have hy0 := h y hMulVecY
    apply hfNeZero2
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    have : ∀ j, f (fun j' => if j = j' then (1 : L) else 0) = 0 := fun j => congrFun hy0 j
    simp [this]
  obtain ⟨b, hSubfamily, hSpanAux8, hLinearIndependent3⟩ := exists_linearIndependent L (Set.range fun r => M r)
  let B := Basis.mk hLinearIndependent3 (by rw [Subtype.range_coe, hSpanAux8, hSpan])
  let e0 := B.indexEquiv (Pi.basisFun L ι)
  have hmem : ∀ j, ((e0.symm j : b) : ι → L) ∈ Set.range fun r => M r :=
    fun j => hSubfamily (e0.symm j).2
  choose σ hσ using hmem
  refine ⟨σ, ?_⟩
  have hli : LinearIndependent L fun j => (M.submatrix σ id) j := by
    have heq : (fun j => (M.submatrix σ id) j) = (fun x : b => (x : ι → L)) ∘ e0.symm := by
      funext j k
      simp [Matrix.submatrix_apply, hσ j]
    rw [heq]
    exact hLinearIndependent3.comp _ e0.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hli)).ne_zero

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]

private lemma ht_zero2 : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma ht_neg3 (x : F) : ht (-x) = ht x := by
  unfold ht
  rw [Height.logHeight₁_neg]

private lemma ht_add_le3 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hTotalWeight : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [hTotalWeight] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma log_two_le_one2 : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma ht_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → F) (c : ℝ)
    (hf : ∀ x ∈ s, ht (f x) ≤ c) : ht (∑ x ∈ s, f x) ≤ s.card * (c + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ht_zero2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have := ht_add_le3 (f a) (∑ x ∈ s, f x)
    have := log_two_le_one2
    push_cast
    linarith

private lemma ht_derivative_coeff_le (p : F[X]) {e : ℕ} {H : ℝ} (hH : 0 ≤ H) (hp : p.natDegree ≤ e)
    (hph : ∀ j, ht (p.coeff j) ≤ H) (k : ℕ) : ht ((derivative p).coeff k) ≤ e * (H + 1) := by
  by_cases hk : k + 1 ≤ e
  · rw [coeff_derivative]
    have hsum : p.coeff (k + 1) * ((k : F) + 1) = ∑ _i ∈ Finset.range (k + 1), p.coeff (k + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [hsum]
    refine (ht_sum_le_card_mul _ _ H fun _ _ => hph _).trans ?_
    rw [Finset.card_range]
    have : ((k + 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast hk
    nlinarith
  · rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, ht_zero2]
    positivity

end EffectiveMixedShimuraModelForm

section Bounds
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
private lemma table_entry_degree_le (𝓑 : IntegralBasisData F K) {n : ℕ} (hd : ∀ l, 𝓑.d l ≤ n)
    (l l' a : Fin (𝓑.m + 1)) :
    (𝓑.table l l' a).natDegree ≤ 2 * n := by
  by_cases h : 𝓑.table l l' a = 0
  · simp [h]
  · have := 𝓑.tableBound l l' a h
    have := hd l
    have := hd l'
    omega

omit [NumberField F] in
private lemma leibniz_matrix_entry_degree_le (𝓑 : IntegralBasisData F K) {n : ℕ} (hd : ∀ l, 𝓑.d l ≤ n) (r j) :
    (leibnizMatrix 𝓑.table r j).natDegree ≤ 2 * n := by
  have h0 : ∀ (P : Prop) [Decidable P] (p : F[X]), p.natDegree ≤ 2 * n →
      (if P then p else 0).natDegree ≤ 2 * n := fun P _ p hp => by
    split_ifs
    · exact hp
    · simp
  simp only [leibnizMatrix, Matrix.of_apply]
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le ?_ ?_) ?_) <;>
    exact h0 _ _ (table_entry_degree_le 𝓑 hd _ _ _)

private lemma leibniz_matrix_coeff_height_le (𝓑 : IntegralBasisData F K) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hT : ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) (r j k) :
    ht ((leibnizMatrix 𝓑.table r j).coeff k) ≤ (2 * n + 3) * (1 + H) := by
  have h0 : ∀ (P : Prop) [Decidable P] (l l' a : Fin (𝓑.m + 1)),
      ht ((if P then 𝓑.table l l' a else 0).coeff k) ≤ H := fun P _ l l' a => by
    split_ifs
    · exact hT _ _ _ _
    · simpa [ht_zero2] using hH
  simp only [leibnizMatrix, Matrix.of_apply, sub_eq_add_neg, coeff_add, coeff_neg]
  refine (ht_add_le3 _ _).trans ?_
  rw [ht_neg3]
  have h2 := ht_add_le3 ((if j.1 = r.1 then 𝓑.table j.2 r.2.1 r.2.2 else 0).coeff k)
    ((if j.1 = r.2.1 then 𝓑.table r.1 j.2 r.2.2 else 0).coeff k)
  have h3 := h0 (j.1 = r.1) j.2 r.2.1 r.2.2
  have h4 := h0 (j.1 = r.2.1) r.1 j.2 r.2.2
  have h5 := h0 (j.2 = r.2.2) r.1 r.2.1 j.1
  have := log_two_le_one2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma minor_degree_le_coordinate_bound {m n : ℕ} (hm : m ≤ n) :
    (m + 1) * (m + 1) * (2 * n) ≤ basisBoundFn n := by
  unfold basisBoundFn
  have h1 : m + 1 ≤ n + 2 := by omega
  have h2 : 2 * n ≤ (n + 2) * (n + 2) := by nlinarith
  calc (m + 1) * (m + 1) * (2 * n) ≤ (n + 2) * (n + 2) * ((n + 2) * (n + 2)) := by gcongr
    _ = (n + 2) ^ 4 := by ring
    _ ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)

private lemma minor_height_le_coordinate_bound {m n : ℕ} (hm : m ≤ n) {H : ℝ} (hH : 0 ≤ H) :
    ((((m + 1) * (m + 1) : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ) + 2) ^ 4 * (1 + (2 * n + 3) * (1 + H)) ≤
      (basisBoundFn n : ℝ) * (1 + H) := by
  unfold basisBoundFn
  push_cast
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ((m : ℝ) + 1) * (m + 1) + 2 * n + 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  have h2 : 1 + (2 * (n : ℝ) + 3) * (1 + H) ≤ ((n : ℝ) + 2) ^ 2 * (1 + H) := by
    have h4 : 1 ≤ ((n : ℝ) + 1) ^ 2 * (1 + H) :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    nlinarith
  have h3 : 0 ≤ ((m : ℝ) + 1) * (m + 1) + 2 * n + 2 := by positivity
  calc ((m + 1 : ℝ) * (m + 1) + 2 * n + 2) ^ 4 * (1 + (2 * n + 3) * (1 + H))
      ≤ (((n : ℝ) + 2) ^ 2) ^ 4 * (((n : ℝ) + 2) ^ 2 * (1 + H)) := by gcongr
    _ = ((n : ℝ) + 2) ^ 10 * (1 + H) := by ring
    _ ≤ ((n : ℝ) + 2) ^ 12 * (1 + H) := by
      gcongr
      · linarith
      · norm_num

end Bounds

theorem derivation_bounds_of_leibniz_matrix : DerivativeExpansionReduction := by
  intro hLeibniz hDet6 F K _ _ _ _ 𝓑 n H hH hm hd hT
  obtain ⟨ψ, hψ⟩ : ∃ ψ : F[X] →+* F⟮𝓑.t⟯, ∀ p, algebraMap F⟮𝓑.t⟯ K (ψ p) = aeval 𝓑.t p :=
    ⟨(aeval (AdjoinSimple.gen F 𝓑.t)).toRingHom, fun p => by
      change algebraMap F⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen F 𝓑.t) p) = _
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]⟩
  set M := leibnizMatrix 𝓑.table with hM
  have hMulTable : ∀ l l', 𝓑.ω l * 𝓑.ω l' =
      ∑ a, algebraMap F⟮𝓑.t⟯ K (ψ (𝓑.table l l' a)) * 𝓑.ω a := by
    intro l l'
    simp only [hψ]
    exact 𝓑.mul_eq l l'
  have hMatrixEq2 : M.map ψ = leibnizMatrix fun l l' a => ψ (𝓑.table l l' a) := by
    ext r j
    simp [hM, leibnizMatrix, apply_ite ψ]
  have hCoord : ∀ c : Fin (𝓑.m + 1) → F⟮𝓑.t⟯,
      ∑ b, algebraMap F⟮𝓑.t⟯ K (c b) * 𝓑.ω b = 0 → c = 0 := by
    intro c hc
    have := Fintype.linearIndependent_iff.1 𝓑.ω.linearIndependent c
      (by simpa [Algebra.smul_def] using hc)
    exact funext this
  have hinj : ∀ y, Matrix.mulVec (M.map ψ) y = 0 → y = 0 := by
    intro y hy
    have hNz2 := hLeibniz F K 𝓑 (fun l => ∑ b, algebraMap F⟮𝓑.t⟯ K (y (l, b)) * 𝓑.ω b) fun l l' => by
      have hk := leibniz_defect_eq_mul_vec (fun l => 𝓑.ω l) _ hMulTable y _ (fun _ => rfl) l l'
      rw [← hMatrixEq2, hy] at hk
      simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, sub_eq_zero] at hk
      rw [hk]
      simp [hψ]
    funext ⟨l, b⟩
    exact congrFun (hCoord _ (congrFun hNz2 l)) b
  obtain ⟨σ, hσ⟩ := exists_nonzero_minor_of_ker_eq_zero (M.map ψ) hinj
  let e : Fin ((𝓑.m + 1) * (𝓑.m + 1)) ≃ Fin (𝓑.m + 1) × Fin (𝓑.m + 1) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let A : Matrix (Fin ((𝓑.m + 1) * (𝓑.m + 1))) (Fin ((𝓑.m + 1) * (𝓑.m + 1))) F[X] :=
    Matrix.of fun i j => M (σ (e i)) (e j)
  let rhs : Fin ((𝓑.m + 1) * (𝓑.m + 1)) → F[X] := fun i =>
    derivative (𝓑.table (σ (e i)).1 (σ (e i)).2.1 (σ (e i)).2.2)
  have hMatrixBound5 : ∀ B : Matrix (Fin ((𝓑.m + 1) * (𝓑.m + 1))) (Fin ((𝓑.m + 1) * (𝓑.m + 1))) F[X],
      ψ B.det = (B.map ψ).det := fun B => by
    rw [RingHom.map_det]
    rfl
  have hq : A.det ≠ 0 := by
    intro h0
    apply hσ
    have : A.map ψ = ((M.map ψ).submatrix σ id).submatrix e e := by
      ext i j
      simp [A]
    rw [← Matrix.det_submatrix_equiv_self e, ← this, ← hMatrixBound5, h0, map_zero]
  let y : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) → F⟮𝓑.t⟯ := fun j => 𝓑.ω.repr (𝓑.D (𝓑.ω j.1)) j.2
  have hDerivExpansion : ∀ l, 𝓑.D (𝓑.ω l) = ∑ b, algebraMap F⟮𝓑.t⟯ K (y (l, b)) * 𝓑.ω b := fun l => by
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.D (𝓑.ω l))]
    simp [y, Algebra.smul_def]
  have hComponents : ∀ hLowerPos, Matrix.mulVec (M.map ψ) y hLowerPos = ψ (derivative (𝓑.table hLowerPos.1 hLowerPos.2.1 hLowerPos.2.2)) := by
    rintro ⟨l, l', a⟩
    have hk := leibniz_defect_eq_mul_vec (fun l => 𝓑.ω l) _ hMulTable y _ hDerivExpansion l l'
    have hD : 𝓑.D (𝓑.ω l) * 𝓑.ω l' + 𝓑.ω l * 𝓑.D (𝓑.ω l') -
        ∑ c, algebraMap F⟮𝓑.t⟯ K (ψ (𝓑.table l l' c)) * 𝓑.D (𝓑.ω c) =
        ∑ a, algebraMap F⟮𝓑.t⟯ K (ψ (derivative (𝓑.table l l' a))) * 𝓑.ω a := by
      have h0 := congrArg 𝓑.D (𝓑.mul_eq l l')
      have h1 : ∀ a, 𝓑.D (aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a) =
          aeval 𝓑.t (𝓑.table l l' a) * 𝓑.D (𝓑.ω a) +
            aeval 𝓑.t (derivative (𝓑.table l l' a)) * 𝓑.ω a := fun a => by
        rw [Derivation.leibniz, Derivation.map_aeval, 𝓑.hTrans4, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          mul_one]
        ring
      rw [Derivation.leibniz, map_sum, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib,
        smul_eq_mul, smul_eq_mul] at h0
      simp only [hψ]
      linear_combination h0
    rw [← hMatrixEq2, hD] at hk
    have := hCoord (fun a => Matrix.mulVec (M.map ψ) y (l, l', a) - ψ (derivative (𝓑.table l l' a)))
      (by simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hk, sub_self])
    exact sub_eq_zero.1 (congrFun this a)
  let Y : Fin ((𝓑.m + 1) * (𝓑.m + 1)) → F⟮𝓑.t⟯ := fun i => y (e i)
  have hNondegPair : Matrix.mulVec (A.map ψ) Y = fun i => ψ (rhs i) := by
    funext i
    rw [← hComponents (σ (e i))]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Y]
    exact e.sum_comp (fun j => ψ (M (σ (e i)) j) * y j)
  have hUpper2 : (A.map ψ).det • Y = (A.map ψ).cramer (fun i => ψ (rhs i)) := by
    rw [← hNondegPair, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  let c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X] := fun l b => (A.updateCol (e.symm (l, b)) rhs).det
  have hc : ∀ l b, ψ A.det * y (l, b) = ψ (c l b) := by
    intro l b
    have h := congrFun hUpper2 (e.symm (l, b))
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Y, Equiv.apply_symm_apply] at h
    rw [hMatrixBound5, h, hMatrixBound5, Matrix.map_updateCol]
    rfl
  have hHReal : 0 ≤ (2 * n + 3 : ℝ) * (1 + H) := by positivity
  have hEntryDegree2 : ∀ i j, (A i j).natDegree ≤ 2 * n := fun i j => leibniz_matrix_entry_degree_le 𝓑 hd _ _
  have hEntryHeight : ∀ i j k, ht ((A i j).coeff k) ≤ (2 * n + 3) * (1 + H) :=
    fun i j k => leibniz_matrix_coeff_height_le 𝓑 n hH hT _ _ _
  have hRhsDegree : ∀ i, (rhs i).natDegree ≤ 2 * n := fun i =>
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (table_entry_degree_le 𝓑 hd _ _ _))
  have hRhsHeight2 : ∀ i k, ht ((rhs i).coeff k) ≤ (2 * n + 3) * (1 + H) := fun i k => by
    refine (ht_derivative_coeff_le _ hH (table_entry_degree_le 𝓑 hd _ _ _) (hT _ _ _) k).trans ?_
    push_cast
    nlinarith
  have hUpdateColDegree : ∀ i0 i j, ((A.updateCol i0 rhs) i j).natDegree ≤ 2 * n := fun i0 i j => by
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hRhsDegree i
    · exact hEntryDegree2 i j
  have hUpdateColHeight : ∀ i0 i j k, ht (((A.updateCol i0 rhs) i j).coeff k) ≤ (2 * n + 3) * (1 + H) :=
    fun i0 i j k => by
      rw [Matrix.updateCol_apply]
      split_ifs
      · exact hRhsHeight2 i k
      · exact hEntryHeight i j k
  have hNatDeg8 := minor_degree_le_coordinate_bound hm
  have hHeightBound36 := minor_height_le_coordinate_bound hm hH
  obtain ⟨hqBound, hSumLeHalf, -⟩ := hDet6 F _ (2 * n) A _ hHReal hEntryDegree2 hEntryHeight
  have hcb : ∀ l b, (c l b).natDegree ≤ basisBoundFn n ∧
      ∀ j, ht ((c l b).coeff j) ≤ basisBoundFn n * (1 + H) := fun l b => by
    obtain ⟨hBasicBound, hLower, -⟩ := hDet6 F _ (2 * n) (A.updateCol (e.symm (l, b)) rhs) _ hHReal (hUpdateColDegree _)
      (hUpdateColHeight _)
    exact ⟨hBasicBound.trans hNatDeg8, fun j => (hLower j).trans hHeightBound36⟩
  refine ⟨A.det, c, hq, hqBound.trans hNatDeg8, fun j => (hSumLeHalf j).trans hHeightBound36, hcb, fun l => ?_⟩
  rw [hDerivExpansion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hψ, ← hψ, ← mul_assoc, ← map_mul, hc]

end ArithmeticResults.Curves2
