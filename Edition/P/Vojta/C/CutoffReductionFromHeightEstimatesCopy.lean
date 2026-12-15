/- Reading edition
Duplicate excerpt of specialization, expansion and prime mass lemmas assembled into the
cutoff reduction statement.
-/

module
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.E.ElementaryAlgebraicSizeOperations
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Compatibility
open StatementData NumberField Module Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria.Compatibility ArithmeticCore.V.Main7.HeightTransfer2
open Fintype (card)

section Values
variable {K L : Type} [Field K] [Field L] (z : RationalPoint2 K L)

private theorem val_eq_hom_of_mem9 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [RationalPoint2.val, h]

private theorem val_mul24 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem9 z (z.A.mul_mem ha hb), val_eq_hom_of_mem9 z ha, val_eq_hom_of_mem9 z hb, ← map_mul]
  rfl

private theorem val_add11 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem9 z (z.A.add_mem ha hb), val_eq_hom_of_mem9 z ha, val_eq_hom_of_mem9 z hb, ← map_add]
  rfl

private theorem val_sum4 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, val_eq_hom_of_mem9 z z.A.zero_mem]
    exact map_zero z.φ
  | insert a s ha ih =>
    have hs : ∑ i ∈ s, f i ∈ z.A := z.A.sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hfa2 : f a ∈ z.A := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add11 z hfa2 hs, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

private theorem val_det7 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (h : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := fun i j => ⟨M i j, h i j⟩
  have hDetAux4 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  have hmem : M.det ∈ z.A := hDetAux4 ▸ SetLike.coe_mem _
  rw [val_eq_hom_of_mem9 z hmem, show (⟨M.det, hmem⟩ : z.A) = M'.det from Subtype.ext hDetAux4, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, val_eq_hom_of_mem9 z (h i j)]

private theorem val_ne_zero_of_inv_mem {a : K} (h0 : a ≠ 0) (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  intro h
  have h1 := val_mul24 z ha hi
  rw [mul_inv_cancel₀ h0, h, zero_mul, val_eq_hom_of_mem9 z z.A.one_mem] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

end Values

section SelectionBounds

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (h : e ≤ e')
    (hx : AlgOfSize2 e y x) : AlgOfSize2 e' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem alg_of_size_map {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {y : τ → A} {x : A}
    (h : AlgOfSize2 e y x) : AlgOfSize2 e (f ∘ y) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have hFun : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [hFun, ← MvPolynomial.comp_aeval_apply, he, map_zero]

private theorem algOfSize_one_of_zero_or_one {τ K : Type} [Field K] (y : τ → K) {a : K} (ha : a = 0 ∨ a = 1) :
    AlgOfSize2 1 y a := by
  rcases ha with rfl | rfl
  · simpa using (Size2.elementary_algebraic_size_bounds y 0 0).2.2 0 (by simp)
  · simpa using (Size2.elementary_algebraic_size_bounds y 0 0).2.2 1 (by simp)

private theorem gradedFamily_of_unit_derivatives (E : IndependentParameterField) (D : Derivation ℚ E.K E.K) {e : ℕ} (he : 1 ≤ e) (hc : card E.τ ≤ e)
    (hD : ∀ i, D (E.y i) = 0 ∨ D (E.y i) = 1) : E.StructuralData e fun i => D (E.y i) :=
  ⟨hc, hc, fun i => alg_of_size_mono2 he (algOfSize_one_of_zero_or_one E.y (hD i))⟩

end SelectionBounds

section Linear

private theorem constrainedExpansion_of_linear_combo {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : HasConstrainedLinearCombination ℓ m Q) (E : τ → σ → F) {pointPairs : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, pointPairs a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : HasConstrainedLinearCombination pointPairs m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem kernelSeriesExpansion_of_linear_combo {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : LocalCoefficientRepresentationBounds N x ℓ f m) (E : τ → σ → F) {pointPairs : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, pointPairs a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    LocalCoefficientRepresentationBounds N x pointPairs f m' :=
  ⟨fun v => constrainedExpansion_of_linear_combo (h.1 v) E hℓ hm, fun w => constrainedExpansion_of_linear_combo (h.2 w) E hℓ hm⟩

private theorem rationalRowEstimates_reindex {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : RationalRowValuationBounds E Λ f m) (I : τ → σ) : RationalRowValuationBounds E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, hMapSpec7, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => hMapSpec7 (I a), fun φ a => hm φ (I a)⟩

private theorem exists_det_submatrix_ne_zero_of_mul_vec {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
    (hM : ∀ g, M *ᵥ g = 0 → g = 0) : ∃ I : Fin n → Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcols : LinearIndependent L M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hZeroTerm : M *ᵥ g = 0 := by
      rw [← hg]
      ext b
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    exact congrFun (hM g hZeroTerm)
  have hrank : M.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  obtain ⟨κ, a, ha, hSpan, hind⟩ := exists_linearIndependent' L M.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hind, hSpan, ← Matrix.rank_eq_finrank_span_row, hrank]
  let σ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hli : LinearIndependent L (M.submatrix (a ∘ σ) id).row := hind.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

private theorem eq_zero_of_submatrix_det_ne_zero {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

private theorem eq_zero_of_rows_linearIndependent {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Linear

section BoundLemmas

private theorem ht_rat_cast_le_twice {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) ≤ 2 * ht q := by
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [Int.cast_natCast, ← div_eq_mul_inv, Rat.cast_def]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h1 : ht (q : F) ≤ ht (q.num : F) + ht ((q.den : ℤ) : F) := by
    simp only [ht]
    rw [hq, ← add_div]
    refine div_le_div_of_nonneg_right ((Height.logHeight₁_mul_le _ _).trans ?_) hd.le
    rw [Height.logHeight₁_inv]
  rw [ArithmeticResults.ht_intCast2, ArithmeticResults.ht_intCast2] at h1
  have hq' : ht q = Real.log ((max q.num.natAbs q.den : ℕ) : ℝ) := by
    simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
    exact Rat.logHeight₁_eq_log_max q
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hmax : ((max q.num.natAbs q.den : ℕ) : ℝ) = max (q.num.natAbs : ℝ) (q.den : ℝ) := Nat.cast_max _ _
  have hA : Real.log (max |(q.num : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, habs]
    exact Real.log_le_log (lt_max_of_lt_right one_pos) (max_le_max le_rfl hden)
  have hB : Real.log (max |((q.den : ℤ) : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_left hden]
    exact Real.log_le_log (by linarith) (le_max_right _ _)
  linarith

private def primesUpTo2 (N : ℕ) : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime

private theorem mem_primesUpTo_of_dvd {N : ℕ} (hN : 0 < N) (q : Nat.Primes) (hq : (q : ℕ) ∣ N) : q ∈ primesUpTo2 N :=
  Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hN hq)))

private theorem mass_primesUpTo_le (N : ℕ) : mass2 (primesUpTo2 N) ≤ ((N + 1) * N : ℕ) := by
  unfold mass2
  have hq : ∀ q ∈ primesUpTo2 N, Real.log (q : ℕ) ≤ N := fun q hq => by
    have h1 : (q : ℕ) ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_subtype.1 hq))
    have h2 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h3 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
    linarith [Real.log_le_sub_one_of_pos h2]
  have hc : (primesUpTo2 N).card ≤ N + 1 := by
    exact (Finset.card_subtype Nat.Prime (Finset.range (N + 1))).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  calc ∑ q ∈ primesUpTo2 N, Real.log (q : ℕ) ≤ ∑ _q ∈ primesUpTo2 N, (N : ℝ) := Finset.sum_le_sum hq
    _ = (primesUpTo2 N).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1) * N : ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

end BoundLemmas

section importedCharts

private def independentParameterFieldOfSize (X : GaussianRayAgreement) {g : ℕ} (hX : X.Size2 g) : IndependentParameterField :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := Field.Sized2.indep hX }

private def extendedIndependentField (X : GaussianRayAgreement) {g : ℕ} (hX : X.Size2 g) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁] :
    IndependentParameterField :=
  { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K K₁ ∘ X.y,
    indep := (Field.Sized2.indep hX).map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective }

private theorem constant_mem_base_field (X : GaussianRayAgreement) {g : ℕ} (hX : X.Size2 g) (k : X.γ) : X.c k ∈ X.κ := by
  rw [Field.Sized2.base hX]
  exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩

private theorem derivation_on_generator_zero_or_one (X : GaussianRayAgreement) {g : ℕ} (hX : X.Size2 g) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    X.D a (X.y i) = 0 ∨ X.D a (X.y i) = 1 := by
  rcases i with i | i
  · exact Or.inl (X.vertical a _ (constant_mem_base_field X hX (X.j i)))
  · change X.D a (X.T i) = 0 ∨ X.D a (X.T i) = 1
    rw [X.dual]
    split_ifs <;> simp

private theorem tower_derivation_on_generator_zero_or_one (X : GaussianRayAgreement) {g : ℕ} (hX : X.Size2 g) {K₁ : Type} [Field K₁] [CharZero K₁]
    [Algebra X.K K₁] (𝒯 : TowerConstants2 X.K K₁ X.s) (hO : TowerMatchesFrame X 𝒯) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    𝒯.D a (algebraMap X.K K₁ (X.y i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.y i)) = 1 := by
  rcases i with i | i
  · exact Or.inl (𝒯.vertical a _ (hO.1 ▸ constant_mem_base_field X hX (X.j i)))
  · change 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 1
    rw [← hO.2, 𝒯.dual]
    split_ifs <;> simp

end importedCharts

section Bounds

private theorem cutoff_growth_iterate_bounds {G : ℕ → ℕ} (hG : Good G) {g n N c γ : ℕ} (hn : n ≤ g) (hN : N ≤ G g) (hc : c ≤ G g)
    (hγ : γ ≤ g) : 4 * n * (g + 1) ≤ G^[4] g ∧
      4 * (g + 1) * (n * ((N + 1) * N) + G (n + N + c) + G g) ≤ G^[99] g ∧ 8 * (g + 1) * (G g * γ) ≤ G^[99] g := by
  have relativeMass : n ≤ G^[0] g := hn
  have g1 : g + 1 ≤ G^[1] g := hG.lowerTail g
  have hEightLeIterateTwo : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
  have hN1 : N ≤ G^[1] g := hN
  have hc1 : c ≤ G^[1] g := hc
  have hGOne : G g ≤ G^[1] g := le_rfl
  have oneUnitWitt : 1 ≤ G^[1] g := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 4 * n ≤ G^[3] g := hG.val_prod_le_add (by omega : 4 ≤ G^[2] g) (hG.up relativeMass (by norm_num))
    exact hG.val_prod_le_add h1 (hG.up g1 (by norm_num))
  · have a1 : N + 1 ≤ G^[2] g := hG.val_add_le hN1 oneUnitWitt
    have a2 : (N + 1) * N ≤ G^[3] g := hG.val_prod_le_add a1 (hG.up hN1 (by norm_num))
    have a3 : n * ((N + 1) * N) ≤ G^[4] g := hG.val_prod_le_add (hG.up relativeMass (by norm_num)) a2
    have b1 : n + N ≤ G^[2] g := hG.val_add_le (hG.up relativeMass (by norm_num)) hN1
    have b2 : n + N + c ≤ G^[3] g := hG.val_add_le b1 (hG.up hc1 (by norm_num))
    have s1 : n * ((N + 1) * N) + G (n + N + c) ≤ G^[5] g := hG.val_add_le a3 (hG.growth_le_step b2)
    have s2 : n * ((N + 1) * N) + G (n + N + c) + G g ≤ G^[6] g := hG.val_add_le s1 (hG.up hGOne (by norm_num))
    have f1 : 4 * (g + 1) ≤ G^[3] g := hG.val_prod_le_add (by omega) (hG.up g1 (by norm_num))
    exact hG.up (hG.val_prod_le_add (hG.up f1 (by norm_num)) s2) (by norm_num)
  · have e1 : 8 * (g + 1) ≤ G^[3] g := hG.val_prod_le_add hEightLeIterateTwo (hG.up g1 (by norm_num))
    have e2 : G g * γ ≤ G^[2] g := hG.val_prod_le_add hGOne (hG.up (hγ.trans (le_refl (G^[0] g))) (by norm_num))
    exact hG.up (hG.val_prod_le_add e1 (hG.up e2 (by norm_num))) (by norm_num)

private theorem cutoff_estimate {g n N γ L Gg MainReduction3 W : ℕ} {J m S : ℝ} (hn : 4 * n * (g + 1) ≤ L)
    (hc : 4 * (g + 1) * (n * ((N + 1) * N) + MainReduction3 + Gg) ≤ W) (hγ : 8 * (g + 1) * (Gg * γ) ≤ W) (hDvdJ : (W : ℝ) ≤ J)
    (hW : 0 < W) (hm : m ≤ ((N + 1) * N : ℕ)) (hS : W * S ≤ γ * (2 * J)) :
    n * (m + J / (L + 1)) + MainReduction3 + Gg * (1 + S) ≤ J / (g + 1) := by
  have hIndexJ : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hDvdJ
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  rw [le_div_iff₀ hg]
  have hn' : (4 * n * (g + 1) : ℝ) ≤ L + 1 := by
    have : ((4 * n * (g + 1) : ℕ) : ℝ) ≤ L := by exact_mod_cast hn
    push_cast at this
    linarith
  have k1_2 : n * (J / (L + 1)) * (g + 1) ≤ J / 4 := by
    have hx : 0 ≤ J / (L + 1) := div_nonneg hIndexJ hL.le
    have hxL : J / (L + 1) * (L + 1) = J := div_mul_cancel₀ J hL.ne'
    nlinarith [mul_le_mul_of_nonneg_left hn' hx]
  have hc' : (4 * (g + 1) * (n * ((N + 1) * N) + MainReduction3 + Gg) : ℝ) ≤ W := by exact_mod_cast hc
  have hm' : n * m ≤ n * ((N + 1) * N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)
    push_cast at this
    exact this
  have k2 : (n * m + MainReduction3 + Gg) * (g + 1) ≤ J / 4 := by nlinarith
  have hγ' : (8 * (g + 1) * (Gg * γ) : ℝ) ≤ W := by exact_mod_cast hγ
  have hLower8 : Gg * S * (g + 1) ≤ J / 4 := by
    have h1 : W * (Gg * S * (g + 1)) ≤ W * (J / 4) := by
      have h2 : W * (Gg * S * (g + 1)) ≤ (Gg : ℝ) * (g + 1) * (γ * (2 * J)) := by
        have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ Gg * (g + 1))
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hγ' hIndexJ]
    exact le_of_mul_le_mul_left h1 hW'
  nlinarith

end Bounds

theorem cutoff_reduction_holds : CutoffBoundOfGrowth := by
  classical
  intro hDAux6 G G' hL hS hV hC hE hF hSB X g J K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n shiftDerivation B _ u hReduction9 hO hD hgen hcard hx hu hlj
    F _ _ z hz hzSpec4 a b
  have hG : Good G := hL.1
  obtain ⟨hX, -, g', hg', hPolyBound, -⟩ := id hReduction9
  have hConstLe := Field.Sized2.card_le hX
  have deep : ∀ k ≤ 96, X.StronglyAdmissible G (G^[k] g) J := fun k hk =>
    hDAux6 G G' X g _ k J hG (hG.le_growth_iterate k g) le_rfl (fun b _ => hL.le le_rfl (by omega)) hReduction9
  have hgLe : g ≤ G g := (hG.lowerTail g).le
  have hGLePow : ∀ {k : ℕ}, 1 ≤ k → G g ≤ G^[k] g := fun hk => hG.iterate_growth_le_tower (i := 1) hk le_rfl
  set Y := algebraMap X.K K₁ ∘ X.y with hY
  let E₁ := extendedIndependentField X hX K₁
  obtain ⟨hMAux8, hResult2, -, -, -, -, -, hDerivationAux, -⟩ := hS
  have hAlgMem3 : ∀ {k : ℕ} (y : K₁), k ≤ 4 → AlgOfSize2 (G^[k] g) Y y → y ∈ z.A := fun y hk hy =>
    hz y (alg_of_size_mono2 (hL.le le_rfl (by omega)) hy)
  have hContains2 : ContainsAlgebraicElementsOfSize (G g) Y z := fun y hy => hz y (alg_of_size_mono2 (hL.le (i := 1) le_rfl (by norm_num)) hy)
  have hGraded10 : ∀ c, E₁.StructuralData (G g) fun i => 𝒯.D c (E₁.y i) := fun c =>
    gradedFamily_of_unit_derivatives E₁ (𝒯.D c) (by have := hG.lowerTail g; omega) (by simp only [E₁, extendedIndependentField]; omega) (tower_derivation_on_generator_zero_or_one X hX 𝒯 hO c)
  have hDerivAlg2 : ∀ c y, AlgOfSize2 (G g) Y y → AlgOfSize2 (G^[2] g) Y (𝒯.D c y) := fun c y hy =>
    hDerivationAux E₁ (G g) (𝒯.D c) y (hGraded10 c) hy
  obtain ⟨n', B', _, t, u', A, hn', hli, hA, hfr⟩ := hC X g K₁ 𝒯 K₀ μ ι x n shiftDerivation B u hX hO hgen hcard hx hu hlj
  have hnLe : n' ≤ g := by omega
  obtain ⟨Φ, N, hNBound, hNG, hFewOpt, hPhi, hExp⟩ := hE X g K₁ 𝒯 hX hO
  obtain ⟨e, he, hUpperEstimate⟩ := hF X (primesUpTo2 N) Φ (G^[4] g) J (deep 4 (by norm_num))
    ⟨hFewOpt.1.trans (hGLePow (by norm_num)), fun f hf => alg_of_size_mono2 (hGLePow (by norm_num)) (hFewOpt.2 f hf)⟩ hPhi
  let E₀ := independentParameterFieldOfSize X hX
  have evalFour : X.Admissible4 (G^[4] g) (G^[4] g) J := (hV X _ J).1 (deep 4 (by norm_num))
  have hImageEq2 : X.Admissible4 (G^[3] g) (G (G^[3] g)) J :=
    ⟨(deep 3 (by norm_num)).1, (deep 3 (by norm_num)).2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact evalFour.2.2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact evalFour.2.2.2⟩
  have hDerivFamily : ∀ c, E₀.StructuralData (G g) fun i => X.D c (E₀.y i) := fun c =>
    gradedFamily_of_unit_derivatives E₀ (X.D c) (by have := hG.lowerTail g; omega) (by simp only [E₀, independentParameterFieldOfSize]; omega) (derivation_on_generator_zero_or_one X hX c)
  have hLogDerivAlg : ∀ f ∈ Φ, ∀ c, AlgOfSize2 (G^[3] g) X.y (X.D c f / f) := fun f hf c => by
    have h1 : AlgOfSize2 (G g) E₀.y f := hFewOpt.2 f hf
    have h2 := hDerivationAux E₀ (G g) (X.D c) f (hDerivFamily c) h1
    have h3 := (hMAux8 E₀ (G g) f f h1 h1).2.2.2.1
    rw [div_eq_mul_inv]
    exact (hMAux8 E₀ (G (G g)) _ _ h2 h3).2.1
  have mulVec_mem_of_mem_product : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf =>
    evalFour.2.2.2 f (alg_of_size_mono2 (hGLePow (by norm_num)) (hFewOpt.2 f hf))
  have hLogDerivMem5 : ∀ f ∈ Φ, ∀ c, X.D c f / f ∈ X.z.A := fun f hf c =>
    evalFour.2.2.2 _ (alg_of_size_mono2 (hG.iterate_growth_le_tower (by norm_num) le_rfl) (hLogDerivAlg f hf c))
  have hfNeZero2 : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ =>
    ((hV X _ J).2 hImageEq2 φ (alg_of_size_mono2 (hGLePow (by norm_num)) (hFewOpt.2 φ φ.2))).1 (hPhi φ φ.2)
  have hzf : ∀ f ∈ Φ, z.val (algebraMap X.K K₁ f) = (X.z.val f : F) := fun f hf => hzSpec4 f (mulVec_mem_of_mem_product f hf)
  have hFirstMoment : ∀ f ∈ Φ, ∀ c, z.val (𝒯.D c (algebraMap X.K K₁ f) / algebraMap X.K K₁ f) =
      (X.z.val (X.D c f / f) : F) := fun f hf c => by
    rw [hD, ← map_div₀]
    exact hzSpec4 _ (hLogDerivMem5 f hf c)
  have hUnitAlg : ∀ β k, AlgOfSize2 (G g) Y (u' β k) := fun β k => alg_of_size_mono2 hgLe ((hA β).2 k).2.1
  have hUnitInvAlg : ∀ β k, AlgOfSize2 (G g) Y (u' β k)⁻¹ := fun β k =>
    (hMAux8 E₁ g _ _ ((hA β).2 k).2.1 ((hA β).2 k).2.1).2.2.2.1
  have hProdLe : ∀ β l k, AlgOfSize2 (G g) Y (A β l k) := fun β l k => ((hA β).2 k).2.2.1 l
  have hdBound : ∀ β, AlgOfSize2 (G^[2] g) Y (A β).det := fun β =>
    (hResult2 E₁ (G g) (Fin n')).2 (A β) (by rw [Fintype.card_fin]; omega) fun l k => hProdLe β l k
  have hDetInvAlg : ∀ β, AlgOfSize2 (G^[3] g) Y (A β).det⁻¹ := fun β => (hMAux8 E₁ _ _ _ (hdBound β) (hdBound β)).2.2.2.1
  let Datum2 : Matrix (Fin X.s) (Fin n') K₁ := fun c l => 𝒯.D c (ι (x (t l)))
  have hDNe : ∀ c l, AlgOfSize2 (G^[2] g) Y (Datum2 c l) := fun c l => hDerivAlg2 c _ (alg_of_size_mono2 hgLe (hx (t l)))
  obtain ⟨I₀, hI₀⟩ := exists_det_submatrix_ne_zero_of_mul_vec Datum2 (eq_zero_of_rows_linearIndependent hli)
  have hδ : AlgOfSize2 (G^[3] g) Y (Datum2.submatrix I₀ id).det :=
    (hResult2 E₁ (G^[2] g) (Fin n')).2 _ (by rw [Fintype.card_fin]; have := hG.le_growth_iterate 2 g; omega)
      fun i j => hDNe _ _
  have hDetInv : AlgOfSize2 (G^[4] g) Y (Datum2.submatrix I₀ id).det⁻¹ := (hMAux8 E₁ _ _ _ hδ hδ).2.2.2.1
  have hMemAlgebra : ∀ β l k, A β l k ∈ z.A := fun β l k => hAlgMem3 (k := 1) _ (by norm_num) (hProdLe β l k)
  have hCoeffMem22 : ∀ c l, Datum2 c l ∈ z.A := fun c l => hAlgMem3 _ (by norm_num) (hDNe c l)
  let hzPrimeBound : Matrix (Fin X.s) (Fin n') F := Datum2.map z.val
  have hDz : (hzPrimeBound.submatrix I₀ id).det ≠ 0 := by
    have h := val_det7 z (Datum2.submatrix I₀ id) fun i j => hCoeffMem22 _ _
    rw [show hzPrimeBound.submatrix I₀ id = (Datum2.submatrix I₀ id).map z.val from rfl, ← h]
    exact val_ne_zero_of_inv_mem z hI₀ (hAlgMem3 _ (by norm_num) hδ) (hAlgMem3 _ le_rfl hDetInv)
  let hDecomp8 : Matrix (Fin X.s) (Fin X.s) F := (Rat.castHom F).mapMatrix e
  have heF : hDecomp8.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).2 he
  let M := hDecomp8 * hzPrimeBound
  have hM : ∀ v, M *ᵥ v = 0 → v = 0 := fun v hWitness =>
    eq_zero_of_submatrix_det_ne_zero hDz v
      (Matrix.eq_zero_of_mulVec_eq_zero heF (by rw [Matrix.mulVec_mulVec]; exact hWitness))
  obtain ⟨I, hI⟩ := exists_det_submatrix_ne_zero_of_mul_vec M hM
  let ℓ : B' → Matrix (Fin n') (Fin n') F := fun β i k => ∑ c, hDecomp8 (I i) c * z.val (𝒯.D c (u' β k) / u' β k)
  have hℓ : ∀ β, ℓ β = M.submatrix I id * (A β).map z.val := by
    intro β
    ext i k
    have hWitness : ∀ c, z.val (𝒯.D c (u' β k) / u' β k) = ∑ l, hzPrimeBound c l * z.val (A β l k) := by
      intro c
      rw [((hA β).2 k).2.2.2 c, val_sum4 z _ _ fun l _ => z.A.mul_mem (hCoeffMem22 c l) (hMemAlgebra β l k)]
      exact Finset.sum_congr rfl fun l _ => val_mul24 z (hCoeffMem22 c l) (hMemAlgebra β l k)
    simp only [ℓ, M, hWitness, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
  have hDetEq6 : ∀ β, (ℓ β).det = (M.submatrix I id).det * z.val (A β).det := fun β => by
    rw [hℓ, Matrix.det_mul, val_det7 z (A β) (hMemAlgebra β)]
  have hNotDvd3 : ∀ β k, LocalCoefficientRepresentationBounds N (z.val (u' β k)) (fun i => ℓ β i k) (fun φ : Φ => ((X.z.val φ : ℚ) : F))
      fun (φ : Φ) i => (((e *ᵥ X.row X.D φ) (I i) : ℚ) : F) := by
    intro β k
    have hx' := hExp F z hContains2 (u' β k) ((hA β).2 k).2.1
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((X.z.val φ : ℚ) : F) :=
      funext fun φ => hzf φ φ.2
    have hm : (fun (φ : Φ) c => z.val (𝒯.D c (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) =
        fun (φ : Φ) c => ((X.z.val (X.D c φ / φ) : ℚ) : F) := funext fun φ => funext fun c => hFirstMoment φ φ.2 c
    rw [hf, hm] at hx'
    refine kernelSeriesExpansion_of_linear_combo hx' (fun i c => hDecomp8 (I i) c) (fun i => rfl) fun φ i => ?_
    simp only [Matrix.mulVec, dotProduct, GaussianRayAgreement.row, hDecomp8, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.cast_sum,
      Rat.cast_mul, Rat.coe_castHom]
  obtain ⟨a', b', h1⟩ := hfr F z hContains2 a b
  have hsum := hSB n' N F B' Φ (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) ℓ (M.submatrix I id).det
    (fun φ => X.z.val φ) (fun φ i => (e *ᵥ X.row X.D φ) (I i)) (primesUpTo2 N)
    (mass2 (primesUpTo2 N) + J / ((G^[4] g : ℕ) + 1)) hNBound hI
    (fun β => ⟨val_ne_zero_of_inv_mem z (hA β).1 (hAlgMem3 _ (by norm_num) (hdBound β)) (hAlgMem3 _ (by norm_num) (hDetInvAlg β)),
      fun k => val_ne_zero_of_inv_mem z ((hA β).2 k).1 (hAlgMem3 (k := 1) _ (by norm_num) (hUnitAlg β k))
        (hAlgMem3 (k := 1) _ (by norm_num) (hUnitInvAlg β k)), (hDetEq6 β).symm⟩)
    hfNeZero2 (mem_primesUpTo_of_dvd hNBound) (rationalRowEstimates_reindex hUpperEstimate I) hNotDvd3 a' b'
  rw [Fintype.card_coe] at hsum
  have hS' : (G' g' : ℝ) * ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ card X.γ * (2 * J) := by
    rw [Finset.mul_sum]
    calc ∑ k, (G' g' : ℝ) * ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ ∑ _k : X.γ, 2 * J :=
          Finset.sum_le_sum fun k _ => by
            rw [hzSpec4 _ (X.mem.1 k)]
            have := hPolyBound.2 k
            nlinarith [ht_rat_cast_le_twice (F := F) (X.z.val (X.c k)), (Nat.cast_nonneg (α := ℝ) (G' g'))]
      _ = card X.γ * (2 * J) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  obtain ⟨forall_level_iff, hPrimeLevel, three_dvd_admissible_level⟩ := cutoff_growth_iterate_bounds hG hnLe hNG hFewOpt.1 (show card X.γ ≤ g by omega)
  have hW : G^[99] g ≤ G' g' := (hG.iterate_growth_le_tower le_rfl hg').trans (hL.2 g')
  have hWPos : 0 < G' g' := by have := hG.add_le_iterate 99 g; omega
  have key := cutoff_estimate forall_level_iff (hPrimeLevel.trans hW) (three_dvd_admissible_level.trans hW) hPolyBound.1 hWPos (mass_primesUpTo_le N) hS'
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have k1_2 := mul_le_mul_of_nonneg_left key hd
  have k2 : (finrank ℚ F : ℝ) * (n' * (mass2 (primesUpTo2 N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card)) +
      finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) =
      finrank ℚ F * (n' * (mass2 (primesUpTo2 N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card) +
        G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) := by ring
  linarith

end ArithmeticCore.V.Main7.Compatibility
