/- Reading edition
Combines specialization and extension hypotheses with algebraic size estimates to transfer
logarithmic derivative rows through a coordinate embedding and restrict invertible
matrices.
-/

module
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
public import P.Vojta.P.PrimeNormalizationAndRowTransforms
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.Main7.Compatibility.RationalRowTransformBound
open StatementData MvPolynomial Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Compatibility ArithmeticCore.V.AbcCriteria.Compatibility.RationalRowNormalization
open Fintype (card)

section Values
variable {K : Type} [Field K] (z : RationalPoint2 K ℚ)

theorem val_eq_hom_of_mem10 {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [RationalPoint2.val, hx]

theorem mem_and_val_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem10 z hx, val_eq_hom_of_mem10 z hy, val_eq_hom_of_mem10 z (add_mem hx hy), ← map_add]
  rfl

theorem mem_and_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem10 z hx, val_eq_hom_of_mem10 z hy, val_eq_hom_of_mem10 z (mul_mem hx hy), ← map_mul]
  rfl

theorem val_sub13 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [val_eq_hom_of_mem10 z hx, val_eq_hom_of_mem10 z hy, val_eq_hom_of_mem10 z (sub_mem hx hy), ← map_sub]
  rfl

theorem val_int_cast3 (k : ℤ) : z.val (k : K) = k := by
  rw [val_eq_hom_of_mem10 z (intCast_mem _ k)]
  have h : (⟨(k : K), intCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [h, map_intCast]

theorem val_zero2 : z.val (0 : K) = 0 := by simpa using val_int_cast3 z 0

theorem val_one2 : z.val (1 : K) = 1 := by simpa using val_int_cast3 z 1

theorem inv_mem_and_val_inv_of_val_ne_zero (hl : InvMemOfValNeZero z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hl x hx h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (val_zero2 z)
  refine ⟨hi, eq_inv_of_mul_eq_one_right ?_⟩
  rw [← mem_and_val_mul z hx hi, mul_inv_cancel₀ hx0, val_one2]

theorem div_mem_and_val_div_of_val_ne_zero (hl : InvMemOfValNeZero z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, hWitness⟩ := inv_mem_and_val_inv_of_val_ne_zero z hl hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, ← hWitness]
  exact ⟨mul_mem hx hi, mem_and_val_mul z hx hi⟩

theorem zpow_mem_and_val_zpow_of_val_ne_zero (hl : InvMemOfValNeZero z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) (k : ℤ) :
    x ^ k ∈ z.A ∧ z.val (x ^ k) = z.val x ^ k := by
  have hPowBound8 : ∀ n : ℕ, x ^ n ∈ z.A ∧ z.val (x ^ n) = z.val x ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by simp, by simpa using val_one2 z⟩
    | succ n ih => exact ⟨by simpa [pow_succ] using mul_mem ih.1 hx,
          by rw [pow_succ, mem_and_val_mul z ih.1 hx, ih.2, pow_succ]⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hPowBound8 n
  · have hn : z.val (x ^ n) ≠ 0 := by rw [(hPowBound8 n).2]; exact pow_ne_zero n h
    obtain ⟨hi, hWitness⟩ := inv_mem_and_val_inv_of_val_ne_zero z hl (hPowBound8 n).1 hn
    rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast, ← (hPowBound8 n).2]
    exact ⟨hi, hWitness⟩

end Values

section TranscendenceBasisAlgSize
variable {G : ℕ → ℕ}

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

theorem size_mono24 {X : GaussianRayAgreement} {g g' : ℕ} (h : X.Size2 g) (hg : g ≤ g') : X.Size2 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_of_size_mono2 (h.size.1 j) hg,
    fun l => alg_of_size_mono2 (h.size.2.1 l) hg, fun i => alg_of_size_mono2 (h.size.2.2 i) hg⟩

def independentParameterField (X : GaussianRayAgreement) (h : AlgebraicIndependent ℚ X.y) : IndependentParameterField :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := h }

theorem alg_of_size_intCast2 (sz : Size2.BoxEstimates G) {X : GaussianRayAgreement} {g : ℕ} (hX : X.Size2 g) {x : X.K} (hx : AlgOfSize2 g X.y x)
    (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : AlgOfSize2 (G g) X.y (m : X.K) :=
  (sz.1 (independentParameterField X hX.indep) g x x hx hx).2.2.2.2.2 m hm

theorem alg_of_size_div (sz : Size2.BoxEstimates G) (hG : Good G) {X : GaussianRayAgreement} {g : ℕ} (hX : X.Size2 g) {a b : X.K}
    (ha : AlgOfSize2 g X.y a) (hb : AlgOfSize2 g X.y b) : AlgOfSize2 (G (G g)) X.y (a / b) := by
  have hi := (sz.1 (independentParameterField X hX.indep) g b b hb hb).2.2.2.1
  have ha' := alg_of_size_mono2 ha (hG.lowerTail g).le
  rw [div_eq_mul_inv]
  exact (sz.1 (independentParameterField X (hX.indep)) (G g) a b⁻¹ ha' hi).2.1

theorem alg_of_size_one_add (sz : Size2.BoxEstimates G) (hG : Good G) {X : GaussianRayAgreement} {g : ℕ} (hX : X.Size2 g) {a : X.K}
    (ha : AlgOfSize2 g X.y a) : AlgOfSize2 (G (G g)) X.y (1 + a) := by
  have h1 := alg_of_size_intCast2 sz hX ha 1 (by simpa using Nat.one_le_two_pow)
  have ha' := alg_of_size_mono2 ha (hG.lowerTail g).le
  have h := (sz.1 (independentParameterField X hX.indep) (G g) _ a h1 ha').1
  rw [Int.cast_one] at h
  exact h

theorem alg_of_size_coord_derivation (sz : Size2.BoxEstimates G) (hG : Good G) {X : GaussianRayAgreement} {g : ℕ} (hX : X.Size2 g) (a : Fin X.s) {x : X.K}
    (hx : AlgOfSize2 g X.y x) : AlgOfSize2 (G (G g)) X.y (X.D a x) := by
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hX.card_le
    omega
  have hgLe := (hG.lowerTail g).le
  refine (sz.2.2.2.2.2.2.2.1 (independentParameterField X hX.indep) (G g) (X.D a) x ⟨hcard.trans hgLe, hcard.trans hgLe, fun i => ?_⟩
    (alg_of_size_mono2 hx hgLe))
  rcases i with k | t
  · have hc : X.c (X.j k) ∈ X.κ := by
      rw [hX.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    have h0 : X.D a (X.y (.inl k)) = ((0 : ℤ) : X.K) := by
      simpa [GaussianRayAgreement.y] using X.vertical a _ hc
    show AlgOfSize2 (G g) X.y (X.D a (X.y (.inl k)))
    rw [h0]
    exact alg_of_size_intCast2 sz hX hx 0 (by simp)
  · have h1 : X.D a (X.y (.inr t)) = ((if a = t then 1 else 0 : ℤ) : X.K) := by
      simp only [GaussianRayAgreement.y, Sum.elim_inr, X.dual]
      split_ifs <;> simp
    show AlgOfSize2 (G g) X.y (X.D a (X.y (.inr t)))
    rw [h1]
    exact alg_of_size_intCast2 sz hX hx _ (by split_ifs <;> simp [Nat.one_le_two_pow])

theorem alg_of_size_log_derivative (sz : Size2.BoxEstimates G) (hG : Good G) {X : GaussianRayAgreement} {g : ℕ} (hX : X.Size2 g) (a : Fin X.s) {x : X.K}
    (hx : AlgOfSize2 g X.y x) : AlgOfSize2 (G^[4] g) X.y (X.D a x / x) :=
  alg_of_size_div sz hG (size_mono24 hX ((hG.lowerTail g).le.trans (hG.lowerTail (G g)).le)) (alg_of_size_coord_derivation sz hG hX a hx)
    (alg_of_size_mono2 hx ((hG.lowerTail g).le.trans (hG.lowerTail (G g)).le))

theorem bounded_monomial_one_of_total_degree_le {σ : Type} {g : ℕ} (s : σ →₀ ℕ) (hs : (monomial s (1 : ℤ)).totalDegree ≤ g) :
    Bounded2 g (monomial s (1 : ℤ)) :=
  ⟨hs, by
    classical
    simp [support_monomial, coeff_monomial, Nat.one_le_two_pow]⟩

theorem alg_of_size_div_zpow (sz : Size2.BoxEstimates G) {X : GaussianRayAgreement} {g : ℕ} (hX : X.Size2 g) {f y : X.K} (hf : AlgOfSize2 g X.y f)
    (hy : AlgOfSize2 g X.y y) (hy0 : y ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) : AlgOfSize2 (G g) X.y (f / y ^ k) := by
  have hq : QuotOfSize2 g ![f, y] (f / y ^ k) := by
    refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat, MvPolynomial.X 1 ^ k.toNat, ?_, ?_,
      ?_, ?_⟩
    · rw [X_pow_eq_monomial, MvPolynomial.X, monomial_mul_monomial, one_mul]
      refine bounded_monomial_one_of_total_degree_le _ ?_
      rw [← one_mul (1 : ℤ), ← monomial_mul_monomial, ← MvPolynomial.X, ← X_pow_eq_monomial]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      omega
    · rw [X_pow_eq_monomial]
      refine bounded_monomial_one_of_total_degree_le _ ?_
      rw [← X_pow_eq_monomial, totalDegree_X_pow]
      omega
    · show aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat) ≠ 0
      rw [map_pow, aeval_X]
      exact pow_ne_zero _ hy0
    · have hk' : y ^ k = y ^ k.toNat / y ^ (-k).toNat := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hy0]
        congr 1
        omega
      have he : aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat : MvPolynomial (Fin 2) ℤ) * (f / y ^ k) =
          aeval ![f, y] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat : MvPolynomial (Fin 2) ℤ) := by
        rw [map_mul, map_pow, map_pow, aeval_X, aeval_X]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hk']
        field_simp
      exact he
  exact (sz.2.1 (independentParameterField X hX.indep) g (Fin 2)).1 ![f, y] _ (Fin.forall_fin_two.2 ⟨hf, hy⟩) hq

end TranscendenceBasisAlgSize

section JetIndex

def stageFactor {s s' : ℕ} (e : Fin s ↪ Fin s') : Matrix (Fin s') (Fin s) ℚ := Matrix.of fun b a => if b = e a then 1 else 0

theorem embedding_matrix_transpose_mul_self {s s' : ℕ} (e : Fin s ↪ Fin s') : (stageFactor e)ᵀ * stageFactor e = 1 := by
  ext a c
  simp [stageFactor, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
  split_ifs <;> simp_all

theorem row_map_of_differential_extension (ext : LogJacobianBounds.DerivationBasisExtensionality) {X X' : GaussianRayAgreement} (ε : X.Extension3 X') (f : X.K)
    (hf : ∀ a, X.D a f / f ∈ X.z.A) : X'.row X'.D (ε.j f) = stageFactor ε.e *ᵥ X.row X.D f := by
  funext b
  have chain := derivation_map_eq_basis_sum ext X.κ X'.κ X.T X.basis X.D X.vertical X.dual ε.j ε.const (X'.D b) (X'.vertical b) f
  simp only [← ε.coord, X'.dual] at chain
  simp only [GaussianRayAgreement.row, mulVec, dotProduct, stageFactor, Matrix.of_apply]
  by_cases hb : ∃ a, b = ε.e a
  · obtain ⟨a, rfl⟩ := hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if ε.e a = ε.e a' then (1 : M) else 0) * v a' = v a :=
      fun v => by simp [ε.e.injective.eq_iff]
    rw [hs, chain, hs, ← map_div₀, (ε.val _ (hf a)).2]
  · simp only [not_exists] at hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if b = ε.e a' then (1 : M) else 0) * v a' = 0 :=
      fun v => Finset.sum_eq_zero fun a' _ => by simp [hb a']
    rw [hs, chain, hs, zero_div, val_zero2]

theorem exists_invertible_row_transform_restriction {s s' : ℕ} (ι : Fin s ↪ Fin s') (e' : Matrix (Fin s') (Fin s') ℚ) (hOneLeE4 : e'.det ≠ 0) :
    ∃ (e : Matrix (Fin s) (Fin s) ℚ) (σ : Fin s → Fin s'), e.det ≠ 0 ∧
      ∀ v : Fin s → ℚ, ∀ a, (e *ᵥ v) a = (e' *ᵥ (stageFactor ι *ᵥ v)) (σ a) := by
  obtain ⟨σ, hσ⟩ := exists_nonsingular_row_minor_of_left_inverse (e' * stageFactor ι) ((stageFactor ι)ᵀ * e'⁻¹) (by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hOneLeE4), embedding_matrix_transpose_mul_self])
  exact ⟨_, σ, hσ, fun v a => by rw [Matrix.mulVec_mulVec]; rfl⟩

end JetIndex

section Bounds
variable {G G₁ H G' : ℕ → ℕ}

theorem iterate_le_two_stage_lift (hA : TwoStageLift G G₁ H G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  ((hA.1.1.iterate_growth_le_tower hi le_rfl).trans ((hA.1.2 b).trans (hA.2.1 b))).trans
    (Lift.le hA.2.2 (i := 1) le_rfl (by norm_num))

theorem quadratic_mul_growth_add_two_le_iterate (hA : TwoStageLift G G₁ H G') (g : ℕ) : 4 * g * (g + 1) * G g + 1 + 1 ≤ H^[7] g := by
  have hH := hA.2.2.1
  have hGH : G g ≤ H^[2] g := ((hA.1.1.iterate_growth_le_tower (i := 1) (j := 99) (by norm_num) le_rfl).trans
    ((hA.1.2 g).trans (hA.2.1 g))).trans (hH.iterate_growth_le_tower (i := 1) (j := 2) (by norm_num) le_rfl)
  have h4 : 4 ≤ H^[2] g := (by norm_num : 4 ≤ 1000).trans (hH.thousand_le_iterate g)
  have hg1 : g + 1 ≤ H^[2] g := (hH.lowerTail g).trans_le (hH.iterate_growth_le_tower (i := 1) (j := 2) (by norm_num) le_rfl)
  have one : ∀ i, 1 ≤ i → 1 ≤ H^[i] g := fun i hi => le_trans (by omega) (hH.add_le_iterate i g)
  have a1 := hH.val_prod_le_add h4 (hH.up (i := 0) (j := 2) le_rfl (by norm_num))
  have a2 := hH.val_prod_le_add a1 (hH.up hg1 (by norm_num : 2 ≤ 3))
  have a3 := hH.val_prod_le_add a2 (hH.up hGH (by norm_num : 2 ≤ 4))
  exact hH.val_add_le (hH.val_add_le a3 (one 5 (by norm_num))) (one 6 (by norm_num))

theorem one_add_mul_double_succ_le_growth_iterate (hG : Good G) {c R b : ℕ} (hc : c ≤ b) (hR : R ≤ b) : 1 + c * (R + R + 1) ≤ G^[4] b := by
  have one : ∀ i, 1 ≤ i → 1 ≤ G^[i] b := fun i hi => le_trans (by omega) (hG.add_le_iterate i b)
  have a1 := hG.val_add_le (i := 0) hR hR
  have a2 := hG.val_add_le a1 (one 1 le_rfl)
  have a3 := hG.val_prod_le_add (hG.up (i := 0) (j := 2) hc (by norm_num)) a2
  exact hG.val_add_le (one 3 (by norm_num)) a3

end Bounds

end ArithmeticCore.V.Main7.Compatibility.RationalRowTransformBound

namespace ArithmeticCore.V.Main7.Compatibility
open StatementData Matrix ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Compatibility
open ArithmeticCore.V.AbcCriteria.Compatibility.RationalRowNormalization RationalRowTransformBound

theorem row_transfer_of_two_stage_lift : RationalRowTransformReduction := by
  intro mono ext _ level G G₁ H G' hA sz values free adj X E Φ g J hD hΦ h0
  classical
  have hG : Good G := hA.1.1
  have hH : Good H := hA.2.2.1
  have hIndexJ : 0 ≤ J := by
    obtain ⟨g', -, hs, -⟩ := hD.2.2
    exact (Nat.cast_nonneg _).trans hs.1
  have hXG : X.StronglyAdmissible G (G g) J := mono G G' X g (G g) 1 J hG (hG.lowerTail g).le le_rfl
        (fun b _ => iterate_le_two_stage_lift hA (by norm_num) b) hD
  have hXFourth : X.StronglyAdmissible G (G^[4] g) J :=
    mono G G' X g (G^[4] g) 4 J hG (hG.le_growth_iterate 4 g) le_rfl (fun b _ => iterate_le_two_stage_lift hA (by norm_num) b) hD
  have hRG := (values X (G g) J).1 hXG
  have hVal2 := (values X g J).2 ⟨hD.1, hD.2.1, hRG.2.2.1, hRG.2.2.2⟩
  have hAX : ∀ x, AlgOfSize2 (G^[4] g) X.y x → x ∈ X.z.A := ((values X (G^[4] g) J).1 hXFourth).2.2.2
  have hAtomCount2 : ∀ f ∈ Φ, AlgOfSize2 g X.y f := hΦ.2
  have hMemX3 : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf => hAX f (alg_of_size_mono2 (hAtomCount2 f hf) (hG.le_growth_iterate 4 g))
  have hLogDerivMem6 : ∀ f ∈ Φ, ∀ a, X.D a f / f ∈ X.z.A := fun f hf a => hAX _ (alg_of_size_log_derivative sz hG hD.1 a (hAtomCount2 f hf))
  have hNonzero : ∀ f : Φ, X.z.val f ≠ 0 := fun f => (hVal2 f (hAtomCount2 f f.2)).1 (h0 f f.2)
  have hHeight : ∑ f : Φ, ht (X.z.val f) ≤ g * G g * J := by
    calc ∑ f : Φ, ht (X.z.val f) ≤ ∑ _f : Φ, (G g * J : ℝ) := Finset.sum_le_sum fun f _ => (hVal2 f (hAtomCount2 f f.2)).2.1
      _ = Φ.card * (G g * J) := by simp
      _ ≤ g * (G g * J) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ.1) (mul_nonneg (Nat.cast_nonneg _) hIndexJ)
      _ = g * G g * J := by ring
  obtain ⟨u, B, hu, hB⟩ := exists_padic_normalizer_and_bad_primes (4 * g * (g + 1) * G g + 1) fun f : Φ => X.z.val f
  obtain ⟨hLogLower, hBAux14, hGood⟩ := hB hNonzero
  have hTwoLe : 2 * (g + 1) * mass2 B ≤ J := by
    have hm0 : 0 ≤ mass2 B := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
    have h1 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * mass2 B ≤ 2 * (g * G g * J) := hBAux14.trans (by linarith)
    push_cast at h1
    have h2 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * (2 * (g + 1) * mass2 B) ≤
        ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (g + 1))]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hRBound3 := quadratic_mul_growth_add_two_le_iterate hA g
  have hHAux8 : X.StronglyAdmissible H (H^[7] g) J :=
    mono H G' X g (H^[7] g) 7 J hH (hH.le_growth_iterate 7 g) le_rfl (fun b _ => Lift.le hA.2.2 le_rfl (by norm_num)) hD
  have hut : ht ((u : ℕ) : ℚ) ≤ (H^[7] g : ℕ) * J := by
    rw [rat_ht_nat_cast_eq_log hu]
    have h2 : 2 * g * G g ≤ 4 * g * (g + 1) * G g := by nlinarith [Nat.zero_le (g * G g)]
    have h4 : 4 * g * (g + 1) * G g ≤ H^[7] g := by omega
    have h3 : ((2 * g * G g : ℕ) : ℝ) ≤ (H^[7] g : ℕ) := by exact_mod_cast h2.trans h4
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_right h3 hIndexJ]
  obtain ⟨X', ε, g₂, ⟨a₀, hva, -⟩, hg12, -, hD'⟩ :=
    adj X (H^[7] g) J Unit (fun _ => ((u : ℕ) : ℚ)) (by rw [Fintype.card_unit]; omega) (fun _ => hut) hHAux8
  have hgLeNext : g ≤ g₂ := (hH.le_growth_iterate 7 g).trans hg12
  have hX' : X'.Size2 g₂ := hD'.1
  have hWSize2 : AlgOfSize2 g₂ X'.y (X'.w (a₀ ())) := hX'.size.2.1 _
  have hyv : X'.z.val (X'.w (a₀ ())) = u := hva ()
  have hu0 : ((u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hy0 : X'.w (a₀ ()) ≠ 0 := fun h => by rw [h, val_zero2] at hyv; exact hu0 hyv.symm
  have hImageSize : ∀ f ∈ Φ, AlgOfSize2 g₂ X'.y (ε.j f) := fun f hf => alg_of_size_mono2 (ε.size g f (hAtomCount2 f hf)) hgLeNext
  set y := X'.w (a₀ ()) with hy
  set R := 4 * g * (g + 1) * G g + 1 with hR
  set S : Finset X'.K := insert (1 + y)
    ((Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R).image fun p : Φ × ℤ => ε.j p.1 / y ^ p.2) with hS
  have hFewOpt : IsAdmissible8 (G^[6] g₂) X'.y S := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hc : (Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R : Finset (Φ × ℤ)).card = Φ.card * (R + R + 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
        congr 1
        omega
      have hCount2 := one_add_mul_double_succ_le_growth_iterate hG (hΦ.1.trans hgLeNext) (by omega : R ≤ g₂)
      calc S.card ≤ _ + 1 := Finset.card_insert_le _ _
        _ ≤ Φ.card * (R + R + 1) + 1 := by rw [← hc]; exact Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ G^[4] g₂ := by omega
        _ ≤ G^[6] g₂ := hG.iterate_growth_le_tower (by norm_num) le_rfl
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact alg_of_size_mono2 (alg_of_size_one_add sz hG hX' hWSize2) (hG.iterate_growth_le_tower (i := 2) (j := 6) (by norm_num) le_rfl)
      · obtain ⟨⟨f, k⟩, hk, rfl⟩ := Finset.mem_image.1 hx
        have hk' := Finset.mem_Icc.1 (Finset.mem_product.1 hk).2
        exact alg_of_size_mono2 (alg_of_size_div_zpow sz hX' (hImageSize f f.2) hWSize2 hy0 k (by omega))
          (hG.iterate_growth_le_tower (i := 1) (j := 6) (by norm_num) le_rfl)
  have hg₃ : 4 * G^[6] g₂ + 2 ≤ G^[9] g₂ := by
    have h4 : 4 ≤ G^[7] g₂ := (by norm_num : 4 ≤ 1000).trans
      ((hG.thousand_le_iterate g₂).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl))
    have a1 := hG.val_prod_le_add h4 (hG.up (i := 6) (j := 7) le_rfl (by norm_num))
    exact hG.val_add_le a1 (le_trans (by norm_num) (hG.add_le_iterate 8 g₂))
  have hSpecAux : X'.StronglyAdmissible G (4 * G^[6] g₂ + 2) J := mono G G₁ X' g₂ _ 9 J hG
    ((hG.le_growth_iterate 6 g₂).trans (by omega)) hg₃ (fun b _ => (hG.iterate_growth_le_tower (by norm_num) le_rfl).trans (hA.1.2 b)) hD'
  obtain ⟨Φ', hComp2, hsub⟩ := level X' (G^[6] g₂) S (size_mono24 hX' (hG.le_growth_iterate 6 g₂)) hFewOpt
  obtain ⟨e', hOneLeE4, hLatticeNorm⟩ := free X' (E ∪ B) Φ' _ J trivial hSpecAux hComp2
  have hA' : ∀ x, AlgOfSize2 (4 * G^[6] g₂ + 2) X'.y x → x ∈ X'.z.A := ((values X' _ J).1 hSpecAux).2.2.2
  have hle : ∀ x, AlgOfSize2 (G^[6] g₂) X'.y x → x ∈ X'.z.A := fun x hx => hA' x (alg_of_size_mono2 hx (by omega))
  have hyA : y ∈ X'.z.A := hle y (alg_of_size_mono2 hWSize2 (hG.le_growth_iterate 6 g₂))
  have hValMem2 : ∀ f ∈ Φ, ε.j f ∈ X'.z.A ∧ X'.z.val (ε.j f) = X.z.val f := fun f hf => ε.val f (hMemX3 f hf)
  have hOneAdd : 1 + y ∈ X'.z.A := add_mem (one_mem _) hyA
  have hMulInv7 : X'.z.val (1 + y) = 1 + u := by rw [mem_and_val_add _ (one_mem _) hyA, val_one2, hyv]
  have hy1 : 1 + y ≠ 0 := fun h => by
    rw [h, val_zero2] at hMulInv7
    have : (0 : ℚ) < 1 + u := by positivity
    exact this.ne hMulInv7
  have hq := div_mem_and_val_div_of_val_ne_zero _ X'.isLocal hOneAdd hyA (by rw [hyv]; exact hu0)
  rw [hMulInv7, hyv] at hq
  have hLogA : ∀ b, X'.D b (1 + y) / (1 + y) ∈ X'.z.A := fun b =>
    hle _ (alg_of_size_log_derivative sz hG (size_mono24 hX' ((hG.lowerTail g₂).le.trans (hG.lowerTail (G g₂)).le)) b (alg_of_size_one_add sz hG hX' hWSize2))
  have hImageLogDerivMem : ∀ f ∈ Φ, ∀ b, X'.D b (ε.j f) / ε.j f ∈ X'.z.A := fun f hf b =>
    hle _ (alg_of_size_mono2 (alg_of_size_log_derivative sz hG hX' b (hImageSize f hf)) (hG.iterate_growth_le_tower (by norm_num) le_rfl))
  have hDivEq2 : ∀ f ∈ Φ, ∀ k : ℤ, X'.z.val (ε.j f / y ^ k) = X.z.val f / u ^ k := fun f hf k => by
    obtain ⟨hpAux2, hvAux6⟩ := zpow_mem_and_val_zpow_of_val_ne_zero _ X'.isLocal hyA (by rw [hyv]; exact hu0) k
    rw [(div_mem_and_val_div_of_val_ne_zero _ X'.isLocal (hValMem2 f hf).1 hpAux2 (by rw [hvAux6, hyv]; exact zpow_ne_zero _ hu0)).2, hvAux6, hyv, (hValMem2 f hf).2]
  have hsplit : ∀ f ∈ Φ, ∀ k : ℤ, X'.row X'.D (ε.j f / y ^ k) =
      X'.row X'.D (ε.j f) - ((k : ℚ) * ((1 + u) / u)) • X'.row X'.D (1 + y) := fun f hf k => by
    funext b
    have hImageNe3 : ε.j f ≠ 0 := (map_ne_zero ε.j).2 (h0 f hf)
    have hm := mul_mem hq.1 (hLogA b)
    simp only [GaussianRayAgreement.row, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [log_deriv_div_zpow _ hImageNe3 hy0, log_deriv_eq_mul_log_deriv_one_add _ hy0 hy1, val_sub13 _ (hImageLogDerivMem f hf b)
      (mul_mem (intCast_mem _ k) hm), mem_and_val_mul _ (intCast_mem _ k) hm, val_int_cast3, mem_and_val_mul _ hq.1 (hLogA b), hq.2]
    ring
  obtain ⟨e, σ, he, hRest⟩ := exists_invertible_row_transform_restriction ε.e e' hOneLeE4
  have hm : ∀ f ∈ Φ, ∀ a, (e *ᵥ X.row X.D f) a = (e' *ᵥ X'.row X'.D (ε.j f)) (σ a) := fun f hf a => by
    rw [row_map_of_differential_extension ext ε f (hLogDerivMem6 f hf)]
    exact hRest _ a
  have hjS : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨(⟨f, hf⟩, 0), by simp, by simp⟩)) ((map_ne_zero ε.j).2 (h0 f hf))
  have hΛ : mass2 (E ∪ B) + J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ mass2 E + J / (g + 1) := by
    have hTowerMono : mass2 (E ∪ B) ≤ mass2 E + mass2 B := by
      have h := Finset.sum_union_inter (s₁ := E) (s₂ := B) (f := fun q : Nat.Primes => Real.log (q : ℕ))
      have hAtZero : 0 ≤ ∑ q ∈ E ∩ B, Real.log (q : ℕ) := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
      simp only [mass2]
      linarith
    have hgIterate : g ≤ G^[6] g₂ := hgLeNext.trans (hG.le_growth_iterate 6 g₂)
    have hgIterateReal : (g : ℝ) ≤ G^[6] g₂ := by exact_mod_cast hgIterate
    have hd : J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ J / (2 * (g + 1)) :=
      div_le_div_of_nonneg_left hIndexJ (by positivity) (by push_cast; linarith)
    have hb : mass2 B ≤ J / (2 * (g + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hh : J / (2 * (g + 1)) + J / (2 * (g + 1)) = J / (g + 1) := by field_simp; ring
    linarith
  refine ⟨e, he, rational_row_estimates_of_unit_bounds (B := B) (R := R) (u := (u : ℚ))
    (m₁ := fun a => (e' *ᵥ X'.row X'.D (1 + y)) (σ a)) (fun f a => ?_) (fun q hq f a => ?_)
    (fun q f k hk hunit a => ?_) (fun q hq a => ?_) hGood⟩
  · rw [hm f f.2 a]
    have h := hLatticeNorm none (ε.j f) (hjS f f.2) (fun q h => by cases h) (σ a)
    simp only [placeNorm, bound, Option.elim] at h
    exact h.trans (Real.exp_le_exp.2 hΛ)
  · rw [hm f f.2 a]
    have h := hLatticeNorm (some q) (ε.j f) (hjS f f.2) (fun q' h h' => by
      obtain rfl := Option.some.inj h
      exact absurd (Finset.mem_union.2 hq) h') (σ a)
    simp only [placeNorm, bound, Option.elim] at h
    exact_mod_cast h
  · have hkMem : k ∈ Finset.Icc (-(R : ℤ)) R := Finset.mem_Icc.2 (abs_le.1 hk)
    have hmem : ε.j f / y ^ k ∈ Φ' := hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨(f, k), Finset.mem_product.2 ⟨Finset.mem_univ _, hkMem⟩, rfl⟩))
      (div_ne_zero ((map_ne_zero ε.j).2 (h0 f f.2)) (zpow_ne_zero _ hy0))
    have h := hLatticeNorm (some q) _ hmem (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [placeNorm, Option.elim]
      rw [hDivEq2 f f.2 k, hunit, Rat.cast_one]) (σ a)
    rw [hsplit f f.2 k, Matrix.mulVec_sub, Matrix.mulVec_smul] at h
    simp only [placeNorm, bound, Option.elim, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] at h
    rw [hm f f.2 a]
    exact_mod_cast h
  · have h := hLatticeNorm (some q) _ (hsub _ (Finset.mem_insert_self _ _) hy1) (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [placeNorm, Option.elim]
      rw [hMulInv7, hq, Rat.cast_one]) (σ a)
    simp only [placeNorm, bound, Option.elim] at h
    exact_mod_cast h

end ArithmeticCore.V.Main7.Compatibility
