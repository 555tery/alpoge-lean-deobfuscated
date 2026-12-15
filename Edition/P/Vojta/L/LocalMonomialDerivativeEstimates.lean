/- Reading edition
Combines bounds for matrix inverses and monomial quotients with local evaluation
identities, leading derivative terms, and rational place height estimates.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
import P.Vojta.P.ProductFormulaLogSumBound
import P.Vojta.V.VanishingOrderViaLocalVolumes
import P.Arithmetic.L.LocalPointEvaluationArithmetic
import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Main7.stages2 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm
open ArithmeticCore.V.AbcCriteria (placeNorm archimedeanFactor2)
open ArithmeticCore.V.AbcCriteria.stages2 (ProductFormulaProperties stageFactor)
open ArithmeticCore.V.AbcCriteria.Main9 (generated_app power2)
open ArithmeticCore.V.AbcCriteria.Main9.Order (selectedPowerProduct shiftedLaurentMonomial)

private theorem bounded_mono56 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P)
    (hab : a ≤ b) : Bounded2 b P :=
  ⟨hP.1.trans hab, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (hx : AlgOfSize2 a y x) (hab : a ≤ b) : AlgOfSize2 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono56 hb hab, hz⟩

private theorem size_mono20 (X : GaussianRayAgreement) {a b : ℕ} (hX : X.Size2 a) (hab : a ≤ b) : X.Size2 b := by
  have h : Sized2 a X.toDerivationFrame X.y X.c X.w := hX
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hab, fun j => alg_of_size_mono2 (h.size.1 j) hab,
    fun l => alg_of_size_mono2 (h.size.2.1 l) hab, fun i => alg_of_size_mono2 (h.size.2.2 i) hab⟩

private theorem ht_rat_nonneg3 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem admissible_mono4 (X : GaussianRayAgreement) {g g' e e' : ℕ} {J : ℝ} (hX : X.Admissible4 g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.Admissible4 g' e' J := by
  obtain ⟨hs, ⟨ht₁, ht₂⟩, ⟨hIndexJ, hc⟩, hgen⟩ := hX
  have hJNonneg : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg e) hIndexJ
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heBound2 : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨size_mono20 X hs hg, ⟨fun l => (ht₁ l).trans (mul_le_mul_of_nonneg_right hg' hJNonneg),
    fun i => (ht₂ i).trans (mul_le_mul_of_nonneg_right hg' hJNonneg)⟩, ⟨heBound2.trans hIndexJ,
    fun k => le_trans (mul_le_mul_of_nonneg_right heBound2 (ht_rat_nonneg3 _)) (hc k)⟩,
    fun f hf => hgen f (alg_of_size_mono2 hf he)⟩

private theorem represents_with_opposite_mono (X : GaussianRayAgreement) {a b : ℕ} {Φ : Finset X.K} (hΦ : X.RepresentsWithOpposite a Φ)
    (hab : a ≤ b) : X.RepresentsWithOpposite b Φ :=
  ⟨⟨hΦ.1.1.trans hab, fun x hx => alg_of_size_mono2 (hΦ.1.2 x hx) hab⟩, hΦ.2⟩

private theorem bounded_independent_derivations_mono (X : GaussianRayAgreement) {a b : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (hWitness : X.IndependentVerticalDerivations a v) (hab : a ≤ b) : X.IndependentVerticalDerivations b v :=
  ⟨hWitness.1, hWitness.2.1, fun c i => alg_of_size_mono2 (hWitness.2.2 c i) hab⟩

private def independentParameterFieldOfIndep (X : GaussianRayAgreement) (hind : AlgebraicIndependent ℚ X.y) : IndependentParameterField where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hind

private theorem alg_of_size_mul_inv_zero_one {G : ℕ → ℕ} (hs : Size2.BoxEstimates G) (X : GaussianRayAgreement)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : AlgOfSize2 d X.y a)
    (hb : AlgOfSize2 d X.y b) :
    AlgOfSize2 (G d) X.y (a * b) ∧ AlgOfSize2 (G d) X.y a⁻¹ ∧
      AlgOfSize2 (G d) X.y 0 ∧ AlgOfSize2 (G d) X.y 1 := by
  obtain ⟨-, hmul, -, hinv, -, hint⟩ := hs.1 (independentParameterFieldOfIndep X hind) d a b ha hb
  have h0 := hint 0 (by simp)
  have h1 := hint 1 (by simpa using Nat.one_le_two_pow)
  simp only [Int.cast_zero, Int.cast_one] at h0 h1
  exact ⟨hmul, hinv, h0, h1⟩

private theorem alg_of_size_div {G : ℕ → ℕ} (hs : Size2.BoxEstimates G) (hGrowth9 : Good G) (X : GaussianRayAgreement)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : AlgOfSize2 d X.y a)
    (hb : AlgOfSize2 d X.y b) : AlgOfSize2 (G (G d)) X.y (a / b) := by
  have hi := (alg_of_size_mul_inv_zero_one hs X hind hb hb).2.1
  rw [div_eq_mul_inv]
  exact (alg_of_size_mul_inv_zero_one hs X hind (alg_of_size_mono2 ha (hGrowth9.lowerTail d).le) hi).1

private theorem alg_of_size_det2 {G : ℕ → ℕ} (hs : Size2.BoxEstimates G) (X : GaussianRayAgreement)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, AlgOfSize2 d X.y (M a b)) : AlgOfSize2 (G d) X.y M.det :=
  (hs.2.1 (independentParameterFieldOfIndep X hind) d (Fin r)).2 M (by simpa using hr) hM

private theorem alg_of_size_inverse_entry {G : ℕ → ℕ} (hs : Size2.BoxEstimates G) (hGrowth9 : Good G) (X : GaussianRayAgreement)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, AlgOfSize2 d X.y (M a b)) (a b : Fin r) : AlgOfSize2 (G^[4] d) X.y (M⁻¹ a b) := by
  have hd : d ≤ G d := (hGrowth9.lowerTail d).le
  obtain ⟨-, -, h0, h1⟩ := alg_of_size_mul_inv_zero_one hs X hind (hM a a) (hM a a)
  have hM' : ∀ p q, AlgOfSize2 (G d) X.y (M p q) := fun p q => alg_of_size_mono2 (hM p q) hd
  have hAction4 : ∀ p q, AlgOfSize2 (G d) X.y (M.updateRow b (Pi.single a 1) p q) := by
    intro p q
    rw [Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne q a with rfl | hq
      · simpa using h1
      · simpa [Pi.single_apply, hq] using h0
    · exact hM' p q
  have hadj := alg_of_size_det2 hs X hind (hr.trans hd) _ hAction4
  have hDetAux4 := alg_of_size_det2 hs X hind (hr.trans hd) M hM'
  have hinv := (alg_of_size_mul_inv_zero_one hs X hind hDetAux4 hDetAux4).2.1
  have := (alg_of_size_mul_inv_zero_one hs X hind hinv (alg_of_size_mono2 hadj (hGrowth9.lowerTail _).le)).1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  exact this

private theorem bounded_prod_X_pow_of_sum_le {σ ι : Type} (s : Finset ι) (l : ι → σ) (p : ι → ℕ) {d : ℕ}
    (hd : ∑ j ∈ s, p j ≤ d) :
    Bounded2 d (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) := by
  classical
  have e : (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (l j) (p j)) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun j _ => MvPolynomial.X_pow_eq_monomial
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ j ∈ s, ((MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ j ∈ s, p j := Finset.sum_le_sum fun j _ =>
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
      _ ≤ d := hd
  · rw [e, MvPolynomial.support_monomial]
    simpa [MvPolynomial.coeff_monomial] using Nat.one_le_two_pow

private theorem alg_of_size_monomial_quotient {G : ℕ → ℕ} (hs : Size2.BoxEstimates G) (E : IndependentParameterField) {n d : ℕ}
    (t : Fin n → E.K) (hScalarCondition : ∀ j, t j ≠ 0) (htd : ∀ j, AlgOfSize2 d E.y (t j)) (p q : Fin n → ℕ)
    (hp : ∑ j, p j ≤ d) (hq : ∑ j, q j ≤ d) :
    AlgOfSize2 (G d) E.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := by
  have hNonzero : (∏ j, t j ^ q j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hScalarCondition j)
  refine (hs.2.1 E d (Fin n)).1 t _ htd
    ⟨_, _, bounded_prod_X_pow_of_sum_le Finset.univ id p hp, bounded_prod_X_pow_of_sum_le Finset.univ id q hq, ?_, ?_⟩
  · simpa only [map_prod, map_pow, MvPolynomial.aeval_X, id] using hNonzero
  · simp only [map_prod, map_pow, MvPolynomial.aeval_X, id]
    field_simp

private theorem iterated_derivation_mem_of_size {G : ℕ → ℕ} (hGenerated2 : IteratedDerivationSizeBound G) (X : GaussianRayAgreement) {L e r m : ℕ}
    (hAtomCount2 : X.Size2 L) (hLogQLe : m ≤ L) (hGEstimate : G L ≤ e) (hgen : ContainsAlgebraicElementsOfSize e X.y X.z)
    (v : Fin r → Derivation ℚ X.K X.K) (hWitness : X.IndependentVerticalDerivations L v) {x : X.K} (hx : AlgOfSize2 L X.y x) :
    ∀ n ≤ m, ∀ a : Fin n → Fin r, generated_app (v ∘ a) x ∈ X.z.A := fun n hn a =>
  hgen _ (alg_of_size_mono2 (hGenerated2 X L n (v ∘ a) x hAtomCount2 (hn.trans hLogQLe)
    (fun b => ⟨hWitness.1 (a b), fun i => hWitness.2.2 (a b) i⟩) hx) hGEstimate)

private theorem mem_and_val_selected_power_product {K : Type} [Field K] (z : RationalPoint2 K ℚ) {n : ℕ} (t : Fin n → K)
    (ht : ∀ j, t j ∈ z.A) (k : ℕ) (T : Finset (Fin n)) :
    selectedPowerProduct t k T ∈ z.A ∧
      z.val (selectedPowerProduct t k T) = ∏ j, if j ∈ T then z.val (t j) ^ k else 1 := by
  unfold selectedPowerProduct
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)), (if j ∈ T then t j ^ k else 1) ∈ z.A :=
    fun j _ => by
      split_ifs
      · exact z.A.pow_mem (ht j) k
      · exact z.A.one_mem
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [HeightBoundAssembly.val_prod z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact HeightBoundAssembly.val_pow2 z (ht j) k
  · exact HeightBoundAssembly.val_one2 z

private theorem mem_and_val_shifted_monomial {K : Type} [Field K] (z : RationalPoint2 K ℚ) (hz : InvMemOfValNeZero z)
    {n : ℕ} (t : Fin n → K) (ht : ∀ j, t j ∈ z.A) (h0 : ∀ j, z.val (t j) ≠ 0) (k : ℕ)
    (T : Finset (Fin n)) (b : Fin n → Fin k) :
    shiftedLaurentMonomial t k T b ∈ z.A ∧ z.val (shiftedLaurentMonomial t k T b) =
      ∏ j, if j ∈ T then (z.val (t j))⁻¹ ^ (k - (b j : ℕ)) else z.val (t j) ^ (b j : ℕ) := by
  unfold shiftedLaurentMonomial
  have hinv := fun j => HeightBoundAssembly.val_inv_properties z hz (ht j) (h0 j)
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if j ∈ T then (t j)⁻¹ ^ (k - (b j : ℕ)) else t j ^ (b j : ℕ)) ∈ z.A := fun j _ => by
    split_ifs
    · exact z.A.pow_mem (hinv j).1 _
    · exact z.A.pow_mem (ht j) _
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [HeightBoundAssembly.val_prod z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [HeightBoundAssembly.val_pow2 z (hinv j).1, (hinv j).2]
  · exact HeightBoundAssembly.val_pow2 z (ht j) _

private theorem map_val_matrix_mul {K : Type} [Field K] (z : RationalPoint2 K ℚ) {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) K) (hA : ∀ i j, A i j ∈ z.A) (hB : ∀ i j, B i j ∈ z.A) :
    (A * B).map z.val = A.map z.val * B.map z.val := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [HeightBoundAssembly.val_sum7 z _ _ fun l _ => z.A.mul_mem (hA i l) (hB l j)]
  exact Finset.sum_congr rfl fun l _ => HeightBoundAssembly.mem_and_val_mul z (hA i l) (hB l j)

private theorem place_bound_pos (μ : ℝ) (w : Option Nat.Primes) : 0 < Main7.bound μ w := by
  cases w <;> simp [Main7.bound, Real.exp_pos]

private theorem place_bound_pow_mul (Λ μ : ℝ) (m : ℕ) (w : Option Nat.Primes) :
    Main7.bound (-Λ) w ^ m * Main7.bound μ w = Main7.bound (μ - m * Λ) w ^ 1 := by
  cases w with
  | none =>
    simp only [Main7.bound, Option.elim, pow_one]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  | some q => simp [Main7.bound]

private theorem finite_support_and_log_sum_le_ht (slot_optional_label_card_le : ProductFormulaProperties) {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun w => Real.log (max 1 (placeNorm w x))).Finite ∧
      ∑ᶠ w, Real.log (max 1 (placeNorm w x)) ≤ ht x := by
  obtain ⟨hValEq14, -, hProdBound⟩ := slot_optional_label_card_le
  obtain ⟨hfin, hsum, hle⟩ := hProdBound x hx
  have hpos : ∀ w, 0 < placeNorm w x := fun w => by rw [← hValEq14]; exact (stageFactor w).pos hx
  have key : ∀ w, Real.log (max 1 (placeNorm w x)) =
      (Real.log (placeNorm w x) + |Real.log (placeNorm w x)|) / 2 := by
    intro w
    rcases le_total (placeNorm w x) 1 with h1 | h1
    · rw [max_eq_left h1, Real.log_one, abs_of_nonpos (Real.log_nonpos (hpos w).le h1)]
      ring
    · rw [max_eq_right h1, abs_of_nonneg (Real.log_nonneg h1)]
      ring
  have h1 : (Function.support fun w => Real.log (max 1 (placeNorm w x))) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Function.mem_support, Set.Finite.coe_toFinset] at hw ⊢
    intro h0
    apply hw
    rw [key, h0]
    simp
  have h2 : (Function.support fun w => |Real.log (placeNorm w x)|) ⊆ hfin.toFinset := by
    intro w hw
    simpa [Function.mem_support] using hw
  have h3 : (Function.support fun w => Real.log (placeNorm w x)) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hfin.toFinset.finite_toSet.subset h1, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h1]
  rw [finsum_eq_sum_of_support_subset _ h3] at hsum
  rw [finsum_eq_sum_of_support_subset _ h2] at hle
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]
  linarith

theorem monomial_estimate_of_leading_terms : VanishingOrderStep := by
  intro slot_optional_label_card_le leading G G' hG hs hValEq14 hDerivative hvol hGenerated2 hUpperEstimate X E Φ r n k m g v i y Λ η J hStageBound hΦ
    hVanish hSumLeEll hHeightBound22 hLatticeNorm hy affine_height_le_projection_add_const hNonzero
  classical
  have hGrowth9 : Good G := hG.1
  have hComp2 : ∀ j ≤ 99, G^[j] g ≤ G' g := fun j hj => hG.le le_rfl hj
  have hmono : ∀ {j j' : ℕ}, j ≤ j' → G^[j] g ≤ G^[j'] g := fun h => hGrowth9.iterate_growth_le_tower h le_rfl
  have hAtomCount2 : X.Size2 g := hStageBound.1
  have hind : AlgebraicIndependent ℚ X.y := (hAtomCount2 : Sized2 g X.toDerivationFrame X.y X.c X.w).indep
  have hsg : X.s ≤ g := by have := (hAtomCount2 : Sized2 g X.toDerivationFrame X.y X.c X.w).card_le; omega
  have hgen : ContainsAlgebraicElementsOfSize (G' g) X.y X.z := hStageBound.2.2.2
  have hIterLocallyRealizable : ∀ j ≤ 98, X.Admissible4 (G^[j] g) (G (G^[j] g)) J := fun j hj =>
    admissible_mono4 X hStageBound (hGrowth9.le_growth_iterate j g)
      (by rw [← Function.iterate_succ_apply' G j g]; exact hComp2 _ (by omega))
  have hLocallyRealizable : X.Admissible4 g (G g) J := hIterLocallyRealizable 0 (by omega)
  have hDerivative2 := hDerivative X g (Fin r) v hAtomCount2 hVanish
  have hrs : r ≤ X.s := by simpa using hDerivative2.1
  set t : Fin n → X.K := X.T ∘ i with htDef2
  have hPhiAtT : ∀ j, t j ∈ Φ := fun j => (hΦ.2.2 (i j)).1
  have hScalarCondition : ∀ j, t j ≠ 0 := fun j => hΦ.2.1 _ (hPhiAtT j)
  have hTagSpec : ∀ j, AlgOfSize2 g X.y (t j) := fun j => hΦ.1.2 _ (hPhiAtT j)
  have htA : ∀ j, t j ∈ X.z.A := fun j => X.mem.2.2 (i j)
  have htVal : ∀ j, X.z.val (t j) ≠ 0 := fun j => ((hValEq14 X g J).2 hLocallyRealizable (t j) (hTagSpec j)).1 (hScalarCondition j)
  have hnk : n * k ≤ G^[1] g := hGrowth9.val_prod_le_add (i := 0) (by simp; omega) (by simp; omega)
  have hsum : ∀ p : Fin n → ℕ, (∀ j, p j ≤ k) → ∑ j, p j ≤ G^[1] g := fun p hp =>
    le_trans (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hp j) hnk
  have hAlgT : ∀ j, AlgOfSize2 (G^[1] g) X.y (t j) := fun j =>
    alg_of_size_mono2 (hTagSpec j) (hGrowth9.le_growth_iterate 1 g)
  have hBoundedPowers : ∀ p q : Fin n → ℕ, (∀ j, p j ≤ k) → (∀ j, q j ≤ k) →
      AlgOfSize2 (G^[7] g) X.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := fun p q hp hq =>
    alg_of_size_mono2 (alg_of_size_monomial_quotient hs (independentParameterFieldOfIndep X hind) t hScalarCondition hAlgT p q (hsum p hp) (hsum q hq))
      (by rw [← Function.iterate_succ_apply' G 1 g]; exact hmono (by norm_num))
  have hPowers2 : ∀ b : Fin n → Fin k, AlgOfSize2 (G^[7] g) X.y (power2 t b) := fun b => by
    have := hBoundedPowers (fun j => b j) (fun _ => 0) (fun j => (b j).isLt.le) (fun _ => Nat.zero_le _)
    simpa [power2] using this
  have hAlgInv : ∀ T : Finset (Fin n), AlgOfSize2 (G^[7] g) X.y (selectedPowerProduct t k T)⁻¹ := fun T => by
    have := hBoundedPowers (fun _ => 0) (fun j => if j ∈ T then k else 0) (fun _ => Nat.zero_le _)
      (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then k else 0)) = selectedPowerProduct t k T := by
      unfold selectedPowerProduct
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    rw [e] at this
    simpa using this
  have hAlgProduct : ∀ (T : Finset (Fin n)) (b : Fin n → Fin k),
      AlgOfSize2 (G^[7] g) X.y (shiftedLaurentMonomial t k T b) := fun T b => by
    have := hBoundedPowers (fun j => if j ∈ T then 0 else b j) (fun j => if j ∈ T then k - b j else 0)
      (fun j => by have := (b j).isLt; split_ifs <;> omega) (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then 0 else (b j : ℕ))) /
        (∏ j, t j ^ (if j ∈ T then k - (b j : ℕ) else 0)) = shiftedLaurentMonomial t k T b := by
      unfold shiftedLaurentMonomial
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [inv_pow]
    rwa [e] at this
  have hMf : ∀ f : X.K, f ∈ Φ → ∀ a, AlgOfSize2 (G^[3] g) X.y (v a f / f) := fun f hf a =>
    alg_of_size_div hs hGrowth9 X hind (hDerivative2.2.1 a f (hΦ.1.2 f hf))
      (alg_of_size_mono2 (hΦ.1.2 f hf) (hGrowth9.lowerTail g).le)
  have hLSeven : G^[7] g ≤ G' g := hComp2 7 (by norm_num)
  have hgSpec : g ≤ G^[7] g := hGrowth9.le_growth_iterate 7 g
  have hMemOfVal : ∀ x, AlgOfSize2 (G^[7] g) X.y x → x ∈ X.z.A := fun x hx =>
    hgen x (alg_of_size_mono2 hx hLSeven)
  have hSystemSize2 : X.Size2 (G^[7] g) := size_mono20 X hAtomCount2 hgSpec
  have hDerivations : X.IndependentVerticalDerivations (G^[7] g) v := bounded_independent_derivations_mono X hVanish hgSpec
  have hGEight : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have hIteratedDeriv : ∀ {x : X.K}, AlgOfSize2 (G^[7] g) X.y x → ∀ n' ≤ m, ∀ a : Fin n' → Fin r,
      generated_app (v ∘ a) x ∈ X.z.A := fun hx =>
    iterated_derivation_mem_of_size hGenerated2 X hSystemSize2 (by omega) (by rw [hGEight]; exact hComp2 8 (by norm_num)) hgen v hDerivations hx
  obtain ⟨e, he, hFormula⟩ := hLatticeNorm
  obtain ⟨I, hI⟩ := ArithmeticCore.V.AbcCriteria.Main9.Order.exists_tensor_action_ne_zero e he
    (fun a : Fin m → Fin r => ∑ b, y b * X.z.val (generated_app (v ∘ a) (power2 t b))) hNonzero
  set θ : ℚ :=
    ∑ a : Fin m → Fin r, (∏ j, e (I j) (a j)) * ∑ b, y b * X.z.val (generated_app (v ∘ a) (power2 t b))
    with hθ
  have hTheta : θ ≠ 0 := hI
  let S : Finset X.K :=
    Finset.univ.image fun p : Finset (Fin n) × (Fin n → Fin k) => shiftedLaurentMonomial t k p.1 p.2
  have hCardEq : S.card ≤ G^[7] g := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    exact (hGrowth9.val_prod_le_add (i := 1) (hGrowth9.two_pow_le_growth (i := 0) (by simp; omega))
      (hGrowth9.twice_pow_le (i := 0) (by simp; omega) (by simp; omega))).trans (hmono (by norm_num))
  obtain ⟨Φ', hPhiAux, hsub, hAux3⟩ := hUpperEstimate X E Φ S r m (G^[7] g) v J (hIterLocallyRealizable 7 (by norm_num))
    (represents_with_opposite_mono X hΦ hgSpec) hDerivations ⟨hCardEq, fun x hx => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact hAlgProduct p.1 p.2⟩ (by omega)
  obtain ⟨hv₁, hFinSupp, -, -⟩ := hvol X E Φ g (Fin r) v J hLocallyRealizable hΦ hVanish
  obtain ⟨hv', hFinite, -, -⟩ := hvol X E Φ' (G (G^[7] g)) (Fin r) v J
    (by rw [hGEight]; exact hIterLocallyRealizable 8 (by norm_num)) hPhiAux
    (bounded_independent_derivations_mono X hVanish (by rw [hGEight]; exact hGrowth9.le_growth_iterate 8 g))
  refine ⟨Φ', represents_with_opposite_mono X hPhiAux (by rw [hGEight]; exact hComp2 8 (by norm_num)), hsub, ?_⟩
  have hKey2 : ∀ w x, stageFactor w x = placeNorm w x := slot_optional_label_card_le.1
  have boundExists : ∀ w x, 0 ≤ placeNorm w x := fun w x => by rw [← hKey2]; exact (stageFactor w).nonneg _
  let mulVec_w_eq_zero : Option Nat.Primes → ℝ := fun w => X.localVolume E Φ v w ^ 2 ^ m
  let localFactor : Option Nat.Primes → ℝ := fun w =>
    X.localVolume E Φ' v w ^ 2 ^ m * ∏ j, max 1 (placeNorm w (X.z.val (t j))) ^ k
  have hM : ∀ w, 0 < ∏ j, max 1 (placeNorm w (X.z.val (t j))) ^ k :=
    fun w => Finset.prod_pos fun j _ => pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hloc : ∀ w, 0 < mulVec_w_eq_zero w ∧ 0 < localFactor w ∧ placeNorm w θ * mulVec_w_eq_zero w ≤
      archimedeanFactor2 (stageFactor w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        Main7.bound (k * J - m * Λ) w ^ 1 * localFactor w := by
    intro w
    have hV₁ := (hv₁ w).1
    have hV' := (hv' w).1
    refine ⟨pow_pos hV₁ _, mul_pos (pow_pos hV' _) (hM w), ?_⟩
    obtain ⟨f, C, hf, hcSpec2, hW⟩ := hAux3 w
    set Mf : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a q => v a (f q) / f q with hMatrixDef2
    have hAlgMf : ∀ p q, AlgOfSize2 (G^[3] g) X.y (Mf p q) := fun p q => hMf (f q) (hf q).1 p
    have hCSpec5 : Mf⁻¹ = C := Matrix.inv_eq_left_inv hcSpec2
    have hAlgC : ∀ p q, AlgOfSize2 (G^[7] g) X.y (C p q) := fun p q => by
      rw [← hCSpec5]
      have := alg_of_size_inverse_entry hs hGrowth9 X hind (d := G^[3] g)
        ((hrs.trans hsg).trans (hGrowth9.le_growth_iterate 3 g)) Mf hAlgMf p q
      rwa [← Function.iterate_add_apply] at this
    have hAddBound2 : ∀ p q, Mf p q ∈ X.z.A := fun p q =>
      hMemOfVal _ (alg_of_size_mono2 (hAlgMf p q) (hmono (by norm_num)))
    have hCA : ∀ p q, C p q ∈ X.z.A := fun p q => hMemOfVal _ (hAlgC p q)
    set s : Matrix (Fin r) (Fin r) ℚ := e * Mf.map X.z.val with hsDef2
    have hsq : ∀ I' q, s I' q = Matrix.mulVec e (X.row v (f q)) I' := by
      intro I' q
      simp [hsDef2, hMatrixDef2, Matrix.mul_apply, Matrix.mulVec, dotProduct, GaussianRayAgreement.row]
    have exists_integer_log_deriv_relation : e = s * C.map X.z.val := by
      rw [hsDef2, Matrix.mul_assoc, ← map_val_matrix_mul X.z Mf C hAddBound2 hCA, mul_eq_one_comm.1 hcSpec2,
        Matrix.map_one _ (HeightBoundAssembly.val_zero2 X.z) (HeightBoundAssembly.val_one2 X.z), Matrix.mul_one]
    let T : Finset (Fin n) := Finset.univ.filter fun j => 1 < placeNorm w (X.z.val (t j))
    have hTChar : ∀ j, j ∈ T ↔ 1 < placeNorm w (X.z.val (t j)) := fun j => by simp [T]
    have hValSpec := mem_and_val_selected_power_product X.z t htA k T
    have hValNeZero4 : X.z.val (selectedPowerProduct t k T) ≠ 0 := by
      rw [hValSpec.2]
      exact Finset.prod_ne_zero_iff.2 fun j _ => by
        split_ifs
        · exact pow_ne_zero _ (htVal j)
        · exact one_ne_zero
    have hValInv4 := HeightBoundAssembly.val_inv_properties X.z X.isLocal hValSpec.1 hValNeZero4
    have hClosed4 : ∀ b, (selectedPowerProduct t k T)⁻¹ * power2 t b = shiftedLaurentMonomial t k T b := fun b => by
      rw [ArithmeticCore.V.AbcCriteria.Main9.Order.power_eq_selected_mul_mixed t hScalarCondition T b,
        inv_mul_cancel_left₀ (ArithmeticCore.V.AbcCriteria.Main9.Order.selected_power_product_ne_zero t hScalarCondition k T)]
    have hAux : ∀ κ : Fin m → Fin r, ∑ α : Fin m → Fin r, (∏ j, C.map X.z.val (κ j) (α j)) *
        ∑ b, y b * X.z.val (generated_app (v ∘ α) (power2 t b)) = X.z.val (selectedPowerProduct t k T) *
          ∑ b, y b * X.z.val (generated_app (fun j => ∑ q, C (κ j) q • v q) (shiftedLaurentMonomial t k T b)) := by
      intro κ
      have hmem : ∀ n' ≤ m, ∀ α : Fin n' → Fin r, generated_app (v ∘ α) (selectedPowerProduct t k T)⁻¹ ∈ X.z.A ∧
          (∀ j q, generated_app (v ∘ α) (C (κ j) q) ∈ X.z.A) ∧ ∀ b, generated_app (v ∘ α) (power2 t b) ∈ X.z.A :=
        fun n' hn' α => ⟨hIteratedDeriv (hAlgInv T) n' hn' α, fun j q => hIteratedDeriv (hAlgC _ _) n' hn' α,
          fun b => hIteratedDeriv (hPowers2 b) n' hn' α⟩
      have hlead := leading X.K (Fin n → Fin k) X.z r m v (fun j q => C (κ j) q)
        (selectedPowerProduct t k T)⁻¹ (fun b => power2 t b) y hmem affine_height_le_projection_add_const
      simp only [hClosed4, hValInv4.2] at hlead
      simp only [Matrix.map_apply]
      rw [hlead, mul_inv_cancel_left₀ hValNeZero4]
    have hExp : θ = ∑ κ : Fin m → Fin r, (∏ j, s (I j) (κ j)) * (X.z.val (selectedPowerProduct t k T) *
        ∑ b, y b * X.z.val (generated_app (fun j => ∑ q, C (κ j) q • v q) (shiftedLaurentMonomial t k T b))) := by
      rw [hθ, exists_integer_log_deriv_relation]
      refine (ArithmeticCore.V.AbcCriteria.Main9.Order.tensor_action_mul s (C.map X.z.val)
        (fun α => ∑ b, y b * X.z.val (generated_app (v ∘ α) (power2 t b))) I).trans ?_
      exact Finset.sum_congr rfl fun κ _ => congrArg ((∏ j, s (I j) (κ j)) * ·) (hAux κ)
    have hxLe : ∀ b, placeNorm w (X.z.val (shiftedLaurentMonomial t k T b)) ≤ 1 := by
      intro b
      rw [(mem_and_val_shifted_monomial X.z X.isLocal t htA htVal k T b).2, ← hKey2, map_prod]
      refine Finset.prod_le_one₀ (fun j _ => (stageFactor w).nonneg _) fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, map_inv₀, hKey2]
        exact pow_le_one₀ (inv_nonneg.2 (boundExists _ _)) (inv_le_one_of_one_le₀ ((hTChar j).1 hj).le)
      · rw [map_pow, hKey2]
        exact pow_le_one₀ (boundExists _ _) (not_lt.1 fun h1 => hj ((hTChar j).2 h1))
    have hG : stageFactor w (X.z.val (selectedPowerProduct t k T)) =
        ∏ j, max 1 (placeNorm w (X.z.val (t j))) ^ k := by
      rw [hValSpec.2, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, hKey2, max_eq_right ((hTChar j).1 hj).le]
      · rw [map_one, max_eq_left (not_lt.1 fun h1 => hj ((hTChar j).2 h1)), one_pow]
    have hPowerEstimate : ∀ (κ : Fin m → Fin r) (b : Fin n → Fin k),
        stageFactor w (X.z.val (generated_app (fun j => ∑ q, C (κ j) q • v q) (shiftedLaurentMonomial t k T b))) ≤
          X.localVolume E Φ' v w ^ 2 ^ m / X.localVolume E Φ v w ^ 2 ^ m := by
      intro κ b
      rw [le_div_iff₀ (pow_pos hV₁ _), hKey2]
      exact hW _ (Finset.mem_image.2 ⟨(T, b), Finset.mem_univ _, rfl⟩) (hxLe b) κ
    have hP : ∀ (κ : Fin m → Fin r) j, stageFactor w (s (I j) (κ j)) ≤ Main7.bound (-Λ) w :=
      fun κ j => by
        rw [hsq, hKey2]
        exact hFormula w (f (κ j)) (hf _).1 (hf _).2 (I j)
    have hY : ∀ b, stageFactor w (y b) ≤ Main7.bound (k * J) w := fun b => by
      rw [hKey2]
      exact hy w b
    have hb := ArithmeticCore.V.AbcCriteria.Main9.Order.abs_nested_sum_prod_le (stageFactor w) (fun κ j => s (I j) (κ j))
      (X.z.val (selectedPowerProduct t k T)) y
      (fun κ b => X.z.val (generated_app (fun j => ∑ q, C (κ j) q • v q) (shiftedLaurentMonomial t k T b)))
      _ _ _ (place_bound_pos _ w).le (place_bound_pos _ w).le
      (div_nonneg (pow_nonneg hV'.le _) (pow_nonneg hV₁.le _)) hP hY hPowerEstimate
    rw [hG] at hb
    have hV0 : X.localVolume E Φ v w ^ 2 ^ m ≠ 0 := (pow_pos hV₁ _).ne'
    show placeNorm w θ * X.localVolume E Φ v w ^ 2 ^ m ≤
      archimedeanFactor2 (stageFactor w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        Main7.bound (k * J - m * Λ) w ^ 1 *
          (X.localVolume E Φ' v w ^ 2 ^ m * ∏ j, max 1 (placeNorm w (X.z.val (t j))) ^ k)
    rw [← hKey2, hExp, ← place_bound_pow_mul]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg hV₁.le _)
      _ = _ := by
        field_simp
  have hFiniteBound3 : (Function.support fun w => Real.log (mulVec_w_eq_zero w)).Finite := hFinSupp.subset fun w hw => by
    simp only [Function.mem_support, mulVec_w_eq_zero, Real.log_pow] at hw ⊢
    exact fun h0 => hw (by rw [h0, mul_zero])
  have hDepK := fun j => finite_support_and_log_sum_le_ht slot_optional_label_card_le (htVal j)
  have hFun : (fun w => Real.log (localFactor w)) = fun w =>
      ((2 ^ m : ℕ) : ℝ) * Real.log (X.localVolume E Φ' v w) +
        (k : ℝ) * ∑ j, Real.log (max 1 (placeNorm w (X.z.val (t j)))) := by
    funext w
    simp only [localFactor]
    rw [Real.log_mul (pow_ne_zero _ (hv' w).1.ne') (hM w).ne', Real.log_pow,
      Real.log_prod fun j _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne']
    simp only [Real.log_pow, Finset.mul_sum]
  obtain ⟨hOrderLower, hOrderUpper2⟩ := ArithmeticCore.V.AbcCriteria.Main9.Order.finsum_weighted_add_sum _ _ (((2 ^ m : ℕ) : ℝ))
    (k : ℝ) hFinite fun j => (hDepK j).1
  rw [← hFun] at hOrderLower hOrderUpper2
  have hSum10 : ∑ᶠ w, Real.log (mulVec_w_eq_zero w) = ((2 ^ m : ℕ) : ℝ) * X.volume3 E Φ v := by
    simp only [mulVec_w_eq_zero, Real.log_pow]
    rw [GaussianRayAgreement.volume3, mul_finsum]
  have key := product_formula_sum_holds slot_optional_label_card_le mulVec_w_eq_zero localFactor _ _ 1 θ hTheta hFiniteBound3 hOrderLower hloc
  rw [hSum10, hOrderUpper2] at key
  have hLogSum4 : ∑ j, ∑ᶠ w, Real.log (max 1 (placeNorm w (X.z.val (t j)))) ≤ n * (η * J) := by
    calc _ ≤ ∑ _j : Fin n, η * J := Finset.sum_le_sum fun j _ => (hDepK j).2.trans (hHeightBound22 (i j))
      _ = n * (η * J) := by simp
  have hN : ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) ≤ G' g := by
    have h1 : r ^ m * k ^ n ≤ G' g :=
      (hGrowth9.val_prod_le_add (i := 1) (hGrowth9.twice_pow_le (i := 0) (by simp; omega) (by simp; omega))
        (hGrowth9.twice_pow_le (i := 0) (by simp; omega) (by simp; omega))).trans (hComp2 2 (by norm_num))
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : (k : ℝ) * (1 + n * η) * J = k * J + k * (n * (η * J)) := by ring
  have hVolumeEq : ∑ᶠ w, Real.log (X.localVolume E Φ' v w) = X.volume3 E Φ' v := rfl
  rw [hVolumeEq] at key
  rw [e1, mul_sub]
  push_cast at key
  linarith [mul_le_mul_of_nonneg_left hLogSum4 hk]

end ArithmeticCore.V.Main7.Main9
