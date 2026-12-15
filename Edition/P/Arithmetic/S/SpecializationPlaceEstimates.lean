/- Reading edition
Develops multiplicativity of specialization values on bounded elements, compares integer
and factorial sizes at finite and infinite places, and finds a nonvanishing equation whose
inverse is integral at good finite places.
-/

module
public import P.Arithmetic.B.BoundedSizePairPackage

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.AbcCriteria

section Value
variable {G : ℕ → ℕ} {g₁ : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} (z : RationalPoint2 K F)

private theorem val_eq_phi_of_mem21 {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem val_one4 : z.val 1 = 1 := by rw [val_eq_phi_of_mem21 z (one_mem _)]; exact map_one z.φ

private theorem val_zero4 : z.val 0 = 0 := by rw [val_eq_phi_of_mem21 z (zero_mem _)]; exact map_zero z.φ

private theorem val_mul_of_mem {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_phi_of_mem21 z ha, val_eq_phi_of_mem21 z hc, val_eq_phi_of_mem21 z (mul_mem ha hc), ← map_mul]; rfl

private theorem val_inv_and_ne_zero4 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← val_mul_of_mem z ha ha', mul_inv_cancel₀ h0, val_one4]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem val_aeval_of_mem {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let xiSub : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval xiSub p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval xiSub p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval xiSub p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ xiSub) = fun i => z.val (ξ i) := funext fun i => (val_eq_phi_of_mem21 z (hξ i)).symm
  rw [val_eq_phi_of_mem21 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem mem_of_alg_of_size (hG : Good G) (hz : ContainsAlgebraicElementsOfSize (G g₁) y z) {c : K} (hc : AlgOfSize2 g₁ y c) :
    c ∈ z.A := by
  have hg : g₁ ≤ G g₁ := by
    have h1 : g₁ < (g₁ + 2) ^ (g₁ + 2) :=
      lt_of_lt_of_le (by omega : g₁ < g₁ + 2) (Nat.le_self_pow (by omega) _)
    exact (h1.trans_le (hG.2 g₁)).le
  obtain ⟨H, hH, ⟨hd, hs⟩, hWitness⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hWitness⟩

theorem val_mul_of_bounded (hG : Good G) (hz : ContainsAlgebraicElementsOfSize (G g₁) y z) {a c : K}
    (ha : AlgOfSize2 g₁ y a) (hc : AlgOfSize2 g₁ y c) : z.val (a * c) = z.val a * z.val c :=
  val_mul_of_mem z (mem_of_alg_of_size z hG hz ha) (mem_of_alg_of_size z hG hz hc)

theorem val_inv_of_bounded (hG : Good G) (hz : ContainsAlgebraicElementsOfSize (G g₁) y z) {c : K}
    (hc : AlgOfSize2 g₁ y c) (hci : AlgOfSize2 g₁ y c⁻¹) (h0 : c ≠ 0) :
    z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 :=
  val_inv_and_ne_zero4 z (mem_of_alg_of_size z hG hz hc) (mem_of_alg_of_size z hG hz hci) h0

end Value

section NumberFields2
variable {F : Type} [Field F] [NumberField F]

private theorem finitePlace_natCast_le_one3 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  have h : ((n : 𝓞 F) : F) = n := by simp
  rw [← h, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one F w.maximalIdeal _

omit [NumberField F] in
private theorem infinitePlace_natCast_eq (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

theorem component_entropy_finite_place (w : FinitePlace F) (S : ℝ) : archimedeanFactor2 w.1 S = 1 := by
  have h : IsNonarchimedean (w.1 : F → ℝ) := fun a b => FinitePlace.add_le w a b
  simp only [archimedeanFactor2, h, ite_true]

omit [NumberField F] in
theorem component_entropy_infinite_place (w : InfinitePlace F) (S : ℝ) : archimedeanFactor2 w.1 S = S := by
  suffices hn : ¬ IsNonarchimedean (w.1 : F → ℝ) by simp only [archimedeanFactor2, hn, ite_false]
  intro h
  have h1 := h 1 1
  have h2 : w.1 ((1 : F) + 1) = 2 := by
    have := infinitePlace_natCast_eq w 2
    norm_num at this
    rw [one_add_one_eq_two]
    exact this
  rw [h2, map_one, max_self] at h1
  norm_num at h1

omit [NumberField F] in
theorem infinite_place_clear_denominator (w : InfinitePlace F) {S R N : ℕ} (hS : S ≤ R) (hN : 0 < N)
    {a X : ℝ} (hX : 0 ≤ X) (h : w (N : F) * a ≤ archimedeanFactor2 w.1 S * X) : a ≤ R * X := by
  rw [component_entropy_infinite_place, infinitePlace_natCast_eq] at h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSR : (S : ℝ) * X ≤ R * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hX
  rcases le_or_gt 0 a with ha | ha
  · nlinarith
  · nlinarith

private theorem finitePlace_factorial_le_natCast (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (hNLe2 : N ≤ S) :
    w (S.factorial : F) ≤ w (N : F) := by
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hN hNLe2
  rw [hq, Nat.cast_mul, map_mul]
  calc w (N : F) * w (q : F) ≤ w (N : F) * 1 :=
        mul_le_mul_of_nonneg_left (finitePlace_natCast_le_one3 w q) (apply_nonneg _ _)
    _ = w (N : F) := mul_one _

theorem finite_place_factorial_mul_le (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (hNLe2 : N ≤ S)
    {a X : ℝ} (ha : 0 ≤ a) (h : w (N : F) * a ≤ archimedeanFactor2 w.1 S * X) : w (S.factorial : F) * a ≤ X := by
  rw [component_entropy_finite_place, one_mul] at h
  exact (mul_le_mul_of_nonneg_right (finitePlace_factorial_le_natCast w hN hNLe2) ha).trans h

theorem natCast_eq_one_of_factorial (w : FinitePlace F) {S : ℕ} (h : w (S.factorial : F) = 1)
    {N : ℕ} (hN : 0 < N) (hNLe2 : N ≤ S) : w (N : F) = 1 :=
  le_antisymm (finitePlace_natCast_le_one3 w N) (h ▸ finitePlace_factorial_le_natCast w hN hNLe2)

end NumberFields2

private theorem aeval_smul_homogeneous5 {σ L : Type} [CommRing L] {g : MvPolynomial σ ℤ} {d : ℕ}
    (hg : g.IsHomogeneous d) (c : L) (y : σ → L) :
    aeval (fun i => c * y i) g = c ^ d * aeval y g := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hg (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring
theorem exists_good_equation_at_place {G : ℕ → ℕ} (hG : Good G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K} (hSystem10 : Sized2 P T g₁ m k u f) {F : Type}
    [Field F] [NumberField F] (z : RationalPoint2 P.K F) (hz : ContainsAlgebraicElementsOfSize (G g₁) (P.x ∘ T) z)
    (w : FinitePlace F) (hD : ¬ importedCharts.IsBadFinitePlace P (fun b => z.val (P.x b)) w) (b : Fin (P.M + 1))
    (hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) :
    ∃ j, aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 ∧
      w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹) ≤ 1 := by
  set y : Fin (P.M + 1) → F := fun b' => z.val (P.x b') with hy
  have hmem : ∀ {c : P.K}, AlgOfSize2 g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    mem_of_alg_of_size z hG hz hc
  obtain ⟨j, hj⟩ : ∃ j, ∀ b', w (y b') ^ P.deg j ≤ w (aeval y (P.g j)) := by
    simpa only [importedCharts.IsBadFinitePlace, not_forall, not_exists, not_lt] using hD
  have hyb : 1 ≤ w (y b) := by
    have h0 := hb 0
    rwa [P.x_zero, val_one4, map_one] at h0
  have hCoordNe5 : y b ≠ 0 := by
    intro h
    rw [h, map_zero] at hyb
    norm_num at hyb
  have hinv : z.val (P.x b)⁻¹ = (y b)⁻¹ :=
    (val_inv_and_ne_zero4 z (hmem (hSystem10.coord b).1) (hmem (hSystem10.coord b).2) (P.x_ne b)).1
  have hDivBound : ∀ i, z.val (P.x i / P.x b) = (y b)⁻¹ * y i := fun i => by
    rw [div_eq_mul_inv, val_mul_of_mem z (hmem (hSystem10.coord i).1) (hmem (hSystem10.coord b).2), hinv, mul_comm]
  have hVal2 :
      z.val (aeval (fun i => P.x i / P.x b) (P.g j)) = (y b)⁻¹ ^ P.deg j * aeval y (P.g j) := by
    rw [val_aeval_of_mem z _ (fun i => hmem (hSystem10.ratio i b)) (P.g j)]
    simp only [hDivBound]
    exact aeval_smul_homogeneous5 (P.homogeneous j) _ y
  have hBase4 : 1 ≤ w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))) := by
    rw [hVal2, map_mul, map_pow, map_inv₀]
    have hpos : 0 < w (y b) ^ P.deg j := pow_pos (lt_of_lt_of_le one_pos hyb) _
    rw [inv_pow, ← div_eq_inv_mul, one_le_div hpos]
    exact hj b
  have hNonzero : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 := by
    intro h
    rw [h, val_zero4, map_zero] at hBase4
    norm_num at hBase4
  refine ⟨j, hNonzero, ?_⟩
  rw [(val_inv_of_bounded z hG hz (hSystem10.form j b).1 (hSystem10.form j b).2 hNonzero).1, map_inv₀]
  exact inv_le_one_of_one_le₀ hBase4

end ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
