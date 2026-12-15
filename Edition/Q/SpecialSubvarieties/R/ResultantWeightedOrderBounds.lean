/- Reading edition
Shows Taylor shifts preserve high coefficients and resultants. Bounds Sylvester entries
and resultants in weighted order, weighted degree and subring membership, and proves
coprime polynomials over a factorial domain have nonzero resultant.
-/

module
public import Q.SpecialSubvarieties.W.WeightedDegreeOrderAndWeightFiltrations

@[expose] public section

noncomputable section
namespace WittAuxiliary
namespace Elimination
open Polynomial

theorem taylor_coeff_of_natDegree_le {R : Type*} [CommRing R] (f : R[X]) (r : R) {j : ℕ}
    (hj : f.natDegree ≤ j) : (taylor r f).coeff j = f.coeff j := by
  rcases hj.lt_or_eq with h | rfl
  · rw [coeff_eq_zero_of_natDegree_lt h,
      coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  · have := leadingCoeff_taylor (r := r) (f := f)
    rwa [leadingCoeff, leadingCoeff, natDegree_taylor] at this
theorem resultant_taylor_eq {R : Type*} [CommRing R] (f g : R[X]) (r : R) {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    resultant (taylor r f) (taylor r g) m n = resultant f g m n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hg
  have h := resultant_taylor f g r
  rw [natDegree_taylor, natDegree_taylor] at h
  rw [resultant_add_right_deg (k := b) (hg := (natDegree_taylor g r).le),
    resultant_add_right_deg (k := b) (hg := le_rfl),
    resultant_add_left_deg (k := a) (hf := (natDegree_taylor f r).le),
    resultant_add_left_deg (k := a) (hf := le_rfl), h,
    taylor_coeff_of_natDegree_le f r (Nat.le_add_right _ _), taylor_coeff_of_natDegree_le g r le_rfl]

private theorem sylvester_entry_of_low_coeffs {R : Type*} [Semiring R] {p : R → Prop} {F G : R[X]}
    {m n : ℕ} (i j : Fin (m + n)) (h0 : p 0) (hF : ∀ k ≤ (i : ℕ), p (F.coeff k))
    (hG : ∀ k ≤ (i : ℕ), p (G.coeff k)) : p (sylvester F G m n i j) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    exacts [hG _ (Nat.sub_le _ _), h0]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    exacts [hF _ (Nat.sub_le _ _), h0]

variable {σ k : Type*} [CommRing k] {w : σ → ℕ}

theorem sylvester_entry_weight_ge {s W : ℕ} {F G : (MvPolynomial σ k)[X]}
    (hF : ∀ i, WeightedOrderAtLeast w (s - i * W) (F.coeff i)) (hG : ∀ i, WeightedOrderAtLeast w (s - i * W) (G.coeff i))
    (m n : ℕ) (i j : Fin (m + n)) : WeightedOrderAtLeast w (s - (i : ℕ) * W) (sylvester F G m n i j) :=
  sylvester_entry_of_low_coeffs (p := WeightedOrderAtLeast w (s - (i : ℕ) * W)) i j (WeightedOrderAtLeast.topPath _)
    (fun a ha => (hF a).mono (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
    (fun a ha => (hG a).mono (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
theorem resultant_weight_ge_sum {s W : ℕ} {F G : (MvPolynomial σ k)[X]}
    (hF : ∀ i, WeightedOrderAtLeast w (s - i * W) (F.coeff i)) (hG : ∀ i, WeightedOrderAtLeast w (s - i * W) (G.coeff i))
    (m n : ℕ) :
    WeightedOrderAtLeast w (∑ i ∈ Finset.range (m + n), (s - i * W)) (resultant F G m n) := by
  rw [resultant, Matrix.det_apply']
  refine WeightedOrderAtLeast.sum2 fun τ _ => ?_
  have hp : WeightedOrderAtLeast w (∑ i, (s - ((τ i : Fin (m + n)) : ℕ) * W))
      (∏ i, sylvester F G m n (τ i) i) :=
    WeightedOrderAtLeast.abelianProd fun i _ => sylvester_entry_weight_ge hF hG m n (τ i) i
  rw [Equiv.sum_comp τ (fun i : Fin (m + n) => s - (i : ℕ) * W),
    Fin.sum_univ_eq_sum_range (fun i => s - i * W)] at hp
  have := (WeightedOrderAtLeast.map_const_bot (w := w) ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ k)).mul hp
  rwa [zero_add] at this
theorem resultant_weighted_degree_le {N : ℕ} {F G : (MvPolynomial σ k)[X]}
    (hF : ∀ i, WeightedDegeneration w N (F.coeff i)) (hG : ∀ i, WeightedDegeneration w N (G.coeff i)) (m n : ℕ) :
    WeightedDegeneration w ((m + n) * N) (resultant F G m n) := by
  rw [resultant, Matrix.det_apply']
  refine WeightedDegeneration.sum2 fun τ _ => ?_
  have hp : WeightedDegeneration w (∑ _i : Fin (m + n), N) (∏ i, sylvester F G m n (τ i) i) :=
    WeightedDegeneration.abelianProd fun i _ =>
      sylvester_entry_of_low_coeffs (p := WeightedDegeneration w N) (τ i) i (WeightedDegeneration.topPath N) (fun a _ => hF a) (fun a _ => hG a)
  have hc : WeightedDegeneration w 0 ((Equiv.Perm.sign τ : ℤ) : MvPolynomial σ k) := by
    rw [← map_intCast (MvPolynomial.C : k →+* MvPolynomial σ k)]
    exact WeightedDegeneration.C 0 _
  have := hc.mul hp
  rwa [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
theorem resultant_mem_subring {S : Type*} [CommRing S] (A : Subring S) {F G : S[X]}
    (hF : ∀ i, F.coeff i ∈ A) (hG : ∀ i, G.coeff i ∈ A) (m n : ℕ) :
    resultant F G m n ∈ A := by
  rw [resultant, Matrix.det_apply']
  exact sum_mem fun τ _ => mul_mem (intCast_mem A _) (prod_mem fun i _ =>
    sylvester_entry_of_low_coeffs (p := (· ∈ A)) (τ i) i (zero_mem A) (fun a _ => hF a) (fun a _ => hG a))
theorem resultant_ne_zero_of_isRelPrime {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {f g : B[X]} (hf : f ≠ 0) (hfg : IsRelPrime f g) : resultant f g ≠ 0 := by
  classical
  intro h
  let φ := algebraMap B (FractionRing B)
  have hinj : Function.Injective φ := IsFractionRing.injective B (FractionRing B)
  have h1 : resultant (f.map φ) (g.map φ) = 0 := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      resultant_map_map, h, map_zero]
  have h2 := (resultant_eq_zero_iff.mp h1).2
  rw [← isRelPrime_iff_isCoprime] at h2
  simp only [IsRelPrime, not_forall] at h2
  obtain ⟨d, hdDvdP, hdSpec, hd⟩ := h2
  let _ : NormalizedGCDMonoid B := Classical.arbitrary _
  obtain ⟨b, hb, hbSpec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) d
  generalize IsLocalization.integerNormalization (nonZeroDivisors B) d = p at hbSpec
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hbSpec
  have hPhiBNeZero : φ b ≠ 0 := (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hb)
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, eq_comm, mul_eq_zero, C_eq_zero] at hbSpec
    rcases hbSpec with h | rfl
    · exact hPhiBNeZero h
    · exact (Polynomial.map_ne_zero_iff hinj).mpr hf (zero_dvd_iff.mp hdDvdP)
  have hq := isPrimitive_primPart p
  have hPrimDvd : p.primPart.map φ ∣ d := by
    have : p.primPart.map φ ∣ p.map φ := Polynomial.map_dvd φ (primPart_dvd p)
    rwa [hbSpec, (isUnit_C.mpr hPhiBNeZero.isUnit).dvd_mul_left] at this
  have hPrimUnit : IsUnit p.primPart := hfg (hq.dvd_of_fraction_map_dvd_fraction_map (hPrimDvd.trans hdDvdP))
    (hq.dvd_of_fraction_map_dvd_fraction_map (hPrimDvd.trans hdSpec))
  apply hd
  have : IsUnit (C (φ b) * d) := by
    rw [← hbSpec, p.eq_C_content_mul_primPart, Polynomial.map_mul, map_C]
    exact (isUnit_C.mpr ((map_ne_zero_iff _ hinj).mpr
      (content_eq_zero_iff.not.mpr hp0)).isUnit).mul (hPrimUnit.map (mapRingHom φ))
  exact isUnit_of_mul_isUnit_right this
end Elimination
end WittAuxiliary
