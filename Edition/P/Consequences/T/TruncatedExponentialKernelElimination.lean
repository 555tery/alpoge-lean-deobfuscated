/- Reading edition
Eliminates auxiliary series modulo powers of X by exponential convolution, then uses
determinants and adjugates to bound coefficients of the resulting linear system.
-/

module
public import P.Consequences.A.AsymptoticRestrictionStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Finset PowerSeries ArithmeticCore.V.Vojta
open scoped Matrix

namespace TruncatedKernelElimination

variable {R : Type} [CommRing R]

private abbrev truncationMap (R : Type) [CommRing R] (n : ℕ) :
    PowerSeries R →+* PowerSeries R ⧸ Ideal.span {(X : PowerSeries R) ^ n} :=
  Ideal.Quotient.mk _

private theorem truncation_eq_iff_dvd_sub {n : ℕ} {f g : PowerSeries R} :
    truncationMap R n f = truncationMap R n g ↔ X ^ n ∣ f - g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

private theorem truncation_monomial_eq_zero {n t : ℕ} (h : n ≤ t) (a : R) : truncationMap R n (monomial t a) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff]
  exact fun m hm => by rw [coeff_monomial, ite_eq_right_iff]; omega

variable [Algebra ℚ R]

private def alternatingFactorialConvolution (o J : ℕ) : ℚ :=
  ∑ x ∈ antidiagonal J, (-1) ^ x.1 * (((x.1.factorial : ℚ))⁻¹ * (((o + x.2).factorial : ℚ))⁻¹)

private theorem neg_exp_term_mul_exp_term (a : R) (e m : ℕ) : expMonomial (-a) e * expMonomial a m =
    monomial (e + m) (((-1) ^ e * ((e.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹)) • a ^ (e + m)) := by
  unfold expMonomial
  rw [monomial_mul_monomial, ← neg_one_smul ℚ a, smul_pow, smul_smul, smul_mul_smul_comm, pow_add]
  congr 2
  ring_nf

private theorem shifted_exp_convolution (a : R) (o J : ℕ) :
    ∑ x ∈ antidiagonal J, expMonomial (-a) x.1 * expMonomial a (o + x.2) =
      monomial (J + o) (alternatingFactorialConvolution o J • a ^ (J + o)) := by
  rw [alternatingFactorialConvolution, Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [neg_exp_term_mul_exp_term, show x.1 + (o + x.2) = J + o by omega]

private theorem exp_convolution_zero_offset (J : ℕ) : alternatingFactorialConvolution 0 J = if J = 0 then 1 else 0 := by
  have h := congrArg (coeff J) (exp_mul_exp_eq_exp_add (A := ℚ) (-1) 1)
  rw [neg_add_cancel, rescale_zero, coeff_mul] at h
  simp only [coeff_rescale, coeff_exp, Algebra.algebraMap_self, one_div, map_inv₀, map_natCast,
    rescale_one, RingHom.id_apply, RingHom.coe_comp, Function.comp_apply, constantCoeff_exp,
    map_one, coeff_one] at h
  rw [alternatingFactorialConvolution, ← h]
  exact Finset.sum_congr rfl fun x _ => by rw [zero_add]; ring

private theorem sum_range_eq_sum_antidiagonals {Q : Type} [AddCommMonoid Q] (n : ℕ) (f : ℕ → ℕ → Q)
    (hf : ∀ a b, n ≤ a + b → f a b = 0) :
    ∑ a ∈ range n, ∑ b ∈ range n, f a b = ∑ t ∈ range n, ∑ x ∈ antidiagonal t, f x.1 x.2 := by
  rw [← Finset.sum_product', ← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 + x.2 < n)
    (fun x _ hx => by by_contra h; exact hx (hf _ _ (by omega))),
    ← Finset.sum_fiberwise_of_maps_to (t := range n) (g := fun x : ℕ × ℕ => x.1 + x.2)
      (fun x hx => by simp only [Finset.mem_filter] at hx; simpa using hx.2)]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_range] at ht
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    HasAntidiagonal.mem_antidiagonal]
  omega

variable {M : Type} {L : ℕ}

private def truncationLevel (n l : ℕ) : ℕ := (n + 1) * l - n

private theorem truncation_level_mono (n : ℕ) {l l' : ℕ} (h : l ≤ l') :
    truncationLevel n l ≤ truncationLevel n l' :=
  Nat.sub_le_sub_right (Nat.mul_le_mul_left _ h) _

private theorem truncation_level_add_bound {n l l' : ℕ} (hl : 0 < l) (hl' : 0 < l') :
    truncationLevel n l + truncationLevel n l' + n ≤ truncationLevel n (l + l') := by
  have h1 : (n + 1) * 1 ≤ (n + 1) * l := Nat.mul_le_mul_left _ hl
  have h2 : (n + 1) * 1 ≤ (n + 1) * l' := Nat.mul_le_mul_left _ hl'
  unfold truncationLevel
  rw [Nat.mul_add]
  omega

private theorem le_truncation_level {n l : ℕ} (hl : 0 < l) : l ≤ truncationLevel n l := by
  have h : n * 1 ≤ n * l := Nat.mul_le_mul_left _ hl
  unfold truncationLevel
  rw [add_mul, one_mul]
  omega


private def truncatedSeriesRestriction (hsum : SumIntDetClosure) (S : LeveledWeightedFiltration R M L) (s n : ℕ) :
    LeveledWeightedFiltration (PowerSeries R) M L where
  V α ρ l := {f | (l = 0 → ∃ a, f = C a) ∧ ∀ m < n, coeff m f ∈ S.V α (ρ + m / s) (truncationLevel n l)}
  mono α ρ ρ' l l' hρ hl f hf := ⟨fun h0 => hf.1 (by omega), fun m hm =>
    S.mono _ _ _ _ _ (by linarith) (truncation_level_mono n hl) (hf.2 m hm)⟩
  zero_mem α ρ l := ⟨fun _ => ⟨0, by simp⟩, fun m _ => by
    simpa using S.zero_mem α (ρ + m / s) (truncationLevel n l)⟩
  one_mem := ⟨fun _ => ⟨1, by simp⟩, fun m _ => by
    rw [coeff_one]
    split_ifs with h
    · subst h
      simpa [truncationLevel] using S.one_mem
    · exact S.zero_mem _ _ _⟩
  neg_mem α ρ l f hf := ⟨fun h0 => let ⟨a, ha⟩ := hf.1 h0; ⟨-a, by rw [ha, map_neg]⟩, fun m hm => by
    simpa using S.neg_mem _ _ _ _ (hf.2 m hm)⟩
  add_mem α ρ l f g hf hg := ⟨fun h0 => absurd h0 (Nat.succ_ne_zero l), fun m hm => by
    rw [map_add]
    refine S.mono _ _ _ _ _ le_rfl ?_ (S.add_mem _ _ _ _ _ (hf.2 m hm) (hg.2 m hm))
    unfold truncationLevel
    rw [Nat.mul_succ]
    omega⟩
  mul_mem α β ρ ρ' l l' f g hf hg := by
    refine ⟨fun h0 => ?_, fun m hm => ?_⟩
    · obtain ⟨a, rfl⟩ := hf.1 (by omega)
      obtain ⟨b, rfl⟩ := hg.1 (by omega)
      exact ⟨a * b, by rw [map_mul]⟩
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · obtain ⟨a, rfl⟩ := hf.1 rfl
      have ha := hf.2 0 (by omega)
      simp only [coeff_C, ↓reduceIte, Nat.cast_zero, zero_div, add_zero, truncationLevel, mul_zero,
        Nat.zero_sub] at ha
      rw [coeff_C_mul]
      exact S.mono _ _ _ _ _ (le_of_eq (by ring)) (by simp)
        (S.mul_mem _ _ _ _ _ _ _ _ ha (hg.2 m hm))
    rcases Nat.eq_zero_or_pos l' with rfl | hl'
    · obtain ⟨b, rfl⟩ := hg.1 rfl
      have hb := hg.2 0 (by omega)
      simp only [coeff_C, ↓reduceIte, Nat.cast_zero, zero_div, add_zero, truncationLevel, mul_zero,
        Nat.zero_sub] at hb
      rw [coeff_mul_C]
      exact S.mono _ _ _ _ _ (le_of_eq (by ring)) (by simp)
        (S.mul_mem _ _ _ _ _ _ _ _ (hf.2 m hm) hb)
    rw [coeff_mul]
    refine S.mono _ _ _ _ _ le_rfl (truncation_level_add_bound hl hl') ((hsum R M L S).1 (ℕ × ℕ)
      (antidiagonal m) (fun p => coeff p.1 f * coeff p.2 g) (α + β) (ρ + ρ' + m / s)
      (truncationLevel n l + truncationLevel n l') n ?_ fun p hp => ?_)
    · rw [Finset.Nat.card_antidiagonal]
      exact le_trans (by omega) ((Nat.lt_two_pow_self (n := n)))
    · rw [HasAntidiagonal.mem_antidiagonal] at hp
      refine S.mono _ _ _ _ _ (le_of_eq ?_) le_rfl
        (S.mul_mem _ _ _ _ _ _ _ _ (hf.2 p.1 (by omega)) (hg.2 p.2 (by omega)))
      rw [← hp]
      push_cast
      ring
  inv_mem j hj := ⟨fun h => absurd h one_ne_zero, fun m _ => by
    rw [PowerSeries.algebraMap_apply, coeff_C]
    split_ifs with h
    · subst h
      simpa [truncationLevel] using S.inv_mem j hj
    · exact S.zero_mem _ _ _⟩

private theorem pow_mem_smul_weight (S : LeveledWeightedFiltration R M L) {w : M → ℤ} {a : R} (ha : a ∈ S.V w 0 0) (m : ℕ) :
    a ^ m ∈ S.V (m • w) 0 0 := by
  induction m with
  | zero => simpa using S.one_mem
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    simpa using S.mul_mem _ _ _ _ _ _ _ _ ih ha

private theorem inv_factorial_mem (S : LeveledWeightedFiltration R M L) {t : ℕ} (ht : t ≤ L) :
    algebraMap ℚ R ((t.factorial : ℚ)⁻¹) ∈ S.V 0 0 t := by
  induction t with
  | zero => simpa using S.one_mem
  | succ t ih =>
    have h := S.mul_mem _ _ _ _ _ _ _ _ (ih (by omega)) (S.inv_mem (t + 1) ht)
    have e : algebraMap ℚ R (((t + 1).factorial : ℚ)⁻¹) =
        algebraMap ℚ R ((t.factorial : ℚ)⁻¹) * algebraMap ℚ R (((t + 1 : ℕ) : ℚ)⁻¹) := by
      rw [← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    rw [e]
    simp only [add_zero] at h
    exact h

private theorem exp_convolution_smul_mem (hsum : SumIntDetClosure) (S : LeveledWeightedFiltration R M L) {o J : ℕ} (hIndexJ : o + J ≤ L)
    {α : M → ℤ} {ρ : ℝ} {l : ℕ} {x : R} (hx : x ∈ S.V α ρ l) :
    alternatingFactorialConvolution o J • x ∈ S.V α ρ (l + (o + J) + J) := by
  rw [alternatingFactorialConvolution, Finset.sum_smul]
  refine (hsum R M L S).1 (ℕ × ℕ) (antidiagonal J) _ α ρ (l + (o + J)) J ?_ fun p hp => ?_
  · rw [Finset.Nat.card_antidiagonal]
    exact (Nat.lt_two_pow_self (n := J))
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  have h1 := S.mul_mem _ _ _ _ _ _ _ _ (inv_factorial_mem S (t := p.1) (by omega))
    (inv_factorial_mem S (t := o + p.2) (by omega))
  have h2 := S.mul_mem _ _ _ _ _ _ _ _ h1 hx
  simp only [zero_add] at h2
  have h3 : ((-1 : ℚ) ^ p.1 * (((p.1.factorial : ℚ))⁻¹ * (((o + p.2).factorial : ℚ))⁻¹)) • x =
      (-1 : R) ^ p.1 * (algebraMap ℚ R ((p.1.factorial : ℚ))⁻¹ *
        algebraMap ℚ R (((o + p.2).factorial : ℚ))⁻¹ * x) := by
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_neg, map_one]
    ring
  rw [h3]
  refine S.mono α ρ ρ (p.1 + (o + p.2) + l) _ le_rfl (by omega) ?_
  rcases neg_one_pow_eq_or R p.1 with h | h <;> rw [h]
  · rw [one_mul]
    exact h2
  · rw [neg_one_mul]
    exact S.neg_mem _ _ _ _ h2

variable [Fintype M]

private def regularPartSeries (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R) (γ : M → ℕ → PowerSeries R) (n : ℕ)
    (i : M) (J : ℕ) : PowerSeries R :=
  (if J = 0 then κ else 0) + ∑ l, ∑ k ∈ range n, γ l k * C (A l k i J)

variable {c : M → R} {A : M → ℕ → M → ℕ → R} {κ : PowerSeries R} {γ χ : M → ℕ → PowerSeries R}

private theorem regular_part_eq_chi_convolution (h : SeriesMatchingConditions c A κ γ χ) (n : ℕ) (i : M) (J : ℕ) :
    truncationMap R n (regularPartSeries A κ γ n i J) =
      ∑ e ∈ range n, truncationMap R n (χ i (J + e)) * truncationMap R n (expMonomial (c i) e) := by
  unfold regularPartSeries
  rw [truncation_eq_iff_dvd_sub.2 (h.regular n i J)]
  simp [map_sum]

private theorem chi_eq_inverse_exp_convolution (h : SeriesMatchingConditions c A κ γ χ) {n : ℕ} (hn : 0 < n) (i : M) (j : ℕ) :
    truncationMap R n (χ i j) =
      ∑ e ∈ range n, truncationMap R n (expMonomial (-c i) e) * truncationMap R n (regularPartSeries A κ γ n i (j + e)) := by
  set π := truncationMap R n
  calc π (χ i j)
      = ∑ t ∈ range n, ∑ x ∈ antidiagonal t, π (χ i (j + (x.1 + x.2))) *
          π (expMonomial (-c i) x.1 * expMonomial (c i) x.2) := by
        have key : ∀ t, ∑ x ∈ antidiagonal t, π (χ i (j + (x.1 + x.2))) *
            π (expMonomial (-c i) x.1 * expMonomial (c i) x.2) =
              π (χ i (j + t)) * (if t = 0 then 1 else 0) := by
          intro t
          have hs := shifted_exp_convolution (c i) 0 t
          simp only [zero_add] at hs
          rw [Finset.sum_congr rfl fun x hx => by
            rw [HasAntidiagonal.mem_antidiagonal.1 hx], ← Finset.mul_sum, ← map_sum, hs]
          rcases Nat.eq_zero_or_pos t with rfl | ht
          · simp [exp_convolution_zero_offset]
          · simp [exp_convolution_zero_offset, ht.ne']
        simp_rw [key]
        rw [Finset.sum_eq_single 0 (fun t _ ht => by simp [ht])
          (fun h0 => absurd (Finset.mem_range.2 hn) h0)]
        simp
    _ = ∑ e ∈ range n, ∑ e' ∈ range n, π (χ i (j + (e + e'))) *
          π (expMonomial (-c i) e * expMonomial (c i) e') :=
        (sum_range_eq_sum_antidiagonals n (fun e e' => π (χ i (j + (e + e'))) *
          π (expMonomial (-c i) e * expMonomial (c i) e')) fun a b hab => by
          rw [neg_exp_term_mul_exp_term, truncation_monomial_eq_zero hab, mul_zero]).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [regular_part_eq_chi_convolution h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e' _ => ?_
        rw [map_mul, add_assoc]
        ring

private theorem gamma_eq_regular_part_convolution (h : SeriesMatchingConditions c A κ γ χ) {n : ℕ} (hn : 0 < n) (i : M) (k : ℕ) :
    truncationMap R n (γ i k) = ∑ J ∈ range n, truncationMap R n (regularPartSeries A κ γ n i J) *
      truncationMap R n (monomial (J + (k + 1)) (alternatingFactorialConvolution (k + 1) J • c i ^ (J + (k + 1)))) := by
  set π := truncationMap R n
  rw [truncation_eq_iff_dvd_sub.2 (h.principal n i k), map_sum]
  simp_rw [map_mul, chi_eq_inverse_exp_convolution h hn, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ e ∈ range n, ∑ j ∈ range n, π (expMonomial (-c i) e) * π (regularPartSeries A κ γ n i (j + e)) *
        π (expMonomial (c i) (k + 1 + j))
      = ∑ e ∈ range n, ∑ j ∈ range n, π (regularPartSeries A κ γ n i (e + j)) *
          π (expMonomial (-c i) e * expMonomial (c i) (k + 1 + j)) := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, add_comm j e]
        ring
    _ = ∑ t ∈ range n, ∑ x ∈ antidiagonal t, π (regularPartSeries A κ γ n i (x.1 + x.2)) *
          π (expMonomial (-c i) x.1 * expMonomial (c i) (k + 1 + x.2)) :=
        sum_range_eq_sum_antidiagonals n (fun e j => π (regularPartSeries A κ γ n i (e + j)) *
          π (expMonomial (-c i) e * expMonomial (c i) (k + 1 + j))) fun a b hab => by
          rw [neg_exp_term_mul_exp_term, truncation_monomial_eq_zero (by omega), mul_zero]
    _ = _ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_congr rfl fun x hx => by rw [HasAntidiagonal.mem_antidiagonal.1 hx],
          ← Finset.mul_sum, ← map_sum, shifted_exp_convolution]

private def term (c : M → R) (i : M) (k J : ℕ) : PowerSeries R :=
  monomial (J + (k + 1)) (alternatingFactorialConvolution (k + 1) J • c i ^ (J + (k + 1)))

private def kernel (c : M → R) (A : M → ℕ → M → ℕ → R) (n : ℕ) :
    Matrix (M × Fin n) (M × Fin n) (PowerSeries R) :=
  Matrix.of fun p q => ∑ J ∈ range n, term c p.1 p.2 J * C (A q.1 q.2 p.1 J)

private def initialTerm (c : M → R) (n : ℕ) (p : M × Fin n) : PowerSeries R := term c p.1 p.2 0

private theorem gamma_kernel_equation (h : SeriesMatchingConditions c A κ γ χ) {n : ℕ} (p : M × Fin n) :
    truncationMap R n (γ p.1 p.2) = truncationMap R n κ * truncationMap R n (initialTerm c n p) +
      ∑ q, truncationMap R n (kernel c A n p q) * truncationMap R n (γ q.1 q.2) := by
  have hn : 0 < n := p.2.pos
  rw [gamma_eq_regular_part_convolution h hn]
  simp only [regularPartSeries, map_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single 0 (fun J _ hIndexJ => by simp [hIndexJ])
      (fun h0 => absurd (Finset.mem_range.2 hn) h0)]
    simp [initialTerm, term]
  · simp only [kernel, term, Matrix.of_apply, map_sum, map_mul, Finset.sum_mul,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun J _ => ?_
    ring

variable [DecidableEq M]

private theorem det_mul_gamma_eq_adjugate (h : SeriesMatchingConditions c A κ γ χ) {n : ℕ} (p : M × Fin n) :
    truncationMap R n ((1 - kernel c A n).det * γ p.1 p.2) =
      truncationMap R n (κ * ((1 - kernel c A n).adjugate *ᵥ initialTerm c n) p) := by
  set π := truncationMap R n
  set W := π.mapMatrix (1 - kernel c A n)
  have hWitness : W *ᵥ (fun q => π (γ q.1 q.2)) = π κ • fun q => π (initialTerm c n q) := by
    funext q
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.one_apply, map_sub, MonoidWithZeroHom.map_ite_one_zero, sub_mul,
      ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, Pi.smul_apply,
      smul_eq_mul, W]
    rw [gamma_kernel_equation h q]
    ring
  have h2 := congrFun (congrArg (W.adjugate *ᵥ ·) hWitness) p
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_smul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at h2
  have hadj : (1 - kernel c A n).adjugate.map π = W.adjugate := RingHom.map_adjugate π _
  rw [map_mul, map_mul, RingHom.map_det, RingHom.map_mulVec, hadj]
  exact h2

private theorem constant_coeff_det_one_sub_kernel (n : ℕ) : constantCoeff (1 - kernel c A n).det = 1 := by
  have hK : ∀ p q, constantCoeff (kernel c A n p q) = 0 := by
    intro p q
    simp [kernel, term, ← coeff_zero_eq_constantCoeff_apply, coeff_mul_C, coeff_monomial]
  have h1 : constantCoeff.mapMatrix (1 - kernel c A n) = 1 := by
    ext p q
    by_cases hpq : p = q <;> simp [Matrix.one_apply, hK, hpq]
  rw [RingHom.map_det, h1, Matrix.det_one]

private def kernelIndexWeight {n : ℕ} (p : M × Fin n) : M → ℤ := Pi.single p.1 (((p.2 : ℕ) : ℤ) + 1)

private def truncatedWeight (s : ℕ) {n : ℕ} (p : M × Fin n) : ℝ := max 0 (6 - (((p.2 : ℕ) : ℝ) + 1) / s)

omit [Fintype M] in
private theorem kernel_term_weight_eq (i l : M) (k k' J : ℕ) :
    (J + (k + 1)) • (Pi.single i (-1) : M → ℤ) +
        (Pi.single l ((k' : ℤ) + 1) + Pi.single i (J : ℤ)) =
      -Pi.single i ((k : ℤ) + 1) + Pi.single l ((k' : ℤ) + 1) := by
  ext x
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

omit [DecidableEq M] in
private theorem sum_cut_weights_le {s n : ℕ} (hs : 0 < s) :
    ∑ p : M × Fin n, truncatedWeight s p ≤ 36 * Fintype.card M * s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [Fintype.sum_prod_type]
  simp only [truncatedWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm (36 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_range (fun k => max 0 ((6 : ℝ) - ((k : ℝ) + 1) / s)),
    ← Finset.sum_filter_of_ne (p := fun k => k < 6 * s)]
  · refine (Finset.sum_le_card_nsmul _ _ (6 : ℝ) fun k _ => max_le (by norm_num) ?_).trans ?_
    · have : (0 : ℝ) ≤ ((k : ℝ) + 1) / s := by positivity
      linarith
    · rw [nsmul_eq_mul]
      have hcard : ((range n).filter fun k => k < 6 * s).card ≤ 6 * s :=
        (Finset.card_le_card fun k hk => by
          simp only [Finset.mem_filter] at hk; simpa using hk.2).trans (Finset.card_range _).le
      have hCardCast : ((((range n).filter fun k => k < 6 * s).card : ℕ) : ℝ) ≤ 6 * (s : ℝ) := by
        exact_mod_cast hcard
      nlinarith
  · intro k _ hk
    by_contra hlt
    apply hk
    refine max_eq_left (sub_nonpos.2 ?_)
    rw [le_div_iff₀ hs']
    have : 6 * s ≤ k := by omega
    have : ((6 * s : ℕ) : ℝ) ≤ k := by exact_mod_cast this
    push_cast at this
    linarith


omit [Fintype M] in
private theorem one_sub_kernel_entry_mem (hsum : SumIntDetClosure) {g n s : ℕ} (S : LeveledWeightedFiltration R M (2 * n))
    (hc : ∀ i, c i ∈ S.V (Pi.single i (-1)) 0 0)
    (hA : ∀ (l : M) (k : ℕ) (i : M) (j : ℕ), k < n → j < n →
      A l k i j ∈ S.V (Pi.single l (k + 1 : ℤ) + Pi.single i (j : ℤ)) 6 g)
    (p q : M × Fin n) :
    (1 - kernel c A n) p q ∈
      (truncatedSeriesRestriction hsum S s n).V (-kernelIndexWeight p + kernelIndexWeight q) (truncatedWeight s p +
          0) (g + 4 * n + 1) := by
  refine ⟨fun h => absurd h (by omega), fun m hm => ?_⟩
  have hLogBound5 : 0 ≤ truncatedWeight s p + 0 + (m : ℝ) / s :=
    add_nonneg (add_nonneg (le_max_left _ _) le_rfl) (by positivity)
  have hk := p.2.isLt
  refine S.mono _ _ _ (g + 4 * n + 1) _ le_rfl (le_truncation_level (by omega)) ?_
  rw [Matrix.sub_apply, map_sub, sub_eq_add_neg]
  refine S.add_mem _ _ _ _ _ ?_ (S.neg_mem _ _ _ _ ?_)
  · rw [Matrix.one_apply]
    split_ifs with hpq
    · subst hpq
      rw [neg_add_cancel, coeff_one]
      split_ifs
      · exact S.mono _ _ _ _ _ hLogBound5 (Nat.zero_le _) S.one_mem
      · exact S.zero_mem _ _ _
    · simpa using S.zero_mem (-kernelIndexWeight p + kernelIndexWeight q) (truncatedWeight s p + 0 + m / s) (g + 4 * n)
  · simp only [kernel, Matrix.of_apply, map_sum]
    refine S.mono _ _ _ (g + 3 * n + n) _ le_rfl (by omega) ?_
    refine (hsum R M (2 * n) S).1 ℕ (range n) _ _ _ (g + 3 * n) n
      (by rw [Finset.card_range]; exact Nat.lt_two_pow_self.le) fun J hIndexJ => ?_
    rw [Finset.mem_range] at hIndexJ
    rw [term, coeff_mul_C, coeff_monomial]
    split_ifs with hm'
    · subst hm'
      have hmem := S.mul_mem _ _ _ _ _ _ _ _
        (exp_convolution_smul_mem hsum S (o := (p.2 : ℕ) + 1) (J := J) (by omega)
          (pow_mem_smul_weight S (hc p.1) (J + ((p.2 : ℕ) + 1))))
        (hA q.1 q.2 p.1 J q.2.isLt hIndexJ)
      rw [kernel_term_weight_eq] at hmem
      have h1 : (6 : ℝ) - (((p.2 : ℕ) : ℝ) + 1) / s ≤ truncatedWeight s p := le_max_right _ _
      have h2 : (((p.2 : ℕ) : ℝ) + 1) / s ≤ ((J + ((p.2 : ℕ) + 1) : ℕ) : ℝ) / s := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        push_cast
        linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
      exact S.mono _ _ _ _ _ (by linarith) (by omega) hmem
    · rw [zero_mul]
      exact S.zero_mem _ _ _

omit [Fintype M] in
private theorem source_vector_entry_mem (hsum : SumIntDetClosure) {g n s : ℕ} (S : LeveledWeightedFiltration R M (2 * n))
    (hc : ∀ i, c i ∈ S.V (Pi.single i (-1)) 0 0) (q : M × Fin n) :
    initialTerm c n q ∈ (truncatedSeriesRestriction hsum S s n).V (-kernelIndexWeight q) 0 (g + 4 * n + 1) := by
  refine ⟨fun h => absurd h (by omega), fun m hm => ?_⟩
  have hk := q.2.isLt
  rw [initialTerm, term, coeff_monomial]
  split_ifs with hm'
  · have h := exp_convolution_smul_mem hsum S (o := (q.2 : ℕ) + 1) (J := 0) (by omega)
      (pow_mem_smul_weight S (hc q.1) (0 + ((q.2 : ℕ) + 1)))
    have hw : (0 + ((q.2 : ℕ) + 1)) • (Pi.single q.1 (-1) : M → ℤ) = -kernelIndexWeight q := by
      ext x
      simp only [kernelIndexWeight, Pi.neg_apply, Pi.smul_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [hw] at h
    exact S.mono _ _ _ _ _ (by positivity) (le_trans (by omega) (le_truncation_level (by omega))) h
  · exact S.zero_mem _ _ _

private theorem adjugate_entry_mem (hsum : SumIntDetClosure) {g n s : ℕ} (S : LeveledWeightedFiltration R M (2 * n))
    (hc : ∀ i, c i ∈ S.V (Pi.single i (-1)) 0 0)
    (hA : ∀ (l : M) (k : ℕ) (i : M) (j : ℕ), k < n → j < n →
      A l k i j ∈ S.V (Pi.single l (k + 1 : ℤ) + Pi.single i (j : ℤ)) 6 g)
    (p q : M × Fin n) :
    (1 - kernel c A n).adjugate p q ∈ (truncatedSeriesRestriction hsum S s n).V (-kernelIndexWeight p + kernelIndexWeight q)
      (∑ x : M × Fin n, truncatedWeight s x)
      (Fintype.card (M × Fin n) * (g + 4 * n + 1 + Fintype.card (M × Fin n))) := by
  rw [Matrix.adjugate_apply]
  have h := (hsum _ M (2 * n) (truncatedSeriesRestriction hsum S s n)).2.2 (M × Fin n)
    ((1 - kernel c A n).updateRow q (Pi.single p 1))
    (Function.update (fun x => -kernelIndexWeight x) q (-kernelIndexWeight p)) kernelIndexWeight
    (Function.update (truncatedWeight s) q 0) 0 (g + 4 * n + 1) ?_
  · have hw : ∑ x, (Function.update (fun x => -kernelIndexWeight x) q (-kernelIndexWeight p) x + kernelIndexWeight x) =
        -kernelIndexWeight p + kernelIndexWeight q := by
      rw [Finset.sum_eq_single q (fun x _ hx => by simp [hx]) (by simp)]
      simp
    rw [hw] at h
    refine (truncatedSeriesRestriction hsum S s n).mono _ _ _ _ _ (Finset.sum_le_sum fun x _ => ?_) le_rfl h
    by_cases hx : x = q
    · simp [hx, truncatedWeight]
    · simp [Function.update_of_ne hx]
  · intro x y
    by_cases hx : x = q
    · subst hx
      rw [Matrix.updateRow_self]
      simp only [Function.update_self, Pi.zero_apply, add_zero]
      by_cases hy : y = p
      · subst hy
        rw [Pi.single_eq_same, neg_add_cancel]
        exact (truncatedSeriesRestriction hsum S s n).mono _ _ _ _ _ le_rfl (Nat.zero_le _)
          (truncatedSeriesRestriction hsum S s n).one_mem
      · rw [Pi.single_eq_of_ne hy]
        exact (truncatedSeriesRestriction hsum S s n).zero_mem _ _ _
    · rw [Matrix.updateRow_ne hx, Function.update_of_ne hx, Function.update_of_ne hx]
      exact one_sub_kernel_entry_mem hsum S hc hA x y

private theorem truncation_level_le_fifth_power {g n N : ℕ} (hn : n ≤ g) (hN : N ≤ g * g) :
    truncationLevel n (N * (g + 4 * n + 1 + N) + (g + 4 * n + 1) + N) ≤ (g + 2) ^ 5 := by
  have hE : g + 4 * n + 1 ≤ 5 * g + 1 := by omega
  have hX := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hN (Nat.add_le_add hE hN)) hE) hN
  have hP : (g + 2) ^ 5 = (g + 1) * (g * g * (5 * g + 1 + g * g) + (5 * g + 1) + g * g) +
      (4 * g ^ 4 + 33 * g ^ 3 + 73 * g ^ 2 + 74 * g + 31) := by ring
  calc truncationLevel n (N * (g + 4 * n + 1 + N) + (g + 4 * n + 1) + N)
      ≤ (n + 1) * (N * (g + 4 * n + 1 + N) + (g + 4 * n + 1) + N) := Nat.sub_le _ _
    _ ≤ (g + 1) * (g * g * (5 * g + 1 + g * g) + (5 * g + 1) + g * g) :=
        Nat.mul_le_mul (by omega) hX
    _ ≤ (g + 2) ^ 5 := by
        rw [hP]
        exact Nat.le_add_right _ _

private theorem fifth_power_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) :
    (b + 2) ^ 5 ≤ G' b := by
  have h0 : 4 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (show 2 ≤ b + 2 by omega) 2
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.1.2 b)
  have h2 : (G b + 2) ^ 3 ≤ G (G b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.1.2 (G b))
  have h3 : ((b + 2) ^ 2) ^ 3 ≤ (G b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (b + 2) ^ 5 ≤ ((b + 2) ^ 2) ^ 3 := (pow_mul (b + 2) 2 3).symm ▸ Nat.pow_le_pow_right
    (by omega) (by norm_num)
  have hGDivE : ∀ x, x ≤ G x := fun x =>
    le_trans (by omega : x ≤ x + 2) ((Nat.le_self_pow (by omega) (x + 2)).trans (hG.1.2 x))
  calc (b + 2) ^ 5 ≤ G (G b) := h4.trans (h3.trans h2)
    _ = G^[2] b := rfl
    _ ≤ G^[99] b := Function.monotone_iterate_of_id_le hGDivE (by norm_num : 2 ≤ 99) b
    _ ≤ G' b := hG.2 b

end TruncatedKernelElimination

open TruncatedKernelElimination in
theorem truncated_kernel_elimination : TruncatedKernelElimination := by
  intro hsum G G' hG R M _ _ _ _ g n S c A κ γ χ s hs hg h hc hA
  have hN : Fintype.card (M × Fin n) ≤ g * g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hbound := (truncation_level_le_fifth_power (n := n) (by omega) hN).trans (fifth_power_le_lift hG g)
  have hθ := (hsum _ M (2 * n) (truncatedSeriesRestriction hsum S s n)).2.2 (M × Fin n) (1 - kernel c A n)
    (fun x => -kernelIndexWeight x) kernelIndexWeight (truncatedWeight s) 0 (g + 4 * n + 1) (one_sub_kernel_entry_mem hsum S hc hA)
  simp only [neg_add_cancel, Finset.sum_const_zero, Pi.zero_apply, add_zero] at hθ
  refine ⟨(1 - kernel c A n).det, fun l k => if hk : k < n then
      ((1 - kernel c A n).adjugate *ᵥ initialTerm c n) (l, ⟨k, hk⟩) else 0,
    constant_coeff_det_one_sub_kernel n, fun m hm => ?_, fun l k hk => ⟨fun m hm => ?_, ?_⟩⟩
  · refine S.mono _ _ _ _ _ ?_ (le_trans (truncation_level_mono n (by omega)) hbound)
      (hθ.2 m hm)
    linarith [sum_cut_weights_le (M := M) (n := n) hs]
  · simp only [hk, ↓reduceDIte]
    have hδ : ((1 - kernel c A n).adjugate *ᵥ initialTerm c n) (l, ⟨k, hk⟩) ∈
        (truncatedSeriesRestriction hsum S s n).V (-kernelIndexWeight (l, ⟨k, hk⟩)) (∑ x : M × Fin n, truncatedWeight s x)
          (Fintype.card (M × Fin n) * (g + 4 * n + 1 + Fintype.card (M × Fin n)) + (g + 4 * n + 1) +
            Fintype.card (M × Fin n)) := by
      simp only [Matrix.mulVec, dotProduct]
      refine (hsum _ M (2 * n) (truncatedSeriesRestriction hsum S s n)).1 (M × Fin n) univ _ _ _ _
        (Fintype.card (M × Fin n))
        (by rw [Finset.card_univ]; exact Nat.lt_two_pow_self.le) fun q _ => ?_
      have hm := (truncatedSeriesRestriction hsum S s n).mul_mem _ _ _ _ _ _ _ _
        (adjugate_entry_mem hsum S hc hA (l, ⟨k, hk⟩) q) (source_vector_entry_mem hsum (g := g) S hc q)
      rw [add_neg_cancel_right] at hm
      exact (truncatedSeriesRestriction hsum S s n).mono _ _ _ _ _ (le_of_eq (add_zero _)) le_rfl hm
    have hw : (Pi.single l (-(k + 1) : ℤ) : M → ℤ) = -kernelIndexWeight (l, ⟨k, hk⟩) := by
      rw [kernelIndexWeight, ← Pi.single_neg, neg_add]
    rw [hw]
    refine S.mono _ _ _ _ _ ?_ hbound (hδ.2 m hm)
    linarith [sum_cut_weights_le (M := M) (n := n) hs]
  · simp only [hk, ↓reduceDIte]
    exact truncation_eq_iff_dvd_sub.1 (det_mul_gamma_eq_adjugate h (l, ⟨k, hk⟩))

end ArithmeticResults.Curves2
