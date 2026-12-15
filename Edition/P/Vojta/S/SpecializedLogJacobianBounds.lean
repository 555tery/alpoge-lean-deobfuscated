/- Reading edition
Combines polynomial size estimates, specialization identities for derivatives and
determinants, and coordinate height bounds to control place sums of logarithmic Jacobians
outside an exceptional set.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications
import P.Arithmetic.S.SmallPolynomialClosureEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field
open Fintype (card)

namespace SpecialisedFrameBound

theorem le_growth18 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem add_two_le_growth2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

theorem two_mul_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 2 * b ≤ (b + 2) * (b + 2) := by nlinarith
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem four_factor_product_le_growth {G : ℕ → ℕ} (hG : Good G) {b p q r s : ℕ} (hp : p ≤ b) (hq : q ≤ b) (hr : r ≤ b)
    (hs : s ≤ b) : p * q * r * s ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  refine (show p * q * r * s ≤ b * b * b * b by gcongr).trans ?_
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b <;> norm_num
  calc b * b * b * b ≤ (b + 2) ^ 4 := by
        rw [show (b + 2) ^ 4 = (b + 2) * (b + 2) * (b + 2) * (b + 2) by ring]
        gcongr <;> omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem growth_iterate_mono14 {G : ℕ → ℕ} (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (le_growth18 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

theorem add_le_iterate {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by omega) (two_mul_le_growth hG (G^[i] b))

theorem iterate_le_of_lift {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (growth_iterate_mono14 hL.1 hi le_rfl).trans (hL.2 b)

theorem bounded_mono119 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (ht : Exceptional2 e t) :
    Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bounded_mono119 h hb, hz⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  exceptional_mono h hx


theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, support_monomial]
  simp only [one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem bounded_rename25 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem bounded_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) := by
  refine ⟨(ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.total_degree_pderiv_le P i).trans (hP.1.trans (by omega)), ?_⟩
  have h := ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_pderiv_le4 P i
  change ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 (pderiv i P) ≤ 2 ^ (2 * g)
  have h2 : ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 P ≤ 2 ^ g := hP.2
  calc ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 (pderiv i P) ≤ P.totalDegree * ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 P := h
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) h2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

section Point
variable {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F)

theorem val_eq_phi_of_mem13 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold ArithmeticCore.V.RationalPoint2.val
  simp [h]

theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem13 z (one_mem z.A)]
  exact map_one z.φ

theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem13 z (zero_mem z.A)]
  exact map_zero z.φ

theorem mem_and_val_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_phi_of_mem13 z (mul_mem hx hy), val_eq_phi_of_mem13 z hx, val_eq_phi_of_mem13 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem sum_mem_and_val_sum7 {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  have hs : (∑ i ∈ s, f i) = ((∑ i ∈ s, (⟨f i, hf i⟩ : z.A) : z.A) : K) := by
    rw [AddSubmonoidClass.coe_finsetSum]
  have hm : (∑ i ∈ s, f i) ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_eq_phi_of_mem13 z hm]
  simp_rw [val_eq_phi_of_mem13 z (hf _)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext hs

theorem aeval_mem_and_val_aeval26 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  let wLift2 : ι → z.A := fun i => ⟨w i, hw i⟩
  have hs : aeval w P = ((aeval wLift2 P : z.A) : K) := by
    rw [← z.A.subtype_apply, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
    rfl
  have hm : aeval w P ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_eq_phi_of_mem13 z hm]
  have : (⟨aeval w P, hm⟩ : z.A) = aeval wLift2 P := Subtype.ext hs
  rw [this, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
  congr 2
  funext i
  rw [RingHom.toIntAlgHom_apply, val_eq_phi_of_mem13 z (hw i)]

theorem det_mem_and_val_det7 {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let MeasureStatement : Matrix ι ι z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hs : M.det = ((MeasureStatement.det : z.A) : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  have hm : M.det ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [val_eq_phi_of_mem13 z hm]
  have : (⟨M.det, hm⟩ : z.A) = MeasureStatement.det := Subtype.ext hs
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [MeasureStatement, val_eq_phi_of_mem13 z (hM i j)]

theorem val_inv_properties {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← mem_and_val_mul z hy hy', mul_inv_cancel₀ h0, val_one2]
  exact ⟨left_ne_zero_of_mul_eq_one h1, (eq_inv_of_mul_eq_one_right h1)⟩

end Point

theorem derivation_aeval_int4 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem log_height_coord_le_of_first_eq_one {F : Type} [Field F] [NumberField F] {M : ℕ} (X : Fin (M + 1) → F) (h0 : X 0 = 1)
    (m : Fin (M + 1)) : logHeight₁ (X m) ≤ logHeight X := by
  rw [logHeight₁_eq_logHeight]
  have : ![X m, 1] = X ∘ ![m, 0] := by
    funext i
    fin_cases i <;> simp [h0]
  rw [this]
  exact logHeight_comp_le _ _

theorem log_height_one_eq_finrank_mul_ht {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem one_le_discriminant_factor (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

def includeRelationVariables {n : ℕ} {ν : Type} (p : ν) : Option (Fin n) → Fin n ⊕ ν := fun o => o.elim (Sum.inr p) Sum.inl

theorem index_map_injective {n : ℕ} {ν : Type} (p : ν) : Function.Injective (includeRelationVariables (n := n) p) := by
  intro a b h
  cases a <;> cases b <;> simp_all [includeRelationVariables]

theorem pderiv_rename_other_right_eq_zero {n : ℕ} {ν : Type} [DecidableEq ν] {p q : ν} (h : q ≠ p)
    (Q : MvPolynomial (Option (Fin n)) ℤ) : pderiv (Sum.inr q) (rename (includeRelationVariables p) Q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hq => ?_
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hq)
  cases o <;> simp_all [includeRelationVariables]

theorem tangent_of_specialised_derivations {K F : Type} [Field K] [CharZero K] [Field F] {n : ℕ} {ν : Type} [Fintype ν]
    [DecidableEq ν] (shiftDerivation : Fin n → Derivation ℚ K K) (ξ : Fin n ⊕ ν → K) (ρ : ν → MvPolynomial (Fin n ⊕ ν) ℤ)
    (hρ : ∀ i, aeval ξ (ρ i) = 0) (hShiftDelta2 : ∀ s t, shiftDerivation s (ξ (Sum.inl t)) = if t = s then 1 else 0)
    (z : ArithmeticCore.V.RationalPoint2 K F) (hξ : ∀ l, ξ l ∈ z.A) (hShiftMem7 : ∀ s l, shiftDerivation s (ξ l) ∈ z.A)
    (hJacobianNeZero : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (ρ i))).det ≠ 0) :
    IsTangentData ρ (fun l => z.val (ξ l)) fun s l => z.val (shiftDerivation s (ξ l)) := by
  refine ⟨fun i => ?_, hJacobianNeZero, fun s t => ?_, fun s i => ?_⟩
  · rw [← (aeval_mem_and_val_aeval26 z ξ hξ (ρ i)).2, hρ i, val_zero2]
  · show z.val (shiftDerivation s (ξ (Sum.inl t))) = _
    rw [hShiftDelta2 s t]
    by_cases h : s = t
    · subst h; simp [val_one2]
    · simp [Ne.symm h, h, val_zero2]
  · have hp : ∀ l, aeval ξ (pderiv l (ρ i)) ∈ z.A := fun l => (aeval_mem_and_val_aeval26 z ξ hξ _).1
    have hm : ∀ l, aeval ξ (pderiv l (ρ i)) * shiftDerivation s (ξ l) ∈ z.A := fun l => mul_mem (hp l) (hShiftMem7 s l)
    have key := sum_mem_and_val_sum7 z Finset.univ _ hm
    rw [← derivation_aeval_int4, hρ i, map_zero, val_zero2] at key
    rw [key.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mem_and_val_mul z (hp l) (hShiftMem7 s l), (aeval_mem_and_val_aeval26 z ξ hξ _).2, mul_comm]

theorem det_specialised_jacobian_ne_zero {K F : Type} [Field K] [Field F] {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (ξ : Fin n ⊕ ν → K) (Q : ν → MvPolynomial (Option (Fin n)) ℤ) (z : ArithmeticCore.V.RationalPoint2 K F) (hξ : ∀ l, ξ l ∈ z.A)
    (hQ : ∀ p, z.val (aeval (ξ ∘ includeRelationVariables p) (pderiv none (Q p))) ≠ 0) :
    (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (includeRelationVariables i) (Q i)))).det ≠ 0 := by
  have hdiag : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (includeRelationVariables i) (Q i)))) =
      Matrix.diagonal fun p => z.val (aeval (ξ ∘ includeRelationVariables p) (pderiv none (Q p))) := by
    ext i j
    by_cases h : i = j
    · subst h
      have he : (Sum.inr i : Fin n ⊕ ν) = includeRelationVariables i none := rfl
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, he, pderiv_rename (index_map_injective i), aeval_rename,
        (aeval_mem_and_val_aeval26 z (ξ ∘ includeRelationVariables i) (fun o => hξ _) _).2]
      rfl
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ h, pderiv_rename_other_right_eq_zero (Ne.symm h), map_zero]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => hQ p

theorem mul_le_growth_of_le_add_two {G : ℕ → ℕ} (hG : Good G) {b p q : ℕ} (hp : p ≤ b + 2) (hq : q ≤ b + 2) : p * q ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc p * q ≤ (b + 2) * (b + 2) := Nat.mul_le_mul hp hq
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem det_mem_and_tangent_log_minor_eq_val_det {K F ι : Type} [Field K] [CharZero K] [Field F] {n : ℕ} (shiftDerivation : Fin n → Derivation ℚ K K) (ξ : ι → K)
    (z : ArithmeticCore.V.RationalPoint2 K F) (I : Fin n → ι) (h0 : ∀ t, ξ (I t) ≠ 0) (hA : ∀ t, ξ (I t) ∈ z.A)
    (hinv : ∀ t, (ξ (I t))⁻¹ ∈ z.A) (hShiftMem7 : ∀ s t, shiftDerivation s (ξ (I t)) ∈ z.A) :
    (Matrix.of fun i j => shiftDerivation j (ξ (I i)) / ξ (I i)).det ∈ z.A ∧
      tangentLogMinor (fun l => z.val (ξ l)) (fun s l => z.val (shiftDerivation s (ξ l))) I =
        z.val (Matrix.of fun i j => shiftDerivation j (ξ (I i)) / ξ (I i)).det := by
  have hM : ∀ i j, (Matrix.of fun i j => shiftDerivation j (ξ (I i)) / ξ (I i)) i j ∈ z.A := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (hShiftMem7 j i) (hinv i)
  refine ⟨(det_mem_and_val_det7 z _ hM).1, ?_⟩
  rw [(det_mem_and_val_det7 z _ hM).2, tangentLogMinor, ← Matrix.det_transpose]
  congr 1
  ext s t
  simp only [Matrix.transpose_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [mem_and_val_mul z (hShiftMem7 t s) (hinv s), (val_inv_properties z (hA s) (hinv s) (h0 s)).2]

theorem weighted_height_sum_le_projective {F ι : Type} [Field F] [NumberField F] [Fintype ι] {M : ℕ} (x : ι → F)
    (X : Fin (M + 1) → F) (hXZeroEq4 : X 0 = 1) (c g g₀ : ℕ) (hx : ∀ l, ht (x l) ≤ c * (1 + ∑ m, ht (X m)))
    (hc : (g + 1) * card ι * c * (M + 1) ≤ g₀ + 1) :
    (1 / (g₀ + 1) : ℝ) * ∑ l, logHeight₁ (x l) ≤ (1 / (g + 1) : ℝ) * logHeight X + (finrank ℚ F : ℝ) := by
  set d : ℝ := (finrank ℚ F : ℝ)
  set H : ℝ := logHeight X
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 0 ≤ H := logHeight_nonneg X
  have hX : ∑ m, ht (X m) ≤ (M + 1) * (H / d) := by
    have : ∀ m, ht (X m) ≤ H / d := fun m => by
      rw [ht]
      exact div_le_div_of_nonneg_right (log_height_coord_le_of_first_eq_one X hXZeroEq4 m) hd.le
    calc ∑ m, ht (X m) ≤ ∑ _m : Fin (M + 1), H / d := Finset.sum_le_sum fun m _ => this m
      _ = (M + 1) * (H / d) := by simp
  have hl : ∀ l, logHeight₁ (x l) ≤ c * d + c * (M + 1) * H := fun l => by
    rw [log_height_one_eq_finrank_mul_ht]
    have h1 := hx l
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    calc d * ht (x l) ≤ d * (c * (1 + (M + 1) * (H / d))) := by gcongr; exact h1.trans (by gcongr)
      _ = c * d + c * (M + 1) * H := by field_simp
  have hsum : ∑ l, logHeight₁ (x l) ≤ card ι * (c * d + c * (M + 1) * H) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : ι, (c * d + c * (M + 1) * H) := Finset.sum_le_sum fun l _ => hl l
      _ = card ι * (c * d + c * (M + 1) * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcR : ((g : ℝ) + 1) * card ι * c * (M + 1) ≤ g₀ + 1 := by exact_mod_cast hc
  have hA : (card ι : ℝ) * c ≤ g₀ + 1 := by
    refine le_trans ?_ hcR
    have h0 : (0 : ℝ) ≤ card ι * c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (g + 1) * (M + 1) by nlinarith) h0]
  have hpos : (0 : ℝ) < g₀ + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  refine hsum.trans ?_
  have hg : (0 : ℝ) < g + 1 := by positivity
  have e1 : (card ι : ℝ) * (c * d) ≤ (g₀ + 1) * d := by nlinarith
  have e2 : (card ι : ℝ) * (c * (M + 1) * H) ≤ (g₀ + 1) * (1 / (g + 1) * H) := by
    rw [← mul_assoc, one_div, ← div_eq_inv_mul, mul_div_assoc']
    rw [le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_right hcR hH]
  nlinarith

end SpecialisedFrameBound

open SpecialisedFrameBound in
theorem specialised_frame_bound_of_estimates : SpecializedJacobianOfTangentBound := by
  intro G G' hGLePow hL hR hF g P T B _ u hBControl hDual3 hB hu hIndexJ
  classical
  obtain ⟨hAlgSizeOf, hGrowthProp, -, -, -, -, hFiniteDegreeSteps, hSizeG, -⟩ := hL
  have hG : Good G := hGLePow.1
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hBControl.2.1 }
  have hx : ∀ b, AlgOfSize2 g E.y (P.x b) := hBControl.2.2.1
  have hT : Function.Injective T := hBControl.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := hBControl.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := hBControl.1; omega
  have hg2 : g + 2 ≤ G g := add_two_le_growth2 hG g
  have hIterBound2 : G g + 2 ≤ G (G g) := add_two_le_growth2 hG (G g)
  have hGSmall : G (G g) + 2 ≤ G (G (G g)) := add_two_le_growth2 hG (G (G g))
  have hgBound6 : G (G (G g)) + 2 ≤ G (G (G (G g))) := add_two_le_growth2 hG (G (G (G g)))
  have hScaleBound7 : ∀ β i, AlgOfSize2 (G g) E.y (u β i) := fun β i =>
    (hGrowthProp E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    hIndexJ β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb hQNonneg hQLower using fun p : B × Fin P.n => hFiniteDegreeSteps E (G g) (u p.1 p.2) (hScaleBound7 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have hXi11 : ∀ p, ξ ∘ includeRelationVariables p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (includeRelationVariables p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, hXi11]
    exact hQNonneg p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := mul_le_growth_of_le_add_two hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have hXi9 : ∀ l, AlgOfSize2 (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact alg_of_size_mono2 (le_growth18 hG g) (hx (T t))
    · exact hScaleBound7 p.1 p.2
  obtain ⟨generators3, hGenerators2, hHeight⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => alg_of_size_mono2 (le_growth18 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact hXi9 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.auxProof]
      exact IntermediateField.mem_top)

  have hCubeLower : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → AlgOfSize2 (G^[k] g) E.y f → AlgOfSize2 (G' g) E.y f :=
    fun hk hf => alg_of_size_mono2 (iterate_le_of_lift hGLePow hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, AlgOfSize2 k E.y f → AlgOfSize2 (G k) E.y f⁻¹ :=
    fun hf => (hAlgSizeOf E _ _ _ hf hf).2.2.2.1
  have hDerivationAux : ∀ s (p : B × Fin P.n), AlgOfSize2 (G (G (G g))) E.y (P.shiftDerivation s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → AlgOfSize2 (G (G g)) E.y (m : P.K) := fun m hm =>
      (hAlgSizeOf E _ _ _ (hScaleBound7 p.1 p.2) (hScaleBound7 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine hSizeG E (G (G g)) (P.shiftDerivation s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (alg_of_size_mono2 (le_growth18 hG _) (hScaleBound7 p.1 p.2))
    show AlgOfSize2 (G (G g)) E.y (P.shiftDerivation s (P.x (T l)))
    rw [hDual3 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have hInvSize : ∀ β, AlgOfSize2 (G^[6] g) E.y (P.logJacobian2 (u β))⁻¹ := by
    intro β
    have hEntryBound : ∀ i j, AlgOfSize2 (G (G (G (G g)))) E.y (P.shiftDerivation j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (hAlgSizeOf E _ _ _ (hDerivationAux j (β, i))
        (alg_of_size_mono2 (le_growth18 hG _) (hInv (hScaleBound7 β i)))).2.1
    have hDetAux4 := (hGrowthProp E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.shiftDerivation j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) hEntryBound
    exact hInv hDetAux4
  have hQProp : ∀ p : B × Fin P.n, AlgOfSize2 (G^[5] g) E.y (aeval (ξ ∘ includeRelationVariables p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((hGrowthProp E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ includeRelationVariables p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, bounded_mono119 (two_mul_le_growth hG _) (bounded_pderiv (hQb p) none),
        bounded_one _, by simp, by simp⟩)
    rw [hXi11]
    cases o with
    | none => exact alg_of_size_mono2 ((le_growth18 hG _).trans (le_growth18 hG _)) (hScaleBound7 p.1 p.2)
    | some t => exact alg_of_size_mono2 (growth_iterate_mono14 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let GeometricPointStabilizers := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let hEAux7 := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.shiftDerivation q.1 (u q.2.1 q.2.2)
  let hFamilyEq := Finset.univ.image fun β => (P.logJacobian2 (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ includeRelationVariables p) (pderiv none (Q p)))⁻¹
  refine ⟨generators3 ∪ Finset.univ.image ξ ∪ GeometricPointStabilizers ∪ hEAux7 ∪ hFamilyEq ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := hGenerators2.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have finiteness_branch_of_auxiliary_results : GeometricPointStabilizers.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have slotLabels : hEAux7.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact mul_le_growth_of_le_add_two hG (by omega) (by omega))
    have widthFactor : hFamilyEq.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have hPowerLower2 : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (generators3 ∪ Finset.univ.image ξ ∪ GeometricPointStabilizers ∪ hEAux7 ∪ hFamilyEq ∪ E6).card ≤
        generators3.card + (Finset.univ.image ξ).card + GeometricPointStabilizers.card + hEAux7.card + hFamilyEq.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have h6 : 6 * G (G g) ≤ G (G (G g)) := mul_le_growth_of_le_add_two hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := iterate_le_of_lift hGLePow (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, GeometricPointStabilizers, hEAux7, hFamilyEq, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact hCubeLower (k := 2) (by norm_num) (hGenerators2.2 f hf)
    · exact hCubeLower (k := 1) (by norm_num) (hXi9 l)
    · exact hCubeLower (k := 2) (by norm_num) (hInv (hScaleBound7 p.1 p.2))
    · exact hCubeLower (k := 3) (by norm_num) (hDerivationAux q.1 q.2)
    · exact hCubeLower (by norm_num) (hInvSize β)
    · exact hCubeLower (by norm_num) (hQProp p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ generators3 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ GeometricPointStabilizers ∨ f ∈ hEAux7 ∨ f ∈ hFamilyEq ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have hXiMem : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hInvMem18 : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have hDerivMem7 : ∀ s l, P.shiftDerivation s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.shiftDerivation s (P.x (T t)) ∈ z.A
      rw [hDual3 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have hValMem2 : ∀ β, (P.logJacobian2 (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have hQLeAux : ∀ p, (aeval (ξ ∘ includeRelationVariables p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have hQAux2 : ∀ p, z.val (aeval (ξ ∘ includeRelationVariables p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (val_inv_properties z (aeval_mem_and_val_aeval26 z (ξ ∘ includeRelationVariables p) (fun o => hXiMem _) _).1 (hQLeAux p) (by rw [hXi11]; exact hQLower p)).1
  have htan := tangent_of_specialised_derivations (fun s => P.shiftDerivation s) ξ ρ hρ (fun s t => hDual3 t s) z hXiMem hDerivMem7
    (det_specialised_jacobian_ne_zero ξ Q z hXiMem hQAux2)
  have hBounded3 : ∀ p, Bounded2 (G (G (G g))) (ρ p) := fun p =>
    bounded_rename25 (index_map_injective p) (bounded_mono119 (le_growth18 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) hBounded3 F _ _ htan with hex | hineq
  · exact Or.inl (exceptional_mono (iterate_le_of_lift hGLePow (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.logJacobian2 (u β)) ∈ z.A ∧ tangentLogMinor (fun l => z.val (ξ l))
      (fun s l => z.val (P.shiftDerivation s (ξ l))) (I β) = z.val (P.logJacobian2 (u β)) := fun β =>
    det_mem_and_tangent_log_minor_eq_val_det (fun s => P.shiftDerivation s) ξ z (I β) (fun t => hu0 β t) (fun t => hXiMem _) (fun t => hInvMem18 (β, t))
      (fun s t => hDerivMem7 s _)
  have hNonzero : ∀ β, tangentLogMinor (fun l => z.val (ξ l)) (fun s l => z.val (P.shiftDerivation s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (val_inv_properties z (hfr β).1 (hValMem2 β) (hIndexJ β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => hNonzero (a w)) (fun w => hNonzero (b w))
  have heq : placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i)) a b =
      placeLogSum (tangentLogMinor (fun l => z.val (ξ l)) (fun s l => z.val (P.shiftDerivation s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.logJacobian2 (u β))) =
        fun β => tangentLogMinor (fun l => z.val (ξ l)) (fun s l => z.val (P.shiftDerivation s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (four_factor_product_le_growth hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := weighted_height_sum_le_projective (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, val_one2]) (G (G g)) g (G (G (G g)))
    (fun l => hHeight F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  set d := finrank ℚ F
  have hParameterBounds3 : d + G (G (G (G g)) + d) ≤ G' (g + d) := by
    have h1 : G (G (G g)) ≤ G^[3] (g + d) := growth_iterate_mono14 hG (le_refl 3) (Nat.le_add_right g d)
    have h2 : d ≤ G^[3] (g + d) := growth_iterate_mono14 hG (Nat.zero_le 3) (Nat.le_add_left d g)
    have h3 : G (G (G (G g)) + d) ≤ G^[5] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 (add_le_iterate hG h1 h2)
    have h4 : d ≤ G^[5] (g + d) := growth_iterate_mono14 hG (Nat.zero_le 5) (Nat.le_add_left d g)
    exact (add_le_iterate hG h4 h3).trans (iterate_le_of_lift hGLePow (by norm_num) _)
  have hParameterBoundsReal : (d : ℝ) + G (G (G (G g)) + d) ≤ G' (g + d) := by exact_mod_cast hParameterBounds3
  have hLBound2 := one_le_discriminant_factor F
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  simp only [growthValue]
  nlinarith

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
