/- Reading edition
Clears signed powers in logarithmic coordinate polynomials and combines evaluation
identities with weighted degree estimates to obtain bounded rescaling formulas for
homogenized Witt charts.
-/

module
public import P.Vojta.W.WittChartHomogenizationAndReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar ArithmeticCore.UniformSelection.Approximation3
open Fintype (card)

private theorem weighted_degeneration_mono {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P : MvPolynomial σ R}
    (h : WeightedDegeneration w a P) (hab : a ≤ b) : WeightedDegeneration w b P := fun d hd => (h d hd).trans hab

private theorem weighted_degeneration_mul {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a b : ℕ} {P Q : MvPolynomial σ R}
    (hP : WeightedDegeneration w a P) (hQ : WeightedDegeneration w b Q) : WeightedDegeneration w (a + b) (P * Q) := by
  classical
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (hP x hx) (hQ y hy)

private theorem weighted_degeneration_X {σ R : Type} [CommSemiring R] (w : σ → ℕ) (v : σ) :
    WeightedDegeneration w (w v) (X v : MvPolynomial σ R) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single v 1) (1 : R)).support := hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd')]
  simp [Finsupp.weight_apply]

private theorem weighted_degeneration_C {σ R : Type} [CommSemiring R] (w : σ → ℕ) (r : R) :
    WeightedDegeneration w 0 (C r : MvPolynomial σ R) := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.mp (support_monomial_subset hd)]
  simp

private theorem weighted_degeneration_pow2 {σ R : Type} [CommSemiring R] {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (h : WeightedDegeneration w a P) (k : ℕ) : WeightedDegeneration w (k * a) (P ^ k) := by
  induction k with
  | zero => simpa using weighted_degeneration_C (R := R) w 1
  | succ k ih => exact weighted_degeneration_mono (by rw [pow_succ]; exact weighted_degeneration_mul ih h) (by rw [Nat.succ_mul])

private theorem weighted_degeneration_prod {σ R α : Type} [CommSemiring R] {w : σ → ℕ} {s : Finset α} {f : α → ℕ}
    {g : α → MvPolynomial σ R} (h : ∀ i ∈ s, WeightedDegeneration w (f i) (g i)) :
    WeightedDegeneration w (∑ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_degeneration_C (R := R) w 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact weighted_degeneration_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private abbrev liftedLevels (ι : Type) (m : ℕ) : Option ι ⊕ ι → ℕ := fun _ => m + 1

private def baseCoord3 {ι : Type} (m : ℕ) (o : Option ι) : CoordIndex (liftedLevels ι m) :=
  ⟨(Sum.inl o, 0), Nat.succ_pos m⟩

private def liftedCoord3 {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) : WittReductionVar n m → CoordIndex (liftedLevels ι m)
  | Sum.inl v => ⟨(Sum.inl (v.1.map e.symm), (v.2 : ℕ)), v.2.isLt⟩
  | Sum.inr i => ⟨(Sum.inr (e.symm i), 0), Nat.succ_pos m⟩

private def frobeniusWeight (p : ℕ) {κ : Type} {dep : κ → ℕ} (v : CoordIndex dep) : ℕ := p ^ v.1.2

private theorem weight_liftedCoord (p : ℕ) {ι : Type} {n m : ℕ} (e : ι ≃ Fin n) (v : WittReductionVar n m) :
    frobeniusWeight p (liftedCoord3 e v) = wittReductionWeight p v := by
  rcases v with v | i
  · rfl
  · simp [frobeniusWeight, liftedCoord3, wittReductionWeight]

private theorem indexWeight_one_eq2 {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ} (a : WittMultiIndex (liftedLevels ι m)) :
    indexWeight p (1 : Option ι ⊕ ι → ℝ) a = (Finsupp.weight (frobeniusWeight p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, coordWeight, frobeniusWeight, liftedLevels, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
    smul_eq_mul, Pi.one_apply, one_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

private theorem ev_X {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : CoordinateFamily p κ A) (v : CoordIndex dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := by
  rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.ev, aeval_X]

private theorem ev_C5 {p : ℕ} {K : Type} [Field K] {κ A : Type} [CommRing A] [Algebra K A]
    {dep : κ → ℕ} (z : CoordinateFamily p κ A) (r : K) : ev K dep z (C r) = algebraMap K A r := by
  rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.ev, aeval_C]

private theorem ev_rename3 {p : ℕ} {K : Type} [Field K] {κ A τ : Type} [CommRing A]
    [Algebra K A] {dep : κ → ℕ} (z : CoordinateFamily p κ A) (g : τ → CoordIndex dep) (r : MvPolynomial τ K) :
    ev K dep z (rename g r) = aeval (fun i => (z (g i).1.1).coeff (g i).1.2) r := by
  rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.ev, aeval_rename]
  rfl

private theorem coeff_liftedCoord {p : ℕ} [Fact p.Prime] {A ι : Type} [CommRing A] {n m : ℕ}
    (e : ι ≃ Fin n) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (v : WittReductionVar n m) :
    ((Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (liftedCoord3 e v).1.1).coeff (liftedCoord3 e v).1.2 =
      wittVarEval p u (fun i => u' (e.symm i)) (fun i => t (e.symm i)) v := by
  rcases v with ⟨o, j⟩ | i
  · cases o <;> rfl
  · simp [liftedCoord3, wittVarEval, WittVector.teichmuller_coeff_zero]

private theorem coeff_zero_pow6 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (x : WittVector p A)
    (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private def twistExponent (P : ℕ) (c : ℤ) (k : ℕ) : ℕ := c.toNat * (P + k) + (-c).toNat * (P - k)

private theorem twistExponent_le {P k : ℕ} (c : ℤ) (hk : k ≤ P) : twistExponent P c k ≤ 2 * P * c.natAbs := by
  rw [twistExponent, ← Int.toNat_add_toNat_neg_eq_natAbs]
  calc c.toNat * (P + k) + (-c).toNat * (P - k) ≤ c.toNat * (2 * P) + (-c).toNat * (2 * P) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ = 2 * P * (c.toNat + (-c).toNat) := by ring

private theorem pow_twistExponent_mul {A : Type} [CommRing A] (a x b : A) (c : ℤ) {P k : ℕ} (hk : k ≤ P)
    (h : x * a ^ (-c).toNat = a ^ c.toNat * b) :
    a ^ (P * c.natAbs) * x ^ k = a ^ twistExponent P c k * b ^ k := by
  rw [← Int.toNat_add_toNat_neg_eq_natAbs, twistExponent]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  rcases le_total 0 c with hc | hc
  · have h0 : (-c).toNat = 0 := by omega
    rw [h0, pow_zero, mul_one] at h
    rw [h0, h]
    ring
  · have h0 : c.toNat = 0 := by omega
    rw [h0, pow_zero, one_mul] at h
    rw [h0, ← h]
    ring

private def twistedCoeffPoly (K : Type) [Field K] {ι : Type} {n : ℕ} (m P : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K) : CoordPolynomial K (liftedLevels ι m) :=
  ∑ a ∈ r.support, C (r.coeff a) * ∏ i, X (baseCoord3 m none) ^ twistExponent P (c i) (a i) *
    X (baseCoord3 m (some (e.symm i))) ^ a i

private theorem eval_twistedCoeffPoly {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n : ℕ} (m : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (r : MvPolynomial (Fin n) K)
    (hr : r ∈ wittCoeffSpace p K n m) (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A)
    (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (liftedLevels ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (twistedCoeffPoly K m (p ^ m) e c r) = u.coeff 0 ^ (p ^ m * ∑ i, (c i).natAbs) * aeval x r := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  conv_rhs => rw [r.as_sum]
  rw [map_sum, Finset.mul_sum, twistedCoeffPoly, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_prod, map_pow, ev_X, ev_C5, aeval_monomial]
  simp only [baseCoord3, Sum.elim_inl, Option.elim_none, Option.elim_some]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.mul_sum,
    ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (pow_twistExponent_mul _ _ _ _ (hsupp a ha i) (h i)).symm

private theorem weighted_degeneration_twistedCoeffPoly {p : ℕ} {K : Type} [Field K] {ι : Type} {n : ℕ} (m : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (r : MvPolynomial (Fin n) K)
    (hr : r ∈ wittCoeffSpace p K n m) :
    WeightedDegeneration (frobeniusWeight p) (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m)
      (twistedCoeffPoly K m (p ^ m) e c r) := by
  have hsupp : ∀ a ∈ r.support, ∀ i, a i ≤ p ^ m := fun a ha => hr (Finset.mem_coe.mpr ha)
  have hsum : ∑ i : Fin n, (2 * p ^ m * (c i).natAbs + p ^ m) =
      2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine WeightedDegeneration.sum2 fun a ha => ?_
  refine weighted_degeneration_mono (weighted_degeneration_mul (weighted_degeneration_C _ _) (weighted_degeneration_prod (f := fun i => 2 * p ^ m * (c i).natAbs + p ^ m)
    fun i _ => ?_)) (by rw [zero_add, hsum])
  refine weighted_degeneration_mono (weighted_degeneration_mul (weighted_degeneration_pow2 (weighted_degeneration_X _ _) _) (weighted_degeneration_pow2 (weighted_degeneration_X _ _) _)) ?_
  simp only [frobeniusWeight, baseCoord3, pow_zero, mul_one]
  exact Nat.add_le_add (twistExponent_le _ (hsupp a ha i)) (hsupp a ha i)

private def twistedLift (K : Type) [Field K] {ι : Type} {n : ℕ} (m P N₀ : ℕ) (e : ι ≃ Fin n)
    (c : Fin n → ℤ) (poly10 : MvPolynomial (WittReductionVar n m) (MvPolynomial (Fin n) K)) :
    CoordPolynomial K (liftedLevels ι m) :=
  X (baseCoord3 m none) ^ N₀ * ∑ b ∈ poly10.support, twistedCoeffPoly K m P e c (poly10.coeff b) *
    ∏ v ∈ b.support, X (liftedCoord3 e v) ^ b v

private theorem eval_twisted_lift {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι A : Type}
    [CommRing A] [Algebra K A] {n m : ℕ} (N₀ : ℕ) (e : ι ≃ Fin n) (c : Fin n → ℤ)
    (poly10 : MvPolynomial (WittReductionVar n m) (MvPolynomial (Fin n) K))
    (hCoeffMem37 : ∀ b, poly10.coeff b ∈ wittCoeffSpace p K n m)
    (u : WittVector p A) (u' : ι → WittVector p A) (t : ι → A) (x : Fin n → A)
    (h : ∀ i, x i * u.coeff 0 ^ (-c i).toNat = u.coeff 0 ^ (c i).toNat * (u' (e.symm i)).coeff 0) :
    ev K (liftedLevels ι m)
        (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
      (twistedLift K m (p ^ m) N₀ e c poly10) = u.coeff 0 ^ (N₀ + p ^ m * ∑ i, (c i).natAbs) *
        eval₂ (aeval x).toRingHom
          (wittVarEval p u (fun i => u' (e.symm i)) fun i => t (e.symm i)) poly10 := by
  rw [twistedLift, map_mul, map_pow, ev_X, map_sum, eval₂_eq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, eval_twistedCoeffPoly m e c _ (hCoeffMem37 b) u u' t x h, map_prod]
  simp only [map_pow, ev_X, coeff_liftedCoord, baseCoord3, Sum.elim_inl, Option.elim_none,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  ring

private theorem weighted_degeneration_twistedLift {p : ℕ} {K : Type} [Field K] {ι : Type} {n m : ℕ} (N₀ κ : ℕ)
    (e : ι ≃ Fin n) (c : Fin n → ℤ) (poly10 : MvPolynomial (WittReductionVar n m) (MvPolynomial (Fin n) K))
    (hCoeffMem37 : ∀ b, poly10.coeff b ∈ wittCoeffSpace p K n m) (hW : WeightedDegeneration (wittReductionWeight p) κ poly10) :
    WeightedDegeneration (frobeniusWeight p) (N₀ + (2 * (p ^ m * ∑ i, (c i).natAbs) + n * p ^ m + κ))
      (twistedLift K m (p ^ m) N₀ e c poly10) := by
  refine weighted_degeneration_mul (weighted_degeneration_mono (weighted_degeneration_pow2 (weighted_degeneration_X _ _) N₀) (by simp [frobeniusWeight, baseCoord3])) ?_
  refine WeightedDegeneration.sum2 fun b hb => weighted_degeneration_mul (weighted_degeneration_twistedCoeffPoly m e c _ (hCoeffMem37 b)) ?_
  refine weighted_degeneration_mono (weighted_degeneration_prod fun v _ => weighted_degeneration_pow2 (weighted_degeneration_X _ _) (b v)) ?_
  refine le_of_eq_of_le ?_ (hW b hb)
  simp only [weight_liftedCoord, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]

private theorem prod_pow_eq_weight {p : ℕ} {A : Type} [CommRing A] {n m : ℕ} (y : Fin n → A)
    (b : Fin n × Fin m →₀ ℕ) :
    ∏ v ∈ b.support, (y v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v = ∏ i, y i ^ Finsupp.weight (rowPrimePowerWeight p i) b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [rowPrimePowerWeight, Ne.symm hi]) (by simp)]
  simp only [rowPrimePowerWeight, ↓reduceIte]
  rw [← pow_mul, mul_comm]

private theorem eval_weighted_witt_expansion {p : ℕ} {K : Type} [Field K] {ι A : Type} [Fintype ι]
    [CommRing A] [Algebra K A] {n : ℕ} (e : ι ≃ Fin n) (m D : ℕ)
    (q : ChartPolynomial (MvPolynomial (Fin n) K) n m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ D * p ^ m) (x : CoordinateFamily p ι A)
    (x' : Fin n → A) (hx : ∀ i, (x (e.symm i)).coeff 0 * x' i = 1) :
    ev K (fun _ : ι => m + 1) x (homogenizedWittLift p K e m D q) = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      eval₂ (aeval fun i => (x (e.symm i)).coeff 0).toRingHom
        (fun v => (x (e.symm v.1)).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q := by
  rw [homogenizedWittLift, map_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have key : (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
      ∏ v ∈ b.support, (x' v.1 ^ p ^ (v.2 + 1 : ℕ)) ^ b v =
      ∏ i, (x (e.symm i)).coeff 0 ^ (D * p ^ m - Finsupp.weight (rowPrimePowerWeight p i) b) := by
    rw [prod_pow_eq_weight, ← e.symm.prod_comp (fun l => (x l).coeff 0), ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hD b hb i)
    rw [hd, Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← mul_pow, hx, one_pow, one_mul]
  simp only [map_mul, map_prod, map_pow, ev_X, ev_rename3]
  simp only [zeroCoordIdx5, succCoordIdx, mul_pow, Finset.prod_mul_distrib, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  rw [← key]
  ring

private theorem bounded_rescaling_formula {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}
    [Fintype ι] (e : ι ≃ Fin (card ι)) (m D k : ℕ)
    (q : ChartPolynomial (MvPolynomial (Fin (card ι)) K) (card ι) m)
    (hD : ∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ D * p ^ m) (c : ι → ℤ) (ε N κ N' N₀ : ℕ)
    (hC : HasWittReduction p K (wittCoeffSpace p K (card ι) m) κ q (fun i => c (e.symm i)) ε N')
    (hN : N * p ^ m = N₀ + p ^ m * ∑ l, (c l).natAbs + N')
    (hk : κ + N₀ + 2 * (p ^ m * ∑ l, (c l).natAbs) + card ι * p ^ m ≤ k * p ^ m) :
    HasWeightedRescaling p m K (homogenizedWittLift p K e m D q) D k c ε N := by
  obtain ⟨poly10, hCoeffBound, hCoeffSum, hCoeffMem37⟩ := hC
  have hsum : ∑ i, (c (e.symm i)).natAbs = ∑ l, (c l).natAbs :=
    e.symm.sum_comp fun l => (c l).natAbs
  refine ⟨twistedLift K m (p ^ m) N₀ e (fun i => c (e.symm i)) poly10, ?_, ?_⟩
  · have hW := weighted_degeneration_twistedLift N₀ κ e (fun i => c (e.symm i)) poly10 hCoeffBound hCoeffSum
    rw [hsum] at hW
    intro a ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have := (Fact.out : p.Prime).pos
      positivity
    change indexWeight p 1 a ≤ _
    rw [indexWeight_one_eq2, div_le_iff₀ hp]
    exact_mod_cast (hW a (Finset.mem_coe.mp ha)).trans (by omega)
  · intro A _ _ x u' u t hx hu ht hxu
    have hx' : ∀ i, (x (e.symm i)).coeff 0 * ↑(hx (e.symm i)).unit⁻¹ = 1 :=
      fun i => (hx (e.symm i)).mul_val_inv
    have hCoeffZero : ∀ l, (x l).coeff 0 * u.coeff 0 ^ (-c l).toNat =
        u.coeff 0 ^ (c l).toNat * (u' l).coeff 0 := by
      intro l
      have h0 := hxu l 0 (Nat.succ_pos m)
      rwa [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_zero_pow6,
        coeff_zero_pow6] at h0
    have hApplied := hCoeffMem37 A (aeval fun i => (x (e.symm i)).coeff 0) (fun i => x (e.symm i))
      (fun i => u' (e.symm i)) u (fun i => ↑(hx (e.symm i)).unit⁻¹) (fun i => t (e.symm i)) hx' hu
      (fun i => ht (e.symm i)) (fun i j hj => hxu (e.symm i) j (Nat.lt_succ_of_le hj))
    rw [eval_weighted_witt_expansion e m D q hD x _ hx',
      eval_twisted_lift N₀ e (fun i => c (e.symm i)) poly10 hCoeffBound u u' t _ (fun i => hCoeffZero (e.symm i)),
      ← hApplied, hsum, hN]
    ring

theorem witt_specialization_estimate : WittSpecializationEstimate := by
  intro p _ K _ _ hC ι _ _ e l _g m D W q _ hLinDep hCardLeW hV hHeightLe2 hqW hRecover e' ε N hK
  obtain ⟨auxF, hF, hFSpec⟩ := hC
  have hsum : ∑ i, (e' (e.symm i)).natAbs = ∑ l, (e' l).natAbs :=
    e.symm.sum_comp fun l => (e' l).natAbs
  have hCardMul : card ι * p ^ m ≤ W * p ^ m := Nat.mul_le_mul_right _ hCardLeW
  rcases hK with ⟨rfl, rfl, rfl⟩ | ⟨⟨l₀, hl₀⟩, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine bounded_rescaling_formula e m D _ q hHeightLe2 0 0 0 (2 * (W * p ^ m)) 0 0
      (auxF _ _ _ _ _ q hV hqW) (by simp) ?_
    simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have e1 : (5 * W + D) * p ^ m = 5 * (W * p ^ m) + D * p ^ m := by ring
    omega
  · have hcF : ¬ (p : ℤ) ∣ e' (e.symm (e l₀)) := by simpa using hl₀
    have hFApplied := hF _ _ _ _ _ q hV hqW (fun i => e' (e.symm i)) (e l₀) _ hcF (hRecover _ _)
    rw [hsum] at hFApplied
    generalize hM : min ((l + 10 * card ι + 10 + ∑ l, (e' l).natAbs) * p ^ m) (W * p ^ m) = M at hFApplied
    have h1 : M ≤ (D + ∑ l, (e' l).natAbs) * p ^ m := by
      rw [← hM]
      exact (min_le_left _ _).trans (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨N₀, hN₀⟩ := Nat.exists_eq_add_of_le (show M + p ^ m * ∑ l, (e' l).natAbs ≤
        (D + 2 * ∑ l, (e' l).natAbs) * p ^ m by
      generalize ∑ l, (e' l).natAbs = S at h1 ⊢
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega)
    refine bounded_rescaling_formula e m D _ q hHeightLe2 e' 0            _ _ _ N₀ hFApplied ?_ ?_
    · rw [hN₀]
      ring
    · generalize ∑ l, (e' l).natAbs = S at h1 hN₀ ⊢
      have e1 : (5 * W + D + 3 * S) * p ^ m =
          5 * (W * p ^ m) + (D + S) * p ^ m + 2 * (p ^ m * S) := by
        ring
      have e2 : (D + 2 * S) * p ^ m = (D + S) * p ^ m + p ^ m * S := by ring
      omega
  · refine bounded_rescaling_formula e m D _ q hHeightLe2 e' 1 _ _ _ 0 (hFSpec _ _ _ _ _ q hV hqW _) (by ring) ?_
    generalize ∑ l, (e' l).natAbs = S
    have e1 : (5 * W + D + 3 * S) * p ^ m = 5 * (W * p ^ m) + D * p ^ m + 3 * (p ^ m * S) := by ring
    omega

end ArithmeticCore.V.FourPointHypotheses
