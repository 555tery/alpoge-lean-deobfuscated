/- Reading edition
Uses inverse power cancellation and row weight identities to bound coefficients after a
scaled chart substitution when the original support lies in a weight window.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar.Lifting4
open MvPolynomial WittAuxiliary ArithmeticCore.UniformSelection.AuxVar

theorem mem_filtration_of_level_eq {S : Type} [CommRing S] (Ψ : Filtration2 S) {a : S} {x y : ℤ} (h : a ∈ Ψ.F x) (hxy : x = y) :
    a ∈ Ψ.F y := hxy ▸ h

theorem pow_mem_mul2 {S : Type} [CommRing S] (Ψ : Filtration2 S) {a : S} {w : ℤ} (h : a ∈ Ψ.F w) (n : ℕ) :
    a ^ n ∈ Ψ.F (n * w) := by
  induction n with
  | zero => simpa using Ψ.one
  | succ n ih =>
    rw [pow_succ]
    exact mem_filtration_of_level_eq Ψ (Ψ.mul ih h) (by push_cast; ring)

theorem prod_mem_filtration2 {S ι : Type} [CommRing S] (Ψ : Filtration2 S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Ψ.F (w i)) : ∏ i ∈ t, a i ∈ Ψ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Ψ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Ψ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem pow_mem_mul3 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtrationScore K R s H) {a : R}
    {g : ℕ} (h : a ∈ Φ.F g) (n : ℕ) : a ^ n ∈ Φ.F (n * g) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact Φ.mul ih h

theorem exists_unit_preimage {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtrationScore K R s H)
    {M M' : R} {g : ℕ} (hInverse9 : M * M' = 1) (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g) (N d B : ℕ)
    (h₁ : N ≤ d + B) (h₂ : d ≤ N + B) : ∃ U ∈ Φ.F (g * B), M' ^ N = U * M' ^ d := by
  rcases le_total d N with h | h
  · refine ⟨M' ^ (N - d), Φ.mono ?_ (pow_mem_mul3 Φ hM' (N - d)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · rw [← pow_add, Nat.sub_add_cancel h]
  · refine ⟨M ^ (d - N), Φ.mono ?_ (pow_mem_mul3 Φ hM (d - N)), ?_⟩
    · rw [mul_comm]; exact Nat.mul_le_mul_left g (by omega)
    · have e : M' ^ d = M' ^ (d - N) * M' ^ N := by rw [← pow_add, Nat.sub_add_cancel h]
      rw [e, ← mul_assoc, ← mul_pow, hInverse9, one_pow, one_mul]

theorem weighted_monomial_scale {R σ τ : Type} [CommRing R] (w : σ → ℕ) (a : R) (b : σ →₀ ℕ) :
    (C (a ^ Finsupp.weight w b) : MvPolynomial τ R) = b.prod fun v e => C (a ^ w v) ^ e := by
  have h : ∀ v, (C (a ^ w v) : MvPolynomial τ R) ^ b v = C (a ^ (b v * w v)) := fun v => by
    rw [← map_pow, ← pow_mul, Nat.mul_comm]
  rw [Finsupp.prod, Finset.prod_congr rfl fun v _ => h v, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]

theorem weight_nat_cast {σ : Type} (w : σ → ℕ) (b : σ →₀ ℕ) :
    (Finsupp.weight w b : ℤ) = ∑ v ∈ b.support, (b v : ℤ) * w v := by
  simp [Finsupp.weight_apply, Finsupp.sum]

variable (p : ℕ)

theorem sum_mul_coord_weight {s m : ℕ} (r : Fin s → ℤ) (v : Fin s × Fin m) :
    ∑ i, r i * (rowPrimePowerWeight p i v : ℤ) = r v.1 * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [rowPrimePowerWeight, mul_ite]

theorem chart_weight_formula {s m : ℕ} (α g : ℕ) (i₀ : Fin s) (b : Fin s × Fin m →₀ ℕ) :
    ∑ v ∈ b.support, (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - chartRowPenalty g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) =
      α * (Finsupp.weight (chartVariableWeight p) b : ℤ) - ∑ i, (chartRowPenalty g i₀ i : ℤ) * (Finsupp.weight (rowPrimePowerWeight p i) b : ℤ) := by
  simp only [weight_nat_cast, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show ∑ i, (chartRowPenalty g i₀ i : ℤ) * ((b v : ℤ) * (rowPrimePowerWeight p i v : ℤ)) =
      (b v : ℤ) * ∑ i, (chartRowPenalty g i₀ i : ℤ) * (rowPrimePowerWeight p i v : ℤ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    sum_mul_coord_weight p (fun i => (chartRowPenalty g i₀ i : ℤ)) v]
  simp only [chartVariableWeight]
  push_cast
  ring

variable (K : Type) [Field K]

theorem shifted_weight_estimate (hCF : ChartPolynomialFiltrationProperties p K) {s H m g l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : filtrationScore K R s H) (i₀ : Fin s) {M M' : R} (η : Fin m → ChartPolynomial R s m) (Q : ChartPolynomial R s m) (hInverse9 : M * M' = 1)
    (hM : M ∈ Φ.F g) (hM' : M' ∈ Φ.F g)
    (hη : ∀ α ≥ 8 * g, ∀ j : Fin m, HasChartCoefficientBound p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (M' ^ p ^ ((j : ℕ) + 1)) * η j))
    (hSupport36 : ∀ b ∈ Q.support, InChartWeightWindow p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.F D) (α : ℕ) (hα : α ≥ 8 * g) :
    HasChartCoefficientBound p K Φ g α i₀ ((D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
      ∑ i, (chartRowPenalty g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m)) (scaledRowSubstitution i₀ η M' (l * p ^ m) Q) := by
  obtain ⟨Ψ, hmono, hiff, hPsiBound, hPsiSpec⟩ := hCF s H m g α R Φ i₀
  refine (hiff _ _).mp ?_
  have hMonomialMem : ∀ v : Fin s × Fin m,
      C (M' ^ rowPrimePowerWeight p i₀ v) * (if v.1 = i₀ then η v.2 else X v) ∈
        Ψ.F ((α * ((v.2 : ℕ) + 1) - chartRowPenalty g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
    intro v
    by_cases hWitness : v.1 = i₀
    · have e1 : rowPrimePowerWeight p i₀ v = p ^ ((v.2 : ℕ) + 1) := by simp [rowPrimePowerWeight, hWitness]
      have e2 : chartRowPenalty g i₀ v.1 = 4 * g := by simp         [chartRowPenalty, hWitness]
      have hIfEq : (if v.1 = i₀ then η v.2 else X v) = η v.2 := by simp [hWitness]
      rw [e1, e2, hIfEq]
      have h := (hiff _ _).mpr (hη α hα v.2)
      exact_mod_cast h
    · have e1 : rowPrimePowerWeight p i₀ v = 0 := by simp [rowPrimePowerWeight, hWitness]
      have hIfEq : (if v.1 = i₀ then η v.2 else X v) = X v := by simp [hWitness]
      rw [e1, hIfEq, pow_zero, map_one, one_mul]
      exact hPsiSpec v
  unfold scaledRowSubstitution
  rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  obtain ⟨hWeightLe14, hwt, -⟩ := hSupport36 b hb
  obtain ⟨U, hU, hUSpec⟩ := exists_unit_preimage Φ hInverse9 hM hM' (l * p ^ m) (Finsupp.weight (rowPrimePowerWeight p i₀) b) (c * p ^ m)
    (by zify; linarith [(abs_le.mp (hWeightLe14 i₀)).1]) (by zify; linarith [(abs_le.mp (hWeightLe14 i₀)).2])
  have hw := weighted_monomial_scale (τ := Fin s × Fin m) (rowPrimePowerWeight p i₀) M' b
  have heq : C (M' ^ (l * p ^ m)) *
      aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) (monomial b (Q.coeff b)) =
      C (Q.coeff b) * C U *
        b.prod (fun v e => (C (M' ^ rowPrimePowerWeight p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ e) := by
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul, ← hw, hUSpec, map_mul]
    ring
  have hle : (D : ℤ) + ((g * (c * p ^ m) : ℕ) : ℤ) + ∑ v ∈ b.support, (b v : ℤ) *
      ((α * ((v.2 : ℕ) + 1) - chartRowPenalty g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) ≤
      (D : ℤ) + g * (c * (p : ℤ) ^ m) + α * w₀ -
        ∑ i, (chartRowPenalty g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) := by
    rw [chart_weight_formula p α g i₀ b]
    have h1 : (α : ℤ) * (Finsupp.weight (chartVariableWeight p) b : ℤ) ≤ α * w₀ :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hwt) (by positivity)
    have h2 : ∑ i, (chartRowPenalty g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) ≤
        ∑ i, (chartRowPenalty g i₀ i : ℤ) * (Finsupp.weight (rowPrimePowerWeight p i) b : ℤ) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hWeightLe14 i)).1]) (by positivity)
    push_cast
    linarith
  rw [heq]
  exact hmono hle (Ψ.mul (Ψ.mul (hPsiBound D _ (hD b)) (hPsiBound _ U hU))
    (prod_mem_filtration2 Ψ b.support
      (fun v => (C (M' ^ rowPrimePowerWeight p i₀ v) * (if v.1 = i₀ then η v.2 else X v)) ^ b v)
      (fun v => (b v : ℤ) * ((α * ((v.2 : ℕ) + 1) - chartRowPenalty g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
      fun v _ => pow_mem_mul2 Ψ (hMonomialMem v) (b v)))

end ArithmeticCore.UniformSelection.AuxVar.Lifting4

open MvPolynomial WittAuxiliary ArithmeticCore.UniformSelection.AuxVar in
theorem ArithmeticCore.UniformSelection.AuxVar.chart_bounds_of_polynomial_filtration : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    ArithmeticCore.UniformSelection.AuxVar.ChartBoundsOfPolynomialFiltration p K := by
  intro p _ K _ _ hCF s H m g l c w₀ D R _ _ Φ i₀ M M' η Q hInverse9 hM hM' hη hSupport36 hD
  have key := ArithmeticCore.UniformSelection.AuxVar.Lifting4.shifted_weight_estimate p K hCF Φ i₀ η Q hInverse9 hM hM' hη hSupport36 hD
  refine ⟨fun b hb => ?_, fun y hy b hb => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨Z, hZEq⟩ : ∃ Z : ℤ, Z = (D : ℤ) + g * (c * (p : ℤ) ^ m) -
        ∑ i, (chartRowPenalty g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
        ∑ i, (chartRowPenalty g i₀ i : ℤ) * (Finsupp.weight (rowPrimePowerWeight p i) b : ℤ) := ⟨_, rfl⟩
    have hα : 8 * g + Z.toNat + 1 ≥ 8 * g := by omega
    refine (MvPolynomial.mem_support_iff.mp hb) ((key _ hα b).1 ?_)
    have hZLeToNat : Z ≤ (Z.toNat : ℤ) := Int.self_le_toNat Z
    have hw : (w₀ : ℤ) + 1 ≤ (Finsupp.weight (chartVariableWeight p) b : ℤ) := by omega
    have hWeightProductLe : ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * ((w₀ : ℤ) + 1) ≤
        ((8 * g + Z.toNat + 1 : ℕ) : ℤ) * (Finsupp.weight (chartVariableWeight p) b : ℤ) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    simp only [coefficientFiltrationLevel]
    push_cast at hWeightProductLe ⊢
    linarith [Nat.cast_nonneg (α := ℤ) g]
  · refine Φ.mono (Int.toNat_le.mpr ?_) (key (8 * g) le_rfl b).2
    obtain ⟨hWeightLe14, -, hWeightBound⟩ := hb
    have hs : (1 : ℤ) ≤ s := by have := Fin.pos i₀; omega
    have hP : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
    have hg : (0 : ℤ) ≤ g := by positivity
    have hy0 : (0 : ℤ) ≤ y := by positivity
    have hcLeY : (c : ℤ) ≤ y := by exact_mod_cast hy
    have hsum : ∑ i, (chartRowPenalty g i₀ i : ℤ) * (Finsupp.weight (rowPrimePowerWeight p i) b : ℤ) ≤
        ∑ i, (chartRowPenalty g i₀ i : ℤ) * (((l : ℤ) - c) * (p : ℤ) ^ m) +
          s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
      have hc : ∑ _i : Fin s, (8 * g * ((y + c) * (p : ℤ) ^ m) : ℤ) = s * (8 * g * ((y + c) * (p : ℤ) ^ m)) := by
        simp
      rw [← hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr0 : (0 : ℤ) ≤ chartRowPenalty g i₀ i := by positivity
      have hr : (chartRowPenalty g i₀ i : ℤ) ≤ 8 * g := by
        unfold chartRowPenalty; split_ifs <;> push_cast <;> linarith
      have hd := (abs_le.mp (hWeightLe14 i)).2
      have h1 := mul_le_mul_of_nonneg_left (show (Finsupp.weight (rowPrimePowerWeight p i) b : ℤ) - ((l : ℤ) - c) * (p : ℤ) ^ m ≤
        (y + c) * (p : ℤ) ^ m by linarith) hr0
      have h2 := mul_le_mul_of_nonneg_right hr (show (0 : ℤ) ≤ (y + c) * (p : ℤ) ^ m by positivity)
      linarith
    have hW : (w₀ : ℤ) ≤ Finsupp.weight (chartVariableWeight p) b + y * (p : ℤ) ^ m := by exact_mod_cast hWeightBound
    have e1 := mul_le_mul_of_nonneg_left (show (w₀ : ℤ) - Finsupp.weight (chartVariableWeight p) b ≤ y * (p : ℤ) ^ m by linarith)
      (show (0 : ℤ) ≤ 8 * g by positivity)
    have e2 : (g : ℤ) * (c * (p : ℤ) ^ m) ≤ g * (y * (p : ℤ) ^ m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcLeY hP) hg
    have hIfEq : (s : ℤ) * (8 * g * ((y + c) * (p : ℤ) ^ m)) ≤ s * (8 * g * ((y + y) * (p : ℤ) ^ m)) := by
      gcongr
    have hLeMulS : (g : ℤ) * (y * (p : ℤ) ^ m) * 9 ≤ g * (y * (p : ℤ) ^ m) * 9 * s := by
      have : (0 : ℤ) ≤ g * (y * (p : ℤ) ^ m) * 9 := by positivity
      nlinarith
    simp only [coefficientFiltrationLevel]
    push_cast at hsum ⊢
    linarith
