/- Reading edition
Builds a dual-number lift recording residue and reduced logarithmic derivative, proves it
is multiplicative on regular elements, and deduces that residue log-derivative
contributions of polynomial roots sum to zero.
-/

module

public import P.Vojta.H.HasseResultantsAndApproximationCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.DualNumberResidueLift
open Finset

theorem ne_zero_of_mem_units {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ}
    (𝒲 : ValuationCharData O N) {y : Ω} (h : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h0 => 𝒲.ne_zero (h0 ▸ h)

theorem coeff_prod_one_sub_X_mul_C {Ω : Type} [Field Ω] {n : ℕ} (F : Fin n → Ω) (α : Fin 1 →₀ ℕ) :
    (∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) :
      MvPolynomial (Fin 1) Ω).coeff α =
      (∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff (α 0) := by
  set P : MvPolynomial (Fin 1) Ω :=
    ∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) with hPEq
  have hC : ∀ r : Ω, MvPolynomial.finSuccEquiv Ω 0 (MvPolynomial.C r) =
      Polynomial.C (MvPolynomial.C r) := fun r => by simp [MvPolynomial.finSuccEquiv_apply]
  have hg : (MvPolynomial.finSuccEquiv Ω 0 P).map MvPolynomial.constantCoeff =
      ∏ l, (1 - Polynomial.X * Polynomial.C (F l)) := by
    simp [hPEq, hC, Polynomial.map_prod, MvPolynomial.finSuccEquiv_X_zero]
  have hα : α = Finsupp.cons (α 0) 0 := by
    refine Finsupp.ext fun j => ?_
    rw [Fin.fin_one_eq_zero j, Finsupp.cons_zero]
  rw [← hg, Polynomial.coeff_map, MvPolynomial.constantCoeff_eq,
    MvPolynomial.finSuccEquiv_coeff_coeff, ← hα]

theorem log_deriv_mul {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω) {y y' : Ω}
    (hy : y ≠ 0) (hy' : y' ≠ 0) : D (y * y') / (y * y') = D y / y + D y' / y' := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ hy hy']
  congr 1
  ring

theorem dualNumber_prod_fst {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst :=
  map_prod (TrivSqZeroExt.fstHom R R R) f s

section Dual

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ}
  {R : Type} [CommRing R] (ρ : O →+* R) (χ : Ω →*₀ R) (𝒲 : ValuationCharData O N)
  (D : Derivation ℚ Ω Ω)

open Classical in
def extendByZero11 (y : Ω) : R := if h : y ∈ O then ρ ⟨y, h⟩ else 0

def sectionMassDefect (y : Ω) : Ω := D y / y - 𝒲.ch y

def HasIntegralLogDerivOrZero (y : Ω) : Prop := y = 0 ∨ y ∈ 𝒲.H ∧ D y / y ∈ O

def dualNumberLift (y : Ω) : DualNumber R :=
  TrivSqZeroExt.inl (χ y) + TrivSqZeroExt.inr (χ y * extendByZero11 ρ (sectionMassDefect 𝒲 D y))

omit [CharZero Ω] in
theorem extend_by_zero_of_mem {y : Ω} (h : y ∈ O) : extendByZero11 ρ y = ρ ⟨y, h⟩ := by simp [extendByZero11, h]

omit [CharZero Ω] in
theorem extend_by_zero_add {y y' : Ω} (hy : y ∈ O) (hy' : y' ∈ O) :
    extendByZero11 ρ (y + y') = extendByZero11 ρ y + extendByZero11 ρ y' := by
  rw [extend_by_zero_of_mem ρ hy, extend_by_zero_of_mem ρ hy', extend_by_zero_of_mem ρ (add_mem hy hy'),
    ← map_add]
  rfl

omit [CharZero Ω] in
theorem extend_by_zero_sum {ι : Type} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, f i ∈ O) :
    extendByZero11 ρ (∑ i ∈ s, f i) = ∑ i ∈ s, extendByZero11 ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, extend_by_zero_of_mem ρ O.zero_mem]; exact map_zero ρ
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, extend_by_zero_add ρ (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

omit [CharZero Ω] in
theorem residue_eq_zero_iff2 (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (h : y ∈ O) : extendByZero11 ρ y = 0 ↔ O.valuation y < 1 := by
  rw [extend_by_zero_of_mem ρ h, hρ]

theorem sectionMassDefect_mem {y : Ω} (hy : y ∈ 𝒲.H) (hD : D y / y ∈ O) : sectionMassDefect 𝒲 D y ∈ O :=
  sub_mem hD (𝒲.integral y hy)

theorem regular_one : HasIntegralLogDerivOrZero 𝒲 D 1 :=
  Or.inr ⟨(𝒲.unit 1 (map_one _)).1, by simp⟩

theorem regular_mul {y y' : Ω} (hy : HasIntegralLogDerivOrZero 𝒲 D y)
    (hy' : HasIntegralLogDerivOrZero 𝒲 D y') : HasIntegralLogDerivOrZero 𝒲 D (y * y') := by
  rcases hy with rfl | ⟨hyNeZero3, hyProp4⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨rightIndex2, hMemO12⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y hyNeZero3 y' rightIndex2).1, ?_⟩
  rw [log_deriv_mul D (ne_zero_of_mem_units 𝒲 hyNeZero3) (ne_zero_of_mem_units 𝒲 rightIndex2)]
  exact add_mem hyProp4 hMemO12

@[simp] theorem dualLift_fst (y : Ω) : (dualNumberLift ρ χ 𝒲 D y).fst = χ y := by simp [dualNumberLift]

@[simp] theorem dualLift_snd (y : Ω) :
    (dualNumberLift ρ χ 𝒲 D y).snd = χ y * extendByZero11 ρ (sectionMassDefect 𝒲 D y) := by simp [dualNumberLift]

theorem dualLift_zero : dualNumberLift ρ χ 𝒲 D 0 = 0 :=
  TrivSqZeroExt.ext (by simp) (by simp)

theorem dualLift_one (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) :
    dualNumberLift ρ χ 𝒲 D 1 = 1 := by
  have hu := 𝒲.unit 1 (map_one _)
  have hm : sectionMassDefect 𝒲 D 1 = -𝒲.ch 1 := by simp [sectionMassDefect]
  have hO : -𝒲.ch 1 ∈ O := neg_mem (𝒲.integral 1 hu.1)
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [dualLift_snd, hm, (residue_eq_zero_iff2 ρ hρ hO).2 (by rw [Valuation.map_neg]; exact hu.2),
    mul_zero, TrivSqZeroExt.snd_one]

theorem dualLift_mul (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y y' : Ω}
    (hy : HasIntegralLogDerivOrZero 𝒲 D y) (hy' : HasIntegralLogDerivOrZero 𝒲 D y') :
    dualNumberLift ρ χ 𝒲 D (y * y') = dualNumberLift ρ χ 𝒲 D y * dualNumberLift ρ χ 𝒲 D y' := by
  rcases hy with rfl | ⟨hyNeZero3, hyProp4⟩
  · rw [zero_mul, dualLift_zero, zero_mul]
  rcases hy' with rfl | ⟨rightIndex2, hMemO12⟩
  · rw [mul_zero, dualLift_zero, mul_zero]
  obtain ⟨hH, hκ⟩ := 𝒲.mul y hyNeZero3 y' rightIndex2
  have hl := log_deriv_mul D (ne_zero_of_mem_units 𝒲 hyNeZero3) (ne_zero_of_mem_units 𝒲 rightIndex2)
  have hChAddMem : 𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y' ∈ O := (O.valuation_le_one_iff _).1 hκ.le
  have hd : sectionMassDefect 𝒲 D (y * y') + (𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') =
      sectionMassDefect 𝒲 D y + sectionMassDefect 𝒲 D y' := by
    simp only [sectionMassDefect, hl]; ring
  have h1 : sectionMassDefect 𝒲 D (y * y') ∈ O := sectionMassDefect_mem 𝒲 D hH (by rw [hl]; exact add_mem hyProp4 hMemO12)
  have hres := congrArg (extendByZero11 ρ) hd
  rw [extend_by_zero_add ρ h1 hChAddMem, (residue_eq_zero_iff2 ρ hρ hChAddMem).2 hκ, add_zero,
    extend_by_zero_add ρ (sectionMassDefect_mem 𝒲 D hyNeZero3 hyProp4) (sectionMassDefect_mem 𝒲 D rightIndex2 hMemO12)] at hres
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [DualNumber.snd_mul, dualLift_snd, dualLift_snd, dualLift_snd, dualLift_fst, dualLift_fst, hres,
    map_mul]
  ring

theorem regular_prod_and_dualLift_prod (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {ι : Type}
    (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, HasIntegralLogDerivOrZero 𝒲 D (f i)) :
    HasIntegralLogDerivOrZero 𝒲 D (∏ i ∈ s, f i) ∧
      dualNumberLift ρ χ 𝒲 D (∏ i ∈ s, f i) = ∏ i ∈ s, dualNumberLift ρ χ 𝒲 D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨regular_one 𝒲 D, by rw [prod_empty, prod_empty, dualLift_one ρ χ 𝒲 D hρ]⟩
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    have ha' := hf a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, dualLift_mul ρ χ 𝒲 D hρ ha' h1, h2]
    exact ⟨regular_mul 𝒲 D ha' h1, rfl⟩

theorem regular_pow_and_dualLift_pow (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (hy : HasIntegralLogDerivOrZero 𝒲 D y) (k : ℕ) :
    HasIntegralLogDerivOrZero 𝒲 D (y ^ k) ∧ dualNumberLift ρ χ 𝒲 D (y ^ k) = dualNumberLift ρ χ 𝒲 D y ^ k := by
  induction k with
  | zero =>
    refine ⟨by rw [pow_zero]; exact regular_one 𝒲 D, ?_⟩
    rw [pow_zero, pow_zero, dualLift_one ρ χ 𝒲 D hρ]
  | succ k ih =>
    rw [pow_succ, pow_succ, dualLift_mul ρ χ 𝒲 D hρ ih.1 hy, ih.2]
    exact ⟨regular_mul 𝒲 D ih.1 hy, rfl⟩

theorem regular_monomial_and_dualLift (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {n : ℕ}
    (q : Fin n → Ω) (hq : ∀ m, HasIntegralLogDerivOrZero 𝒲 D (q m)) (e : Fin n → ℕ) :
    HasIntegralLogDerivOrZero 𝒲 D (∏ m, q m ^ e m) ∧
      dualNumberLift ρ χ 𝒲 D (∏ m, q m ^ e m) = ∏ m, dualNumberLift ρ χ 𝒲 D (q m) ^ e m := by
  obtain ⟨h1, h2⟩ := regular_prod_and_dualLift_prod ρ χ 𝒲 D hρ univ (fun m => q m ^ e m)
    fun m _ => (regular_pow_and_dualLift_pow ρ χ 𝒲 D hρ (hq m) (e m)).1
  exact ⟨h1, h2.trans (prod_congr rfl fun m _ => (regular_pow_and_dualLift_pow ρ χ 𝒲 D hρ (hq m) (e m)).2)⟩

theorem sum_dualLift_snd_eq_zero [Nontrivial R] [IsAlgClosed Ω] (hClusterSum : LinearFormClusterSumStatement)
    (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1)
    (hχ : ∀ y y' : Ω, y' ≠ 0 → (χ y = χ y' ↔ O.valuation (y / y' - 1) < 1)) {n : ℕ}
    (F : Fin n → Ω) (hF : ∀ l, HasIntegralLogDerivOrZero 𝒲 D (F l))
    (hP : ∀ j, 𝒲.ControlledApprox D ((∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff j)) :
    ∑ l, (dualNumberLift ρ χ 𝒲 D (F l)).snd = 0 := by
  classical
  simp only [dualLift_snd]
  rw [← sum_fiberwise_of_maps_to (t := univ.image fun l => χ (F l)) (g := fun l => χ (F l))
    (fun l _ => mem_image_of_mem _ (mem_univ l))]
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨l₀, -, rfl⟩ := mem_image.1 hc
  by_cases h0 : F l₀ = 0
  · refine sum_eq_zero fun l hl => ?_
    rw [(mem_filter.1 hl).2, h0, map_zero, zero_mul]
  have hH := (hF l₀).resolve_left h0
  have hcan := hClusterSum Ω O N n 1 𝒲 D (fun l _ => F l) (fun _ => F l₀) l₀ 0 (fun l _ => hF l)
    (fun _ => ⟨hH.1, by rw [div_self h0]; exact O.one_mem⟩) (by rw [div_self h0, map_one])
    (fun α => by
      have := hP (α 0)
      rw [← coeff_prod_one_sub_X_mul_C] at this
      exact this)
  obtain ⟨T, hT, hcan⟩ : ∃ T : Finset (Fin n),
      (∀ l, l ∈ T ↔ ∀ _ : Fin 1, O.valuation ((F l - F l₀) / F l₀) < 1) ∧
        O.valuation (∑ l ∈ T, (D (F l) / F l - 𝒲.ch (F l))) < 1 :=
    ⟨_, fun l => by simp, hcan⟩
  have hTEq : T = univ.filter fun l => χ (F l) = χ (F l₀) := by
    ext l
    rw [hT, mem_filter, hχ _ _ h0, sub_div, div_self h0]
    simp
  have hFNeZero : ∀ l ∈ T, F l ≠ 0 := by
    intro l hl hFZero
    rw [hTEq, mem_filter, hFZero, map_zero] at hl
    exact (map_ne_zero χ).2 h0 hl.2.symm
  have hMemO : ∀ l ∈ T, sectionMassDefect 𝒲 D (F l) ∈ O := fun l hl =>
    sectionMassDefect_mem 𝒲 D ((hF l).resolve_left (hFNeZero l hl)).1 ((hF l).resolve_left (hFNeZero l hl)).2
  have hrw : ∀ l ∈ univ.filter (fun l => χ (F l) = χ (F l₀)),
      χ (F l) * extendByZero11 ρ (sectionMassDefect 𝒲 D (F l)) = χ (F l₀) * extendByZero11 ρ (sectionMassDefect 𝒲 D (F l)) :=
    fun l hl => by rw [(mem_filter.1 hl).2]
  rw [sum_congr rfl hrw, ← mul_sum, ← hTEq, ← extend_by_zero_sum ρ T _ hMemO,
    (residue_eq_zero_iff2 ρ hρ (sum_mem hMemO)).2 hcan, mul_zero]

end Dual

def weightedMembershipExponent {n c : ℕ} (M : Finset (Fin n)) (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ)
    (o : Option (Fin n)) (m : Fin n) : ℕ :=
  (if m ∈ M then 1 else 0) + (if o = some m then 1 else 0) + ∑ j, if m ∈ T j then a j else 0

theorem prod_pow_exponentVector {A : Type} [CommMonoid A] {n c : ℕ} (M : Finset (Fin n))
    (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ) (o : Option (Fin n)) (z : Fin n → A) :
    ∏ m, z m ^ weightedMembershipExponent M T a o m =
      (∏ m ∈ M, z m) * o.elim 1 z * ∏ j, (∏ m ∈ T j, z m) ^ a j := by
  classical
  simp only [weightedMembershipExponent, pow_add, prod_mul_distrib]
  congr 1
  · congr 1
    · simp [pow_ite, prod_ite_mem]
    · cases o <;> simp [pow_ite, prod_ite_eq]
  · simp_rw [← prod_pow_eq_pow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun j _ => ?_
    simp [pow_ite, prod_ite_mem, prod_pow]

theorem sum_snd_aeval_eq_zero_of_monomials {R : Type} [CommRing R] {n c : ℕ}
    (z : Fin n → Fin n → DualNumber R) (M : Finset (Fin n)) (T : Fin c → Finset (Fin n))
    (o : Option (Fin n)) (P : MvPolynomial (Fin c) R)
    (h : ∀ a ∈ P.support, ∑ l, (∏ m, z l m ^ weightedMembershipExponent M T (⇑a) o m).snd = 0) :
    ∑ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd = 0 := by
  have hl : ∀ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd =
        ∑ a ∈ P.support, P.coeff a * (∏ m, z l m ^ weightedMembershipExponent M T (⇑a) o m).snd := by
    intro l
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', mul_sum, TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [prod_pow_exponentVector, mul_left_comm, TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
  rw [sum_congr rfl fun l _ => hl l, sum_comm]
  exact sum_eq_zero fun a ha => by rw [← mul_sum, h a ha, mul_zero]

end ArithmeticCore.V.AtlasAssembly.DualNumberResidueLift
