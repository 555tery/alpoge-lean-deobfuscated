/- Reading edition
Defines a weighted ground relation on Witt vectors of polynomials via a multiplicative
ℤ-filtration, proves ring closure and polynomial evaluation degree bounds, and builds a
coefficientwise multiplicative filtration.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Arithmetic.W.WittInverseWeightClearingCondition
import P.Vojta.P.ProductBoundForGrowthIterates

noncomputable section
namespace ArithmeticCore.FixedDegree2.WittGroundRelation
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (JetCoeffIndex evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

structure IsMultiplicativeFiltration {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S) : Prop where
  mono : Monotone Φ
  one : (1 : S) ∈ Φ 0
  mul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)

def GroundRelation (p m : ℕ) {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (Φ : ℤ → Submodule K S) (ω : (CoordIndex fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

section GroundRelation
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (CoordIndex fun _ : κ => m + 1) → ℤ}

theorem GroundRelation.topPath (γ : ℤ) : GroundRelation p m Φ ω γ 0 := by
  intro j _ I
  simp

theorem GroundRelation.mono (hΦ : IsMultiplicativeFiltration Φ) {γ γ' : ℤ} (h : γ' ≤ γ) {a} (ha : GroundRelation p m Φ ω γ a) :
    GroundRelation p m Φ ω γ' a := by
  intro j hj I
  refine hΦ.mono ?_ (ha j hj I)
  have : (0 : ℤ) ≤ (p : ℤ) ^ j := pow_nonneg (Int.natCast_nonneg p) j
  nlinarith

theorem GroundRelation.add [CharP K p] (hSub : WittFiltrationCriterion) (hΦ : IsMultiplicativeFiltration Φ) {γ : ℤ} {a b}
    (ha : GroundRelation p m Φ ω γ a) (hb : GroundRelation p m Φ ω γ b) : GroundRelation p m Φ ω γ (a + b) ∧ GroundRelation p m Φ ω γ (-a) :=
  (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).1 γ a b ha hb

theorem GroundRelation.mul [CharP K p] (hSub : WittFiltrationCriterion) (hΦ : IsMultiplicativeFiltration Φ) {γ γ' : ℤ} {a b}
    (ha : GroundRelation p m Φ ω γ a) (hb : GroundRelation p m Φ ω γ' b) : GroundRelation p m Φ ω (γ + γ') (a * b) :=
  (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).2.1 γ γ' a b ha hb

theorem GroundRelation.sub2 [CharP K p] (hSub : WittFiltrationCriterion) (hΦ : IsMultiplicativeFiltration Φ) {γ : ℤ} {a b}
    (ha : GroundRelation p m Φ ω γ a) (hb : GroundRelation p m Φ ω γ b) : GroundRelation p m Φ ω γ (a - b) := by
  rw [sub_eq_add_neg]
  exact (GroundRelation.add hSub hΦ ha (GroundRelation.add hSub hΦ hb hb).2).1

theorem GroundRelation.sum2 [CharP K p] (hSub : WittFiltrationCriterion) (hΦ : IsMultiplicativeFiltration Φ) {γ : ℤ} {ι : Type}
    (s : Finset ι) (f : ι → WittVector p (CoordPolynomial S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, GroundRelation p m Φ ω γ (f i)) : GroundRelation p m Φ ω γ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (GroundRelation.topPath γ : GroundRelation p m Φ ω γ 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (GroundRelation.add hSub hΦ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

private theorem GroundRelation.one2 (hΦ : IsMultiplicativeFiltration Φ) :
    GroundRelation p m Φ ω 0 (1 : WittVector p (CoordPolynomial S fun _ : κ => m + 1)) := by
  classical
  intro j _ I
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.one_coeff_zero, MvPolynomial.coeff_one]
    split_ifs with h
    · subst h
      simpa using hΦ.one
    · exact zero_mem _
  · rw [WittVector.one_coeff_eq_of_pos (p := p) (R := CoordPolynomial S fun _ : κ => m + 1) (hn := hj0),
        MvPolynomial.coeff_zero]
    exact zero_mem _

theorem GroundRelation.abelianProd [CharP K p] (hSub : WittFiltrationCriterion) (hΦ : IsMultiplicativeFiltration Φ) {ι : Type}
    (s : Finset ι) (g : ι → ℤ) (f : ι → WittVector p (CoordPolynomial S fun _ : κ => m + 1))
    (h : ∀ i ∈ s, GroundRelation p m Φ ω (g i) (f i)) : GroundRelation p m Φ ω (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (GroundRelation.one2 hΦ : GroundRelation p m Φ ω 0 (1 : WittVector p (CoordPolynomial S fun _ : κ => m + 1)))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact GroundRelation.mul hSub hΦ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem GroundRelation.pow [CharP K p] (hSub : WittFiltrationCriterion) (hΦ : IsMultiplicativeFiltration Φ) {γ : ℤ} {a}
    (ha : GroundRelation p m Φ ω γ a) (n : ℕ) : GroundRelation p m Φ ω (n * γ) (a ^ n) := by
  induction n with
  | zero => simpa using (GroundRelation.one2 hΦ : GroundRelation p m Φ ω 0 (1 : WittVector p (CoordPolynomial S fun _ : κ => m + 1)))
  | succ n ih =>
    rw [pow_succ]
    have e : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [e]
    exact GroundRelation.mul hSub hΦ ih ha

theorem GroundRelation.map_C2 {γ : ℤ} (s : WittVector p S)
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    GroundRelation p m Φ ω γ (WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    simpa using hs j hj
  · exact zero_mem _

theorem GroundRelation.wittVariables (hΦ : IsMultiplicativeFiltration Φ) {γ : ℤ} (a : κ)
    (h : ∀ j (hj : j < m + 1), (p : ℤ) ^ j * (γ - 2 * j) ≤ ω ⟨(a, j), hj⟩) :
    GroundRelation p m Φ ω γ (wittVariables p (fun _ : κ => m + 1) S a) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := by omega
  have hc : (AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables p (fun _ : κ => m + 1) S a).coeff j =
      MvPolynomial.X (⟨(a, j), hj'⟩ : CoordIndex fun _ : κ => m + 1) := by
    simp [AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables, hj]
    rfl
  rw [hc]
  by_cases h' : Finsupp.single (⟨(a, j), hj'⟩ : CoordIndex fun _ : κ => m + 1) 1 = I
  swap
  · have : (MvPolynomial.X (⟨(a, j), hj'⟩ : CoordIndex fun _ : κ => m + 1) : CoordPolynomial S fun _ : κ => m + 1).coeff
        I = 0 := by
      erw [MvPolynomial.coeff_X', if_neg h']
    erw [this]
    exact zero_mem _
  · subst h'
    erw [MvPolynomial.coeff_X]
    try erw [if_pos rfl]
    refine hΦ.mono ?_ hΦ.one
    have := h j hj'
    have hw : Finsupp.weight ω (Finsupp.single (⟨(a, j), hj'⟩ : CoordIndex fun _ : κ => m + 1) 1) =
        ω ⟨(a, j), hj'⟩ := by
      first
        | (rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp)
        | (erw [Finsupp.weight_single]; simp)
    erw [hw]
    linarith

theorem GroundRelation.ev_monomial_coeff_mem [CharP K p] (hSub : WittFiltrationCriterion) (hΦ : IsMultiplicativeFiltration Φ) {ι : Type}
    (γ : ι → ℤ) (z : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1)) (h : ∀ l, GroundRelation p m Φ ω (γ l) (z l))
    (I' : WittMultiIndex fun _ : ι => m + 1) (I : WittMultiIndex fun _ : κ => m + 1) :
    (ev S _ z (monomial I' 1)).coeff I ∈
      Φ (Finsupp.weight ω I - Finsupp.weight
          (fun v => (p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2)) I') := by
  have key := (hSub p m K S κ Φ ω hΦ.mono hΦ.one hΦ.mul).2.2 ι γ z h I' I
  have e : ev S (fun _ : ι => m + 1) z (MvPolynomial.monomial I' 1) =
      ev K (fun _ : ι => m + 1) z (MvPolynomial.monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [e]
  exact key

theorem GroundRelation.eval [CharP K p] (hSub : WittFiltrationCriterion) (hΦ : IsMultiplicativeFiltration Φ) {ι B : Type}
    [CommRing B] (f : B →+* WittVector p (CoordPolynomial S fun _ : κ => m + 1))
    (z : ι → WittVector p (CoordPolynomial S fun _ : κ => m + 1)) (hf : ∀ b, GroundRelation p m Φ ω 0 (f b))
    (hz : ∀ l, GroundRelation p m Φ ω 0 (z l)) (F : MvPolynomial ι B) : GroundRelation p m Φ ω 0 (eval₂ f z F) := by
  induction F using MvPolynomial.induction_on with
  | C b => rw [eval₂_C]; exact hf b
  | add P Q hP hQ => rw [eval₂_add]; exact (GroundRelation.add hSub hΦ hP hQ).1
  | mul_X P n hP =>
    rw [eval₂_mul, eval₂_X]
    have := GroundRelation.mul hSub hΦ hP (hz n)
    rwa [add_zero] at this

theorem GroundRelation.eval_of_totalDegree_le [CharP K p] (hSub : WittFiltrationCriterion) (hΦ : IsMultiplicativeFiltration Φ) {ι B : Type}
    [CommRing B] (f : B →+* WittVector p (CoordPolynomial S fun _ : κ => m + 1))
    (z : ι → WittVector p (CoordPolynomial S fun _ : κ => m + 1)) (hf : ∀ b, GroundRelation p m Φ ω 0 (f b))
    (hz : ∀ l, GroundRelation p m Φ ω (-1) (z l)) (F : MvPolynomial ι B) {d : ℕ} (hF : F.totalDegree ≤ d) :
    GroundRelation p m Φ ω (-d) (eval₂ f z F) := by
  classical
  rw [F.as_sum, eval₂_sum]
  refine GroundRelation.sum2 hSub hΦ _ _ fun s hs => ?_
  rw [eval₂_monomial]
  have hProdBound : GroundRelation p m Φ ω (∑ i ∈ s.support, ((s i : ℕ) : ℤ) * (-1))
      (∏ i ∈ s.support, z i ^ s i) :=
    GroundRelation.abelianProd hSub hΦ s.support _ (fun i => z i ^ s i) fun i _ => GroundRelation.pow hSub hΦ (hz i) (s i)
  have hmul := GroundRelation.mul hSub hΦ (hf (F.coeff s)) hProdBound
  refine GroundRelation.mono hΦ ?_ hmul
  have hdeg : (s.sum fun _ e => e) ≤ F.totalDegree := le_totalDegree hs
  have hsum : (∑ i ∈ s.support, ((s i : ℕ) : ℤ)) = ((s.sum fun _ e => e : ℕ) : ℤ) := by
    simp [Finsupp.sum]
  simp only [mul_neg, mul_one, Finset.sum_neg_distrib, zero_add, hsum]
  omega

theorem GroundRelation.ev_add_taylor [CharP K p] (hSub : WittFiltrationCriterion) (hΦ : IsMultiplicativeFiltration Φ) {ι B : Type}
    [Fintype ι] [CommRing B] (f : B →+* WittVector p (CoordPolynomial S fun _ : κ => m + 1))
    (x y : ι → WittVector p (CoordPolynomial S fun _ : κ => m + 1)) (hf : ∀ b, GroundRelation p m Φ ω 0 (f b))
    (hx : ∀ l, GroundRelation p m Φ ω 0 (x l)) {γ : ℤ} (hγ : 0 ≤ γ) (hy : ∀ l, GroundRelation p m Φ ω γ (y l))
    (F : MvPolynomial ι B) :
    GroundRelation p m Φ ω γ (eval₂ f (fun l => x l + y l) F - eval₂ f x F) ∧
      GroundRelation p m Φ ω (2 * γ) (eval₂ f (fun l => x l + y l) F - eval₂ f x F -
        ∑ l, eval₂ f x (pderiv l F) * y l) := by
  classical
  have hxy : ∀ l, GroundRelation p m Φ ω 0 (x l + y l) :=
    fun l => (GroundRelation.add hSub hΦ (hx l) (GroundRelation.mono hΦ hγ (hy l))).1
  induction F using MvPolynomial.induction_on with
  | C b =>
    simp only [eval₂_C, sub_self, pderiv_C, eval₂_zero, zero_mul, Finset.sum_const_zero]
    exact ⟨GroundRelation.topPath γ, GroundRelation.topPath _⟩
  | add P Q hP hQ =>
    have e1 : eval₂ f (fun l => x l + y l) (P + Q) - eval₂ f x (P + Q) =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P) +
          (eval₂ f (fun l => x l + y l) Q - eval₂ f x Q) := by
      simp only [eval₂_add]; ring
    have e2 : eval₂ f (fun l => x l + y l) (P + Q) - eval₂ f x (P + Q) -
        ∑ l, eval₂ f x (pderiv l (P + Q)) * y l =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * y l) +
          (eval₂ f (fun l => x l + y l) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * y l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e2, e1]
    exact ⟨(GroundRelation.add hSub hΦ hP.1 hQ.1).1, (GroundRelation.add hSub hΦ hP.2 hQ.2).1⟩
  | mul_X P n hP =>
    have hs : ∑ l, eval₂ f x (pderiv l (P * X n)) * y l =
        eval₂ f x P * y n + x n * ∑ l, eval₂ f x (pderiv l P) * y l := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X,
        add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single n]
        · simp
        · intro l _ hl
          simp [Pi.single_apply, Ne.symm hl]
        · simp
      · refine Finset.sum_congr rfl fun l _ => ?_
        ring
    have e1 : eval₂ f (fun l => x l + y l) (P * X n) - eval₂ f x (P * X n) =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P) * (x n + y n) + eval₂ f x P * y n := by
      simp only [eval₂_mul, eval₂_X]; ring
    have e2 : eval₂ f (fun l => x l + y l) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * y l =
        (eval₂ f (fun l => x l + y l) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * y l) * x n +
          (eval₂ f (fun l => x l + y l) P - eval₂ f x P) * y n := by
      rw [hs]; simp only [eval₂_mul, eval₂_X]; ring
    rw [e2, e1]
    have hPx := GroundRelation.eval hSub hΦ f x hf hx P
    have a1 := GroundRelation.mul hSub hΦ hP.1 (hxy n)
    have a2 := GroundRelation.mul hSub hΦ hPx (hy n)
    rw [add_zero] at a1
    rw [zero_add] at a2
    have b1 := GroundRelation.mul hSub hΦ hP.2 (hx n)
    have b2 := GroundRelation.mul hSub hΦ hP.1 (hy n)
    rw [add_zero] at b1
    rw [← two_mul] at b2
    exact ⟨(GroundRelation.add hSub hΦ a1 a2).1, (GroundRelation.add hSub hΦ b1 b2).1⟩
end GroundRelation

section SeparableAlgebra
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def coeffwiseFiltration (p m : ℕ) (Ψ : ℤ → ℕ → Submodule K S) (n : ℤ) :
    Submodule K (CoordPolynomial S fun _ : μ => m + 1) where
  carrier := {f | ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight
      (fun v : CoordIndex fun _ : μ => m + 1 => p ^ v.1.2) d)}
  add_mem' := by
    intro a b ha hb d
    rw [MvPolynomial.coeff_add]
    exact add_mem (ha d) (hb d)
  zero_mem' := by
    intro d
    simp
  smul_mem' := by
    intro c a ha d
    rw [MvPolynomial.coeff_smul]
    exact Submodule.smul_mem _ c (ha d)

theorem coeffwiseFiltration_isMultiplicative {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S}
    (hmono : ∀ U a b, a ≤ b → Ψ a U ≤ Ψ b U) (h1 : (1 : S) ∈ Ψ 0 0)
    (hmul : ∀ a b U U', Ψ a U * Ψ b U' ≤ Ψ (a + b) (U + U')) :
    IsMultiplicativeFiltration (coeffwiseFiltration (μ := μ) p m Ψ) := by
  classical
  refine ⟨fun a b hab f hf d => hmono _ a b hab (hf d), fun d => ?_, fun a b => ?_⟩
  · rw [MvPolynomial.coeff_one]
    split_ifs with h
    · subst h; simpa using h1
    · exact zero_mem _
  · rw [Submodule.mul_le]
    intro f hf g hg d
    rw [MvPolynomial.coeff_mul]
    refine Submodule.sum_mem _ fun unflatten2 huv => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
    have := hmul a b _ _ (Submodule.mul_mem_mul (hf unflatten2.1) (hg unflatten2.2))
    rwa [← map_add, huv] at this
end SeparableAlgebra

end ArithmeticCore.FixedDegree2.WittGroundRelation
