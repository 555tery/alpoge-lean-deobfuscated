import RationalAbc.Elimination.LeadingCoefficientRelation
import RationalAbc.Elimination.Support

/-!
# Determinant bound in an ideal power

Project 11, P.M78287. Original mathematics: Alpöge–Anonymous–Claude.
The unique box remainder gives a finite free quotient with box monomial
basis. Multiplication by the shifted relation has a norm whose determinant
has one low-weight row for each exponent of weight at most δ. Every such
row lies in the extended ideal, yielding the required ideal power. The
permutation terms have a common total exponent cost, so that cost cancels
in the weight bound. The leading coefficient is nonzero and supported on
the complementary variables by the norm identity and support divisibility.
The original proof is retained with descriptive names. The adapted steps
make quotient algebra maps, ideal subtraction and the finite ideal product explicit. The leading
coefficient relation remains an explicit original hypothesis.
-/

open MvPolynomial Finsupp
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 70–76
def DeterminantWeightBound : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g δ : ℕ) (J : Ideal (MvPolynomial σ K)), RelationHypotheses w f τ U a γ g → δ < g →
    (∀ Q ∈ U, ∀ β, weight (w ∘ f) β ≤ δ → (τ Q).coeff β ∈ J) →
    ∃ R, R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ ∧ R ∈ J ^ {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard ∧
      WeightAtMost w R (γ * ∏ v, a v)

-- Project 11 · P.M90124 · lines 98–98
def DeterminantIdealPowerBound : Prop :=
  UniqueBoxRemainder → WeightedRemainderBound → DivisorPreservesSupport → LeadingCoefficientRelation → DeterminantWeightBound


section Box

variable {φ B : Type} [Fintype φ] [CommRing B] (a : φ → ℕ)

-- Project 11 · P.M78287 · lines 11–12
private def boxExponent (i : (v : φ) → Fin (a v)) : φ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v : ℕ)

-- Project 11 · P.M78287 · lines 14–15
private lemma boxExponent_apply (i : (v : φ) → Fin (a v)) (v : φ) : boxExponent a i v = i v := by
  simp [boxExponent]

-- Project 11 · P.M78287 · lines 17–18
private lemma boxExponent_injective : Function.Injective (boxExponent a) := fun i j h =>
  funext fun v => Fin.ext <| by rw [← boxExponent_apply a i v, ← boxExponent_apply a j v, h]

-- Project 11 · P.M78287 · lines 20–24
private lemma box_sum_coeff [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) (j : (v : φ) → Fin (a v)) :
    (∑ i, monomial (boxExponent a i) (c i)).coeff (boxExponent a j) = c j := by
  rw [coeff_sum]
  simp only [coeff_monomial, (boxExponent_injective a).eq_iff]
  simp

-- Project 11 · P.M78287 · lines 26–32
private lemma box_sum_coeff_outside [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) {m : φ →₀ ℕ}
    (hm : ¬ ∀ v, m v < a v) : (∑ i, monomial (boxExponent a i) (c i)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd (fun v => by rw [boxExponent_apply]; exact (i v).isLt) hm

-- Project 11 · P.M78287 · lines 34–41
private lemma box_sum_eq [DecidableEq φ] {R : MvPolynomial φ B} (hR : ∀ β ∈ R.support, ∀ v, β v < a v) :
    ∑ i, monomial (boxExponent a i) (R.coeff (boxExponent a i)) = R := by
  ext m
  by_cases hm : ∀ v, m v < a v
  · have : m = boxExponent a fun v => ⟨m v, hm v⟩ := by ext v; rw [boxExponent_apply]
    rw [this, box_sum_coeff]
  · rw [box_sum_coeff_outside a _ hm]
    exact (MvPolynomial.notMem_support_iff.mp fun h => hm (hR m h)).symm

variable (G : φ → MvPolynomial φ B)

-- Project 11 · P.M78287 · lines 45–47
private def HasUniqueBoxRemainder : Prop :=
  ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
    (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

-- Project 11 · P.M78287 · lines 49–55 · adapted
private lemma quotient_linearCombination [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) :
    Fintype.linearCombination B
        (fun i => Ideal.Quotient.mk (Ideal.span (Set.range G)) (monomial (boxExponent a i) (1 : B))) c =
      Ideal.Quotient.mk _ (∑ i, monomial (boxExponent a i) (c i)) := by
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let Q := Ideal.Quotient.mkₐ B (Ideal.span (Set.range G))
  calc c i • Ideal.Quotient.mk (Ideal.span (Set.range G)) (monomial (boxExponent a i) (1 : B))
      = Q (c i • monomial (boxExponent a i) (1 : B)) := by
        exact (map_smul Q (c i) (monomial (boxExponent a i) (1 : B))).symm
    _ = _ := by simp only [smul_monomial, smul_eq_mul, mul_one, Q, Ideal.Quotient.mkₐ_eq_mk]

-- Project 11 · P.M78287 · lines 57–74
private def boxQuotientEquiv [DecidableEq φ] (hG : HasUniqueBoxRemainder a G) :
    (((v : φ) → Fin (a v)) → B) ≃ₗ[B] MvPolynomial φ B ⧸ Ideal.span (Set.range G) :=
  LinearEquiv.ofBijective
    (Fintype.linearCombination B fun i => Ideal.Quotient.mk _ (monomial (boxExponent a i) (1 : B))) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc => ?_, fun y => ?_⟩
    · rw [quotient_linearCombination, Ideal.Quotient.eq_zero_iff_mem] at hc
      have hBoxSupport : ∀ β ∈ (∑ i, monomial (boxExponent a i) (c i)).support, ∀ v, β v < a v := fun β hβ => by
        by_contra h
        exact (MvPolynomial.mem_support_iff.mp hβ) (box_sum_coeff_outside a c h)
      have hP : ∑ i, monomial (boxExponent a i) (c i) = 0 :=
        (hG _).unique ⟨hBoxSupport, by rw [sub_self]; exact zero_mem _⟩ ⟨fun β hβ => by simp at hβ, by rwa [sub_zero]⟩
      funext i
      rw [← box_sum_coeff a c i, hP, Pi.zero_apply]
      rfl
    · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨R, ⟨hR, hIdeal⟩, -⟩ := hG F
      exact ⟨fun i => R.coeff (boxExponent a i), by
        rw [quotient_linearCombination, box_sum_eq a hR]; exact (Ideal.Quotient.eq.mpr hIdeal).symm⟩

-- Project 11 · P.M78287 · lines 76–78
private lemma boxQuotientEquiv_apply [DecidableEq φ] (hG : HasUniqueBoxRemainder a G) (c : ((v : φ) → Fin (a v)) → B) :
    boxQuotientEquiv a G hG c = Ideal.Quotient.mk _ (∑ i, monomial (boxExponent a i) (c i)) :=
  quotient_linearCombination a G c

-- Project 11 · P.M78287 · lines 80–82
private def boxQuotientBasis [DecidableEq φ] (hG : HasUniqueBoxRemainder a G) :
    Module.Basis ((v : φ) → Fin (a v)) B (MvPolynomial φ B ⧸ Ideal.span (Set.range G)) :=
  Module.Basis.ofEquivFun (boxQuotientEquiv a G hG).symm

-- Project 11 · P.M78287 · lines 84–89
private lemma boxQuotientBasis_apply [DecidableEq φ] (hG : HasUniqueBoxRemainder a G) (i : (v : φ) → Fin (a v)) :
    boxQuotientBasis a G hG i = Ideal.Quotient.mk _ (monomial (boxExponent a i) (1 : B)) := by
  simp only [boxQuotientBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rw [boxQuotientEquiv_apply]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp), Pi.single_eq_same]

-- Project 11 · P.M78287 · lines 91–98
private lemma boxQuotientBasis_repr [DecidableEq φ] (hG : HasUniqueBoxRemainder a G) {F R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) (hIdeal : F - R ∈ Ideal.span (Set.range G)) (i : (v : φ) → Fin (a v)) :
    (boxQuotientBasis a G hG).repr (Ideal.Quotient.mk (Ideal.span (Set.range G)) F) i = R.coeff (boxExponent a i) := by
  have : Ideal.Quotient.mk (Ideal.span (Set.range G)) F =
      boxQuotientEquiv a G hG (fun i : (v : φ) → Fin (a v) => R.coeff (boxExponent a i)) := by
    rw [boxQuotientEquiv_apply, box_sum_eq a hR]
    exact Ideal.Quotient.eq.mpr hIdeal
  rw [boxQuotientBasis, Module.Basis.ofEquivFun_repr_apply, this, LinearEquiv.symm_apply_apply]

end Box

section Weight

variable {σ K : Type} [Field K] (w : σ → ℕ)

-- Project 11 · P.M78287 · lines 106–107
private def CoefficientWeightBudget (c y : ℕ) (P : Polynomial (MvPolynomial σ K)) : Prop :=
  ∀ i, ∀ m ∈ (P.coeff i).support, weight w m + c ≤ y

-- Project 11 · P.M78287 · lines 109–111
private lemma CoefficientWeightBudget.zero (c y : ℕ) : CoefficientWeightBudget w c y (0 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  simp at hm

-- Project 11 · P.M78287 · lines 113–116
private lemma CoefficientWeightBudget.one : CoefficientWeightBudget w 0 0 (1 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  rw [Polynomial.coeff_one] at hm
  split_ifs at hm <;> simp_all

variable {w}

-- Project 11 · P.M78287 · lines 120–126
private lemma CoefficientWeightBudget.add {c y : ℕ} {P Q : Polynomial (MvPolynomial σ K)} (hP : CoefficientWeightBudget w c y P)
    (hQ : CoefficientWeightBudget w c y Q) : CoefficientWeightBudget w c y (P + Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_add] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  exacts [hP i m h, hQ i m h]

-- Project 11 · P.M78287 · lines 128–138
private lemma CoefficientWeightBudget.mul {c₁ c₂ y₁ y₂ : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : CoefficientWeightBudget w c₁ y₁ P) (hQ : CoefficientWeightBudget w c₂ y₂ Q) : CoefficientWeightBudget w (c₁ + c₂) (y₁ + y₂) (P * Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  have h₁ := hP x.1 m₁ hm₁
  have h₂ := hQ x.2 m₂ hm₂
  rw [map_add]
  omega

-- Project 11 · P.M78287 · lines 140–144
private lemma CoefficientWeightBudget.sign_smul {c y : ℕ} {P : Polynomial (MvPolynomial σ K)} (s : ℤˣ)
    (hP : CoefficientWeightBudget w c y P) : CoefficientWeightBudget w c y (s • P) := by
  intro i m hm
  rw [Units.smul_def, Polynomial.coeff_smul] at hm
  exact hP i m (MvPolynomial.support_smul hm)

-- Project 11 · P.M78287 · lines 146–153
private lemma CoefficientWeightBudget.sum {ι : Type} (s : Finset ι) {c y : ℕ} {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, CoefficientWeightBudget w c y (P j)) : CoefficientWeightBudget w c y (∑ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact CoefficientWeightBudget.zero w c y
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

-- Project 11 · P.M78287 · lines 155–163
private lemma CoefficientWeightBudget.prod {ι : Type} (s : Finset ι) {c y : ι → ℕ} {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, CoefficientWeightBudget w (c j) (y j) (P j)) :
    CoefficientWeightBudget w (∑ j ∈ s, c j) (∑ j ∈ s, y j) (∏ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoefficientWeightBudget.one w
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Weight

section Shift

variable {σ φ K : Type} [Field K]

-- Project 11 · P.M78287 · lines 171–173
private lemma liftShiftPolynomial_coeff (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (Q : MvPolynomial σ K)
    (β : φ →₀ ℕ) : (liftShiftPolynomial τ Q).coeff β = Polynomial.C ((τ Q).coeff β) * Polynomial.X := by
  rw [liftShiftPolynomial, coeff_C_mul, coeff_map, mul_comm]

-- Project 11 · P.M78287 · lines 175–181
private lemma liftShiftPolynomial_support {τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)}
    {Q : MvPolynomial σ K} {β : φ →₀ ℕ} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ (((liftShiftPolynomial τ Q).coeff β).coeff i).support) : m ∈ ((τ Q).coeff β).support := by
  rw [liftShiftPolynomial_coeff, Polynomial.coeff_C_mul_X] at hm
  split_ifs at hm
  · exact hm
  · simp at hm

end Shift

-- Project 11 · P.M78287 · lines 185–335 · adapted
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem determinant_ideal_power_bound : DeterminantIdealPowerBound := by
  intro hU hW hD hM σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ hLowCoeff
  classical
  obtain ⟨f₀, hf₀, h, M, hh, hlc, hLeadingSupport, hRelation⟩ := hM σ φ K w f τ U a γ g hF
  let G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)) := fun v => X v ^ a v + liftShiftPolynomial τ (h v)
  have hwt : ∀ Q ∈ U, ∀ β i, ∀ m ∈ (((liftShiftPolynomial τ Q).coeff β).coeff i).support,
      weight w m + weight (w ∘ f) β ≤ γ :=
    fun Q hQ β i m hm => hF.shift.total Q γ (hF.weightBound Q hQ) β m (liftShiftPolynomial_support hm)
  have hBoxGenerators : BoxGenerators (w ∘ f) a g G := by
    refine ⟨(Nat.zero_le γ).trans_lt hF.lt, fun v => ⟨hF.box v, fun β hβ => ?_⟩⟩
    have hNonzero : (liftShiftPolynomial τ (h v)).coeff β ≠ 0 := by
      simpa only [G, add_sub_cancel_left, MvPolynomial.mem_support_iff] using hβ
    obtain ⟨i, hi⟩ : ∃ i, ((liftShiftPolynomial τ (h v)).coeff β).coeff i ≠ 0 := by
      by_contra hc
      exact hNonzero (Polynomial.ext fun n => by rw [not_exists_not.mp hc n, Polynomial.coeff_zero])
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hi
    have := hwt _ (hh v) β i m (MvPolynomial.mem_support_iff.mpr hm)
    exact (le_add_self.trans this).trans_lt hF.lt
  have hGeneratorWeight : ∀ v, NestedWeightBound w (w ∘ f) (G v) g := by
    intro v β i m hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hX | hX
    · rw [coeff_X_pow] at hX
      split_ifs at hX with hβ
      · subst hβ
        rw [Polynomial.coeff_one] at hX
        split_ifs at hX
        · rw [MvPolynomial.support_one, Finset.mem_singleton] at hX
          rw [hX, map_zero, zero_add, weight_single, smul_eq_mul, Function.comp_apply, hF.box v]
        · simp at hX
      · simp at hX
    · exact (hwt _ (hh v) β i m hX).trans hF.lt.le
  have hG : HasUniqueBoxRemainder a G := hU φ _ (w ∘ f) a g G hBoxGenerators
  let g₀ := liftShiftPolynomial τ f₀
  have hProductWeight : ∀ i : (v : φ) → Fin (a v), NestedWeightBound w (w ∘ f) (g₀ * monomial (boxExponent a i) 1)
      (γ + weight (w ∘ f) (boxExponent a i)) := by
    intro i β j m hm
    rw [coeff_mul_monomial'] at hm
    split_ifs at hm with hle
    · rw [mul_one] at hm
      have h₁ := hwt f₀ hf₀ _ j m hm
      have h₂ : weight (w ∘ f) β = weight (w ∘ f) (β - boxExponent a i) + weight (w ∘ f) (boxExponent a i) := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      omega
    · simp at hm
  choose R hRBox hRIdeal hRWeight using fun i : (v : φ) → Fin (a v) =>
    hW σ φ K w (w ∘ f) a g _ G (g₀ * monomial (boxExponent a i) 1) hBoxGenerators hGeneratorWeight (hProductWeight i)
  let N := Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) g₀)
  have hentry : ∀ i' i, Algebra.leftMulMatrix (boxQuotientBasis a G hG) (Ideal.Quotient.mk _ g₀) i' i =
      (R i).coeff (boxExponent a i') := by
    intro i' i
    rw [Algebra.leftMulMatrix_eq_repr_mul, boxQuotientBasis_apply, ← map_mul, boxQuotientBasis_repr a G hG (hRBox i) (hRIdeal i)]
  have hNormDet : N = ∑ π : Equiv.Perm ((v : φ) → Fin (a v)),
      Equiv.Perm.sign π • ∏ i, (R i).coeff (boxExponent a (π i)) := by
    simp only [N, Algebra.norm_eq_matrix_det (boxQuotientBasis a G hG), Matrix.det_apply, hentry]
  obtain ⟨q, z, hz, hRelationEq⟩ := Ideal.mem_span_insert.mp hRelation
  have hNormPower : M ^ Fintype.card ((v : φ) → Fin (a v)) =
      Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q) * N := by
    rw [← Algebra.norm_algebraMap_of_basis (boxQuotientBasis a G hG), ← map_mul]
    congr 1
    rw [IsScalarTower.algebraMap_apply _ (MvPolynomial φ (Polynomial (MvPolynomial σ K))) _,
      MvPolynomial.algebraMap_eq]
    change Ideal.Quotient.mk (Ideal.span (Set.range G)) (C M) = _
    have hz0 : Ideal.Quotient.mk (Ideal.span (Set.range G)) z = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (show z ∈ Ideal.span (Set.range G) from hz)
    rw [hRelationEq, map_add, map_mul, hz0, add_zero]
  have hLeadingPower : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) =
      (Algebra.norm (Polynomial (MvPolynomial σ K)) (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)).leadingCoeff *
        N.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_pow, hNormPower, Polynomial.leadingCoeff_mul]
  have hNonzero : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) ≠ 0 := pow_ne_zero _ hlc
  have hNormLeadingNonzero : N.leadingCoeff ≠ 0 := fun h0 => hNonzero (by rw [hLeadingPower, h0, mul_zero])
  have hRS : N.leadingCoeff ∈ supported K (Set.range f)ᶜ :=
    hD σ K _ _ _ hNonzero (Subalgebra.pow_mem _ hLeadingSupport _) (Dvd.intro_left _ hLeadingPower.symm)
  let J' : Ideal (Polynomial (MvPolynomial σ K)) := J.map Polynomial.C
  let I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    { carrier := {F | ∀ β, weight (w ∘ f) β ≤ δ → F.coeff β ∈ J'}
      add_mem' := fun hF hG β hβ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact J'.add_mem (hF β hβ) (hG β hβ)
      zero_mem' := fun β _ => by simp
      smul_mem' := fun c F hF β hβ => by
        rw [smul_eq_mul, coeff_mul]
        refine J'.sum_mem fun x hx => J'.mul_mem_left _ (hF _ ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        calc weight (w ∘ f) x.2 ≤ weight (w ∘ f) x.1 + weight (w ∘ f) x.2 := Nat.le_add_left _ _
          _ = weight (w ∘ f) β := by rw [← map_add, hx]
          _ ≤ δ := hβ }
  have hShiftInIdeal : ∀ Q ∈ U, liftShiftPolynomial τ Q ∈ I := fun Q hQ β hβ => by
    rw [liftShiftPolynomial_coeff]
    exact J'.mul_mem_right _ (Ideal.mem_map_of_mem _ (hLowCoeff Q hQ β hβ))
  have hGeneratorInIdeal : ∀ v, G v ∈ I := fun v β hβ => by
    have hNonzero : Finsupp.single v (a v) ≠ β := by
      rintro rfl
      rw [weight_single, smul_eq_mul, Function.comp_apply, hF.box v] at hβ
      omega
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow]
    simp only [hNonzero, ite_false, zero_add]
    exact hShiftInIdeal _ (hh v) β hβ
  have hSpanInIdeal : Ideal.span (Set.range G) ≤ I := Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact hGeneratorInIdeal v)
  have hRLowCoeff : ∀ i' i, weight (w ∘ f) (boxExponent a i') ≤ δ → (R i).coeff (boxExponent a i') ∈ J' := by
    intro i' i hi'
    have h₁ : g₀ * monomial (boxExponent a i) 1 ∈ I := I.mul_mem_right _ (hShiftInIdeal f₀ hf₀)
    have hSub : g₀ * monomial (boxExponent a i) 1 - R i ∈ I := hSpanInIdeal (hRIdeal i)
    have hA := h₁ (boxExponent a i') hi'
    have hB := hSub (boxExponent a i') hi'
    rw [MvPolynomial.coeff_sub] at hB
    have hC : (g₀ * monomial (boxExponent a i) 1).coeff (boxExponent a i') -
        ((g₀ * monomial (boxExponent a i) 1).coeff (boxExponent a i') - (R i).coeff (boxExponent a i')) ∈ J' :=
      Submodule.sub_mem J' hA hB
    rwa [sub_sub_cancel] at hC
  let L := Finset.univ.filter fun i : (v : φ) → Fin (a v) => weight (w ∘ f) (boxExponent a i) ≤ δ
  have hNormInPower : N ∈ J' ^ L.card := by
    rw [hNormDet]
    refine Ideal.sum_mem _ fun π _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i => weight (w ∘ f) (boxExponent a (π i)) ≤ δ]
    refine Ideal.mul_mem_right _ _ ?_
    have hc : (Finset.univ.filter fun i => weight (w ∘ f) (boxExponent a (π i)) ≤ δ).card = L.card :=
      Finset.card_bij (fun i _ => π i) (by simp [L]) (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, by simpa [L] using hj, by simp⟩)
    rw [← hc]
    let T := Finset.univ.filter fun i : (v : φ) → Fin (a v) => weight (w ∘ f) (boxExponent a (π i)) ≤ δ
    change (∏ i ∈ T, (R i).coeff (boxExponent a (π i))) ∈ J' ^ T.card
    have hProd : (∏ i ∈ T, (R i).coeff (boxExponent a (π i))) ∈ ∏ _i ∈ T, J' :=
      Ideal.prod_mem_prod fun i hi => hRLowCoeff _ _ (Finset.mem_filter.mp hi).2
    rwa [Finset.prod_const] at hProd
  have hLeadingInPower : N.leadingCoeff ∈ J ^ L.card := by
    have : N ∈ (J ^ L.card).map Polynomial.C := by rw [Ideal.map_pow]; exact hNormInPower
    exact Ideal.mem_map_C_iff.mp this _
  have hρ : {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard = L.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (boxExponent_injective a)]
    congr 1
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, L]
    constructor
    · intro hβ
      have hlt : ∀ v, β v < a v := fun v => by
        have h₁ : β v * w (f v) ≤ weight (w ∘ f) β := by
          have := Finset.single_le_sum (f := fun v => β v • (w ∘ f) v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ v)
          simpa [weight_eq_sum] using this
        have h₂ := hF.box v
        by_contra hc
        have := Nat.mul_le_mul_right (w (f v)) (not_lt.mp hc)
        linarith
      refine ⟨fun v => ⟨β v, hlt v⟩, ?_, ?_⟩
      · have : (boxExponent a fun v => ⟨β v, hlt v⟩) = β := by ext v; rw [boxExponent_apply]
        rwa [this]
      · ext v; rw [boxExponent_apply]
    · rintro ⟨i, hi, rfl⟩
      exact hi
  have hNormWeight : CoefficientWeightBudget w (∑ i, weight (w ∘ f) (boxExponent a i))
      (Fintype.card ((v : φ) → Fin (a v)) * γ + ∑ i, weight (w ∘ f) (boxExponent a i)) N := by
    rw [hNormDet]
    refine CoefficientWeightBudget.sum _ fun π _ => CoefficientWeightBudget.sign_smul _ ?_
    have := CoefficientWeightBudget.prod Finset.univ (c := fun i => weight (w ∘ f) (boxExponent a (π i)))
      (y := fun i => γ + weight (w ∘ f) (boxExponent a i)) fun i _ => fun j m hm => hRWeight i _ j m hm
    rwa [Equiv.sum_comp π (fun i => weight (w ∘ f) (boxExponent a i)), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
  have hcard : Fintype.card ((v : φ) → Fin (a v)) = ∏ v, a v := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl (fun v _ => Fintype.card_fin (a v))
  refine ⟨N.leadingCoeff, hNormLeadingNonzero, hRS, by rw [hρ]; exact hLeadingInPower, fun m hm => ?_⟩
  have := Nat.le_of_add_le_add_right (hNormWeight N.natDegree m hm)
  rwa [hcard, mul_comm] at this


/-- Discharge the four original inputs using the standalone translations.
The conditional theorem above remains the exact translation of P.M78287. -/
theorem determinant_weight_bound : DeterminantWeightBound :=
  determinant_ideal_power_bound unique_box_remainder weighted_remainder_bound
    divisor_preserves_support leading_coefficient_relation

end RationalAbcReading.Elimination
