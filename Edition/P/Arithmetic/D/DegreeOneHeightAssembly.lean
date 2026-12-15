/- Reading edition
Collects divisibility and quotient height bounds, monomial shape and polynomial bound
estimates for degree one denominator systems, and assembles them into the degree one
height reduction statement.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly
public import P.Arithmetic.R.RelationDegreeAndHouseBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.HasSmallRelation3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.HeightElimination

namespace DegreeOneHeightAssembly

theorem integerLogHeight_le_of_dvd2 {x a : ℤ} (ha : a ≠ 0) (h : x ∣ a) : integerLogHeight x ≤ integerLogHeight a := by
  have : |x| ≤ |a| := Int.le_of_dvd (abs_pos.2 ha) ((abs_dvd_abs x a).2 h)
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast this))

theorem logHeight_div_le {a b : ℤ} (hb : b ≠ 0) {B : ℝ} (h₁ : integerLogHeight a ≤ B) (h₂ : integerLogHeight b ≤ B) :
    Height.logHeight₁ ((a : ℚ) / b) ≤ B := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using (integerLogHeight_nonneg b).trans h₂
  have key : ∀ x : ℤ, integerLogHeight x ≤ B → Real.log (x.natAbs : ℝ) ≤ B := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · simpa using (integerLogHeight_nonneg b).trans h₂
    · rw [Nat.cast_natAbs, Int.cast_abs]
      exact (Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 h0)) (le_max_right _ _)).trans hx
  have h3 := key _ ((integerLogHeight_le_of_dvd2 ha (Rat.num_dvd a hb)).trans h₁)
  have h4 := key _ ((integerLogHeight_le_of_dvd2 hb (Rat.den_dvd a b)).trans h₂)
  rw [Int.natAbs_natCast] at h4
  rw [← Rat.divInt_eq_div, Rat.logHeight₁_eq_log_max]
  rcases le_total (Rat.divInt a b).num.natAbs (Rat.divInt a b).den with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem height_pow_le2 (x : ℤ) (a : ℕ) : integerLogHeight (x ^ a) ≤ a * integerLogHeight x := by
  induction a with
  | zero => simp [integerLogHeight]
  | succ a ih =>
    rw [pow_succ]
    push_cast
    linarith [logHeight_mul_le2 (x ^ a) x]

theorem height_of_pos {x : ℤ} (h : 0 < x) : integerLogHeight x = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast h
  rw [integerLogHeight, abs_of_pos (by linarith), max_eq_right this]

theorem intCast_eval_eq_aeval3 {ι : Type} (x : ι → ℤ) (F : MvPolynomial ι ℤ) :
    ((eval x F : ℤ) : ℚ) = aeval (fun l => (x l : ℚ)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

theorem exists_monomial_eq {σ : Type} {f : MvPolynomial σ ℤ} {e : ℕ} (h : IsBoundedMonomial2 f e) :
    ∃ a : σ →₀ ℕ, f = monomial a 1 ∧ a.degree ≤ e := by
  obtain ⟨⟨a, rfl⟩, h⟩ := h
  rw [totalDegree_monomial a one_ne_zero] at h
  exact ⟨a, rfl, h⟩

variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ]

omit [DecidableEq φ] in
theorem shearProduct_monomial_bound (T : Finset φ) : IsBoundedMonomial2 (degree_le_of_bounded_shear σ ν T) (2 * Fintype.card φ + 2) := by
  refine (((bounded_monomial_X _).mul (bounded_monomial_prod _ fun f _ => bounded_monomial_X _)).mul (bounded_monomial_prod _ fun f _ => bounded_monomial_X _)).mono ?_
  have := Finset.card_le_univ T
  rw [Finset.card_univ, Fintype.card_option]
  omega

theorem degreeOne_polynomialBounds (hS : PolynomialBoundRenameMonomial) {k a k' Q : ℕ} {J : ℝ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (hIndexJ : 3 * Q ≤ J)
    (hk : k + (2 * Fintype.card φ + a + 5) ≤ k') (hD : SmallHeight k (3 * Q) J (hom k D))
    (hb : ∀ f w, SmallHeight k (3 * Q) J (hom k (b f w))) :
    SmallHeight k' Q J (gadgetDenominator k D bi) ∧ ∀ l, SmallHeight k' Q J (gadgetRelation k a D b bi l) := by
  have two : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g g' : MvPolynomial (GridBoundary σ ν φ) ℤ} {e e' : ℕ},
      SmallHeight k (3 * Q) J F → IsBoundedMonomial2 g e → IsBoundedMonomial2 g' e' → k + e ≤ k' → k + e' ≤ k' →
      SmallHeight k' Q J (rename .inl F * g) ∧ SmallHeight k' Q J (rename .inl F * (g - g')) := by
    intro F g g' e e' hF hg hg' he heBound2
    obtain ⟨x, rfl, hx⟩ := exists_monomial_eq hg
    obtain ⟨y, rfl, hy⟩ := exists_monomial_eq hg'
    exact hS _ _ _ k k' Q J F x y Sum.inl_injective hIndexJ hF (by omega) (by omega)
  have one : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g : MvPolynomial (GridBoundary σ ν φ) ℤ} {e : ℕ},
      SmallHeight k (3 * Q) J F → IsBoundedMonomial2 g e → k + e ≤ k' → SmallHeight k' Q J (rename .inl F * g) :=
    fun hF hg he => (two hF hg hg he he).1
  have hOneBound6 : ∀ f, IsBoundedMonomial2 (o097893 bi σ f) 1 := fun f => bounded_monomial_X _
  refine ⟨one hD ((hOneBound6 none).mul (shearProduct_monomial_bound _)) (by omega), ?_⟩
  rintro (⟨f, w⟩ | ⟨f, i⟩)
  · exact one (hb f w) (((bounded_monomial_X _).mul (hOneBound6 none)).mul (shearProduct_monomial_bound _)) (by omega)
  · rw [gadgetRelation]
    split_ifs
    · exact one hD ((shearProduct_monomial_bound _).mul (((bounded_monomial_X _).mul (hOneBound6 _)).mul ((bounded_monomial_X _).pow a))) (by omega)
    · rw [mul_sub, mul_sub, mul_one]
      exact (two hD ((shearProduct_monomial_bound _).mul (hOneBound6 none)) ((shearProduct_monomial_bound _).mul ((hOneBound6 none).mul
        (((bounded_monomial_X _).mul (bounded_monomial_X _)).mul ((bounded_monomial_X _).pow a)))) (by omega) (by omega)).2

theorem liftCondition_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {τ ψ : Type} {e : τ → α}
    {u : ψ → α} {k k' : ℕ} {P : JetCoeffIndex K n (α ⊕ β)} (h : WittPolynomialConditions p K n den num e u k P) (hk : k ≤ k') :
    WittPolynomialConditions p K n den num e u k' P := by
  have m : ∀ {ι : Type} {A : JetCoeffIndex K n ι}, A ∈ weightAtMost p _ K 1 k → A ∈ weightAtMost p _ K 1 k' := fun hA =>
    mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hA a ha).trans (Nat.cast_le.2 hk)
  obtain ⟨Q, γ, A, j, h1, h2, h3, h4, h5, h6⟩ := h.top
  exact ⟨m h.deg, fun f => (h.loc f).imp fun R hR => ⟨m hR.1, hR.2⟩, Q, γ, A, j, h1.trans hk, h2, h3,
    h4.trans (Nat.cast_le.2 hk), m h5, h6⟩

theorem combinedBound_components (n k k' leftDegree2 rightDegree2 coeffDegree2 extraDegree : ℕ) :
    (leftDegree2 + rightDegree2) * k + (n * k + 1) * (coeffDegree2 * ((leftDegree2 + rightDegree2) * k * k + 2)) + 1 ≤ gadgetDegreeBound n k k' leftDegree2 rightDegree2 coeffDegree2 extraDegree ∧
    k' + 2 * k + 2 * extraDegree + n * k + 5 ≤ gadgetDegreeBound n k k' leftDegree2 rightDegree2 coeffDegree2 extraDegree := by
  rw [gadgetDegreeBound]
  generalize leftDegree2 + rightDegree2 = c
  generalize n * k = a
  obtain ⟨W, hW⟩ : ∃ W, W = (c + 2) ^ 2 * (k + 1) ^ 3 := ⟨_, rfl⟩
  have h0 : (c + 2) * (k + 1) ^ 2 ≤ W :=
    hW ▸ Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) (Nat.pow_le_pow_right (Nat.succ_pos k) (by norm_num))
  have h1 : c * k * k + 2 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k), Nat.zero_le (k * k)]) h0
  have h2 : c * k + 1 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k * k), Nat.zero_le (k * k)]) h0
  have h3 : (a + 1) * (coeffDegree2 * (c * k * k + 2)) ≤ (a + 2) * ((coeffDegree2 + 1) * W) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h1)
  have h4 : W ≤ (a + 2) * ((coeffDegree2 + 1) * W) :=
    (Nat.le_mul_of_pos_left W (Nat.succ_pos coeffDegree2)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have e : 8 * (a + 2) * (coeffDegree2 + 1) * (c + 2) ^ 2 * (k + 1) ^ 3 = 8 * ((a + 2) * ((coeffDegree2 + 1) * W)) := by rw [hW]; ring
  rw [e]
  omega
end DegreeOneHeightAssembly
open DegreeOneHeightAssembly

theorem degree_one_assembly : GadgetReductionAssembly := by
  intro hH hS hC hP hR hV σ ν ζ φ _ _ _ _ _ n k k' hkMAux κ m kBound specialize2 _ hk hI hM hkM J t D b bi cls M hIndexJ ht hDBound7 hbStep hD hbIntegrable
    hint hinf hTrace4 M0 growthProp hpr
  obtain ⟨n1, hFirstBound4⟩ := combinedBound_components n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ)
  replace n1 := (Nat.cast_le (α := ℝ)).2 (n1.trans hkM)
  replace hFirstBound4 := hFirstBound4.trans hkM
  have hc : Fintype.card σ + Fintype.card ν = Fintype.card (σ ⊕ ν) := Fintype.card_sum.symm
  rw [hc] at n1 hIndexJ
  have hFirstCond : k * (Fintype.card (σ ⊕ ν) + 1) ≤ hkMAux * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have jacobian_val_le_of_perm_bound : ∀ x : ℕ, x ≤ kBound + hkMAux * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) + 3 * specialize2 + 1 →
    (x : ℝ) ≤ J := fun x hx => (Nat.cast_le.2 hx).trans hIndexJ
  have hOneLeJ : 1 ≤ J := by exact_mod_cast jacobian_val_le_of_perm_bound 1 (by omega)
  have hLambdaBounds := jacobian_val_le_of_perm_bound _ (show 3 * specialize2 ≤ _ by omega)
  have hJCube := jacobian_val_le_of_perm_bound _ (show k * (Fintype.card (σ ⊕ ν) + 1) ≤ _ by omega)
  have hJ8 : 0 < J := by linarith
  have hK6 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 * specialize2 + 2 * n * k ^ 2 + 1 := ⟨_, rfl⟩
  rw [← hQ] at hDBound7 hbStep hinf
  have hOneLeQ : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have hLift4 : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ} {Q' : ℕ}, SmallHeight k Q J F → Q' ≤ Q → SmallHeight k Q' J (hom k F) := by
    intro F Q' hF hQ'
    obtain ⟨h1, h2, -⟩ := (hH _ k).1 F hF.1
    refine ⟨h1, fun a => ?_⟩
    rcases h2 a with h | ⟨c, h⟩ <;> rw [h]
    · simpa [integerLogHeight] using hJ8.le
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ') (integerLogHeight_nonneg _)).trans (hF.2 c)
  obtain ⟨N, x, hPos13, hx, lambdaNNReal, lx, -⟩ := hC _ t (k * J) ht (by positivity)
  obtain ⟨x₀, hxNone, hxSome⟩ : ∃ x₀ : Option (σ ⊕ ν) → ℤ, x₀ none = N ∧ ∀ l, x₀ (some l) = x l :=
    ⟨fun o => o.elim N x, rfl, fun _ => rfl⟩
  generalize hcd : (Fintype.card (σ ⊕ ν) : ℝ) = c at lambdaNNReal lx
  have c0 : 0 ≤ c := hcd ▸ Nat.cast_nonneg _
  push_cast at n1 hLambdaBounds hJCube
  rw [hcd] at n1 hJCube
  have hCastNNeZero : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 hPos13.ne'
  have hxHeight : ∀ o, integerLogHeight (x₀ o) ≤ c * (k * J) := by
    rintro (_ | l)
    exacts [hxNone ▸ lambdaNNReal, hxSome l ▸ lx l]
  have val : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ}, SmallHeight k Q J F →
      ((eval x₀ (hom k F) : ℤ) : ℚ) = (N : ℚ) ^ k * aeval t F ∧ integerLogHeight (eval x₀ (hom k F)) ≤ (c * k * k + 2) * J := by
    intro F hF
    refine ⟨?_, ?_⟩
    · rw [intCast_eval_eq_aeval3, ((hH _ k).1 F hF.1).2.2 ℚ _ t fun l => by rw [hxNone, hxSome, hx], hxNone]
    · have h1 := hLift4 (Q' := 1) hF (by omega)
      have := hV _ _ x₀ k J _ h1.1 hJ8.le (by positivity) (fun a => by simpa using h1.2 a) hxHeight
      rw [Fintype.card_option, Nat.cast_succ, hcd] at this
      linarith
  have D_one_pos : eval x₀ (hom k D) ≠ 0 := fun h => by
    have := (val hDBound7).1
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hCastNNeZero) hD this.symm
  have rescaleUnit : ∀ f w, aeval t (b f w) / aeval t D = ((eval x₀ (hom k (b f w)) : ℤ) : ℚ) / (eval x₀ (hom k D) : ℤ) :=
    fun f w => by rw [(val hDBound7).1, (val (hbStep f w)).1, mul_div_mul_left _ _ (pow_ne_zero _ hCastNNeZero)]
  choose d y d0 hy ld ly hd using fun f => hC ζ (fun w => aeval t (b f w) / aeval t D) ((c * k * k + 2) * J)
    (fun w => by rw [rescaleUnit]; exact logHeight_div_le D_one_pos (val (hbStep f w)).2 (val hDBound7).2) (by positivity)
  have hDataZ : ∀ f w, eval x₀ (hom k D) * y f w = eval x₀ (hom k (b f w)) * d f := fun f w => by
    have h0 : ((eval x₀ (hom k D) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 D_one_pos
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, Int.cast_mul, hy, rescaleUnit]
    field_simp
  have stageCost : ∀ f, x (.inr (bi f)) ≠ 0 := fun f h => by
    have := hx (.inr (bi f))
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero hCastNNeZero (hbIntegrable f) this.symm
  obtain ⟨u, A, B, lam, mu, hu, wittAdditionPullback, auxiliary_structure_of_components⟩ := hP φ cls (fun f => x (.inr (bi (some f))) * d none ^ (n * k))
    (fun f => d (some f) ^ (n * k)) (x (.inr (bi none))) (stageCost none)
    (fun f => ⟨mul_ne_zero (stageCost _) (pow_ne_zero _ (d0 _).ne'), pow_ne_zero _ (d0 _).ne'⟩)
    fun q h => hd _ q q.2 (hint q) ((Nat.prime_iff_prime_int.1 q.2).dvd_of_dvd_pow h)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Fintype.card ζ * (c * k * k + 2) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  simp only [← mul_assoc (Fintype.card ζ : ℝ), ← hs] at ld ly
  rw [← hs] at n1
  have a0 : (0 : ℝ) ≤ n * k := by positivity
  have hundred_le_lam := mul_le_mul_of_nonneg_right n1 hJ8.le
  have p1 : 0 ≤ c * (k * J) := by positivity
  have p2 : 0 ≤ s * J := by positivity
  have hStep16 : 0 ≤ n * k * (s * J) := by positivity
  have pow_le_tower_succ : ∀ f, integerLogHeight (d f ^ (n * k)) ≤ n * k * (s * J) := fun f =>
    (height_pow_le2 _ _).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (ld f) a0)
  have la : ∀ f, integerLogHeight (x (.inr (bi (some f))) * d none ^ (n * k)) ≤ hkMAux * J := fun f => by
    linarith [logHeight_mul_le2 (x (.inr (bi (some f)))) (d none ^ (n * k)), lx (.inr (bi (some f))), pow_le_tower_succ none]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = integerLogHeight (d none) / J + 1 / Q := ⟨_, rfl⟩
  have htLeJ : t₀ * J = integerLogHeight (d none) + J / Q := by rw [ht₀]; field_simp
  have t0 : 0 ≤ t₀ := by have := integerLogHeight_nonneg (d none); rw [ht₀]; positivity
  have hLeJ3 : J / Q ≤ J := div_le_self hJ8.le hOneLeQ
  have hJDivNonneg2 : 0 ≤ J / Q := by positivity
  have hPowLe10 : t₀ ≤ hkMAux := le_of_mul_le_mul_right (by linarith [ld none]) hJ8
  have hyNoneHeight : ∀ w, integerLogHeight (y none w) ≤ t₀ * J := fun w => by
    have h1 : Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J / Q :=
      (le_div_iff₀' (by linarith)).2 (hinf w)
    have h2 : (y none w : ℝ) = d none * ((aeval t (b none w) / aeval t D : ℚ) : ℝ) := by exact_mod_cast hy none w
    have h3 : integerLogHeight (y none w) ≤ integerLogHeight (d none) + Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) := by
      rw [integerLogHeight, integerLogHeight, ← Real.log_mul (by positivity) (by positivity), h2, abs_mul]
      exact Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
        (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)))
    linarith
  have km : ∀ {v : ℤ}, integerLogHeight v ≤ hkMAux * J → integerLogHeight v ≤ hkMAux * J ∧ (0 : ℝ) ≤ hkMAux ∧ (hkMAux : ℝ) ≤ hkMAux :=
    fun h => ⟨h, Nat.cast_nonneg _, le_rfl⟩
  obtain ⟨z, hOneLeZ2, topGram, three_term_ratio_bound, derivativeFourthPowerValue, hZAux3⟩ : ∃ z : GridBoundary σ ν φ → ℤ, z ∘ .inl = x₀ ∧ (∀ f, z (.inr (.inl f)) = d f) ∧
      (∀ f, z (.inr (.inr (f, 0))) = u f) ∧ (∀ f, z (.inr (.inr (f, 1))) = B f) ∧ ∀ f, z (.inr (.inr (f, 2))) = lam f :=
    ⟨Sum.elim x₀ (Sum.elim d fun q => ![u q.1, B q.1, lam q.1] q.2), rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  have z0 : ∀ o, z (.inl o) = x₀ o := congrFun hOneLeZ2
  have em : ∀ T, eval z (degree_le_of_bounded_shear σ ν T) = N * (∏ f, d f) * ∏ f ∈ T, u f := fun T => by
    simp only [degree_le_of_bounded_shear, map_mul, map_prod, eval_X, z0, topGram, three_term_ratio_bound, hxNone]
  have en : ∀ f, eval z (o097893 bi σ f) = x (.inr (bi f)) := fun f => by rw [o097893, eval_X, z0, hxSome]
  have hDEq2 : eval z (gadgetDenominator k D bi) = eval x₀ (hom k D) * (x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f)) := by
    rw [gadgetDenominator, map_mul, map_mul, eval_rename, hOneLeZ2, en, em]
  obtain ⟨hLiftData2, hLiftResult⟩ := degreeOne_polynomialBounds hS (a := n * k) (k' := hkMAux) bi hLambdaBounds (by omega) (hLift4 hDBound7 (by omega))
    fun f w => hLift4 (hbStep f w) (by omega)
  obtain ⟨H, H0, hBasis2, diagonalEqualizer, hVanish13⟩ := hM J (Sum.elim z (Sum.elim (fun q => y q.1 q.2) fun q => ![A q.1, mu q.1] q.2))
    (gadgetDenominator k D bi) (gadgetRelation k (n * k) D b bi) (fun s => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0)))
    (Sum.elim (Sum.elim (fun _ => hkMAux) (Sum.elim (fun f => f.elim t₀ fun _ => hkMAux) fun _ => hkMAux))
      (Sum.elim (fun q => q.1.elim t₀ fun _ => hkMAux) fun _ => hkMAux)) (t₀ * (n * k : ℕ)) M (jacobian_val_le_of_perm_bound _ (by omega))
    (Sum.inl_injective.comp (Option.map_injective Sum.inl_injective))
    (by
      rintro ((o | (_ | f) | ⟨f, i⟩) | ⟨_ | f, w⟩ | ⟨f, i⟩)
      · exact km (v := z (.inl o)) (by rw [z0]; linarith [hxHeight o])
      · exact ⟨show integerLogHeight (z (.inr (.inl none))) ≤ t₀ * J by rw [topGram]; linarith, t0, hPowLe10⟩
      · exact km (v := z (.inr (.inl (some f)))) (by rw [topGram]; linarith [ld (some f)])
      · obtain ⟨-, -, -, h1, -, h2, h3, -⟩ := hu f
        refine km (v := z (.inr (.inr (f, i)))) ?_
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        · exact three_term_ratio_bound f ▸ h1.trans (la f)
        · rw [derivativeFourthPowerValue]
          linarith [lx (.inr (bi none))]
        · exact hZAux3 f ▸ h3.trans (la f)
      · exact ⟨hyNoneHeight w, t0, hPowLe10⟩
      · exact km (v := y (some f) w) (by linarith [ly (some f) w])
      · obtain ⟨-, -, -, -, h1, -, -, h2⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact km (v := A f) (h1.trans (la f))
        · exact km (v := mu f) (by linarith [lx (.inr (bi none)), pow_le_tower_succ (some f)]))
    hLiftData2 hLiftResult
    (by
      rw [Sum.elim_comp_inl, hDEq2]
      exact mul_ne_zero D_one_pos (mul_ne_zero (stageCost _) (mul_ne_zero (mul_ne_zero hPos13.ne'
        (Finset.prod_ne_zero_iff.2 fun f _ => (d0 f).ne')) (Finset.prod_ne_zero_iff.2 fun f _ => (hu f).1.ne'))))
    (by
      rw [Sum.elim_comp_inl, hDEq2]
      rintro (⟨f, w⟩ | ⟨f, i⟩)
      · rw [gadgetRelation, map_mul, map_mul, map_mul, eval_rename, hOneLeZ2, en, em, eval_X, topGram]
        show _ * y f w = _
        linear_combination x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f) * hDataZ f w
      · rw [gadgetRelation, map_mul, map_mul, eval_rename, hOneLeZ2, em, ← Finset.mul_prod_erase _ u (Finset.mem_univ f)]
        obtain ⟨-, h1, h2, -⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [if_pos rfl, map_mul, map_mul, map_pow, en, eval_X, eval_X, derivativeFourthPowerValue, topGram]
          show _ * A f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') * h1
        · rw [if_neg (by decide), map_mul, map_sub, map_one, map_mul, map_mul, map_pow, en, eval_X, eval_X, eval_X, hZAux3,
            derivativeFourthPowerValue, topGram]
          show _ * mu f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') *
            x (.inr (bi none)) * h2)
    (fun f => show 0 < z _ from three_term_ratio_bound f ▸ (hu f).1)
    (fun f f' h => show IsCoprime (z _) (z _) from three_term_ratio_bound f ▸ three_term_ratio_bound f' ▸ wittAdditionPullback h) (by positivity)
    (by
      have dq : (d none : ℚ) ≠ 0 := Int.cast_ne_zero.2 (d0 none).ne'
      have relativeDimensionGain : (0 : ℝ) < d none := Int.cast_pos.2 (d0 none)
      have h1 := hR φ cls (fun f => t (.inr (bi (some f)))) ((d none : ℚ) ^ (n * k) / t (.inr (bi none)))
        (fun f => hbIntegrable _) (div_ne_zero (pow_ne_zero _ dq) (hbIntegrable _))
      have h2 : ∀ f, ((x (.inr (bi (some f))) * d none ^ (n * k) : ℤ) : ℚ) / (x (.inr (bi none)) : ℤ) =
          t (.inr (bi (some f))) * ((d none : ℚ) ^ (n * k) / t (.inr (bi none))) := fun f => by
        have := hbIntegrable none
        rw [Int.cast_mul, Int.cast_pow, hx, hx]
        field_simp
      have h3 : Real.log |(((d none : ℚ) ^ (n * k) / t (.inr (bi none)) : ℚ) : ℝ)| =
          n * k * integerLogHeight (d none) - Real.log |(t (.inr (bi none)) : ℝ)| := by
        rw [Real.log_abs, Real.log_abs, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast,
          Real.log_div (pow_pos relativeDimensionGain _).ne' (Rat.cast_ne_zero.2 (hbIntegrable _)), Real.log_pow, height_of_pos (d0 none), Nat.cast_mul]
      simp only [h2] at auxiliary_structure_of_components
      rw [h1, h3] at auxiliary_structure_of_components
      have h4 : (n : ℝ) * k / Q ≤ 1 / (2 * k) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith), hQ]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) specialize2]
      have h5 : 1 / (hkMAux : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (show 2 * k ≤ hkMAux by omega))
      have h6 := mul_le_mul_of_nonneg_right (add_le_add h4 h5) hJ8.le
      have h7 : (1 / (2 * (k : ℝ)) + 1 / (2 * k)) * J = J / k := by field_simp; ring
      have hAuxBound : (t₀ * (n * k : ℕ) + 1 / hkMAux) * J = n * k * integerLogHeight (d none) + ((n : ℝ) * k / Q + 1 / hkMAux) * J := by
        rw [add_mul, mul_right_comm, htLeJ]
        push_cast
        ring
      simp only [Sum.elim_inl, three_term_ratio_bound]
      rw [← Finset.sum_div, le_div_iff₀ hJ8, hAuxBound]
      linarith)
    M0 (growthProp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hJ8.le))
    (fun p _ hp hpM => by
      obtain ⟨Q₀, R, q0, hFirstProduct, hSecondProduct⟩ := hpr p (by omega) hpM
      obtain ⟨P, h1, h2⟩ := hI p D b bi Q₀ R hDBound7.1 (fun f w => (hbStep f w).1) q0 hFirstProduct hSecondProduct
      exact ⟨P, h2 _ t₀ rfl fun _ => rfl, liftCondition_mono h1 (by omega)⟩)
  refine (hH σ κ).2 H _ _ m J hJ8.le H0 hBasis2 diagonalEqualizer ?_ (fun l => ?_) hVanish13
  · show z (.inl none) ≠ 0
    rw [z0, hxNone]
    exact hPos13.ne'
  · show (z (.inl (some (.inl l))) : ℚ) = z (.inl none) * _
    rw [z0, z0, hxNone, hxSome, hx]

end ArithmeticCore.UniformSelection.HasSmallRelation3
