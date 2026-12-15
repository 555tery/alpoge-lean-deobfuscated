/- Reading edition
Counts points satisfying signed Frobenius conditions by summing over prime-field
x-coordinates and pairing fixed and negated y-coordinate fibers.
-/

module
public import P.Consequences.F.FormalWeierstrassLogsAndFrobeniusCriteria

public section

namespace ArithmeticResults

open WeierstrassCurve Polynomial

section HelperLemmas

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

private lemma exists_zmod_of_frobenius_fixed {y : K} (hy : y ^ p = y) :
    ∃ y₀ : ZMod p, algebraMap (ZMod p) K y₀ = y := by
  classical
  by_contra hNonzero
  simp only [not_exists] at hNonzero
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hfNeZero2 : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp
  have hRoot5 : ∀ z : K, z ^ p = z → z ∈ (X ^ p - X : K[X]).roots.toFinset := fun z hz => by
    rw [Multiset.mem_toFinset, mem_roots hfNeZero2]
    simp [hz]
  have hsub : insert y (Finset.univ.image (algebraMap (ZMod p) K)) ⊆
      (X ^ p - X : K[X]).roots.toFinset := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_image] at hz
    rcases hz with rfl | ⟨z₀, -, rfl⟩
    · exact hRoot5 _ hy
    · exact hRoot5 _ (by rw [← map_pow, ZMod.pow_card])
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hNonzero),
    Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective, Finset.card_univ,
    ZMod.card] at hcard
  have h1 := (Multiset.toFinset_card_le (X ^ p - X : K[X]).roots).trans (card_roots' _)
  have h2 : (X ^ p - X : K[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K hp
  omega

private lemma quadratic_roots_eq_or_neg_sub [IsAlgClosed K] (b c : K) :
    ∃ y₁ : K, ∀ y, y ^ 2 + b * y = c ↔ y = y₁ ∨ y = -b - y₁ := by
  obtain ⟨y₁, h⟩ := IsAlgClosed.exists_root (C 1 * X ^ 2 + C b * X + C (-c)) (by
    rw [degree_quadratic one_ne_zero]; decide)
  have h' : y₁ ^ 2 + b * y₁ = c := by
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h
    linear_combination h
  refine ⟨y₁, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · have : (y - y₁) * (y - (-b - y₁)) = 0 := by linear_combination hy - h'
    rcases mul_eq_zero.1 this with h | h
    · left; linear_combination h
    · right; linear_combination h
  · rintro (rfl | rfl) <;> linear_combination h'

private lemma finite_affine_y_fiber_with_predicate [IsAlgClosed K] (E : WeierstrassCurve K) (x : K) (P : K → Prop) :
    Finite {y // E.toAffine.Equation x y ∧ P y} := by
  classical
  obtain ⟨y₁, hy⟩ :=
    quadratic_roots_eq_or_neg_sub (E.a₁ * x + E.a₃) (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
  refine Set.Finite.to_subtype (s := {y | E.toAffine.Equation x y ∧ P y})
    ((Finset.finite_toSet {y₁, -(E.a₁ * x + E.a₃) - y₁}).subset fun y h => ?_)
  have h2 := (Affine.equation_iff x y).1 h.1
  have := (hy y).1 (by linear_combination h2)
  simpa using this

private lemma nat_card_subtype_eq_filter_card {α : Type} [DecidableEq α] (S : Finset α)
    (P : α → Prop) [DecidablePred P] (h : ∀ a, P a → a ∈ S) :
    Nat.card {a // P a} = (S.filter P).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by
    simp only [Finset.mem_filter]
    exact ⟨fun ha => ⟨h a ha, ha⟩, And.right⟩)

private lemma fixed_and_negated_fiber_card_sum [IsAlgClosed K] (W₀ : WeierstrassCurve (ZMod p))
    (φ : K →ₐ[ZMod p] K) (x₀ : ZMod p) :
    Nat.card {y // (W₀.baseChange K).toAffine.Equation (algebraMap (ZMod p) K x₀) y ∧
        φ y = y} +
      Nat.card {y // (W₀.baseChange K).toAffine.Equation (algebraMap (ZMod p) K x₀) y ∧
        φ y = (W₀.baseChange K).toAffine.negY (algebraMap (ZMod p) K x₀) y} = 2 := by
  classical
  set x := algebraMap (ZMod p) K x₀ with hx
  set E := W₀.baseChange K with hE
  set b := E.a₁ * x + E.a₃ with hb
  set c := x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ with hc
  have heq : ∀ y, E.toAffine.Equation x y ↔ y ^ 2 + b * y = c := fun y => by
    rw [Affine.equation_iff]
    constructor <;> intro h <;> linear_combination h
  have hneg : ∀ y, E.toAffine.negY x y = -b - y := fun y => by
    simp only [Affine.negY, hb]; ring
  have hPhiBasis : φ b = b := by simp [hb, hE, hx, WeierstrassCurve.baseChange]
  have hφc : φ c = c := by simp [hc, hE, hx, WeierstrassCurve.baseChange]
  obtain ⟨y₁, hy⟩ := quadratic_roots_eq_or_neg_sub b c
  have hy₁ : y₁ ^ 2 + b * y₁ = c := (hy y₁).2 (Or.inl rfl)
  have hRootCases : φ y₁ = y₁ ∨ φ y₁ = -b - y₁ := by
    refine (hy _).1 ?_
    have := congrArg φ hy₁
    simpa [map_add, map_mul, map_pow, hPhiBasis, hφc] using this
  have hMapNeg2 : φ (-b - y₁) = -b - φ y₁ := by simp [map_sub, map_neg, hPhiBasis]
  have hmem : ∀ y, E.toAffine.Equation x y → y ∈ ({y₁, -b - y₁} : Finset K) :=
      fun y h => by simpa using (hy y).1 ((heq y).1 h)
  rw [nat_card_subtype_eq_filter_card {y₁, -b - y₁} _ fun y h => hmem y h.1,
    nat_card_subtype_eq_filter_card {y₁, -b - y₁} _ fun y h => hmem y h.1]
  simp only [hneg]
  have hf : ∀ y ∈ ({y₁, -b - y₁} : Finset K), E.toAffine.Equation x y := fun y h => by
    rw [heq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact (hy y).2 h
  rw [Finset.filter_congr (p := fun y => E.toAffine.Equation x y ∧ φ y = y)
      (q := fun y => φ y = y) fun y h => ⟨And.right, fun h' => ⟨hf y h, h'⟩⟩,
    Finset.filter_congr (p := fun y => E.toAffine.Equation x y ∧ φ y = -b - y)
      (q := fun y => φ y = -b - y) fun y h => ⟨And.right, fun h' => ⟨hf y h, h'⟩⟩,
    Finset.card_filter, Finset.card_filter]
  by_cases hNonzero : y₁ = -b - y₁
  · have h1 : φ y₁ = y₁ := hRootCases.elim id fun h => h.trans hNonzero.symm
    rw [← hNonzero, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton,
      Finset.sum_singleton]
    simp [h1, hNonzero.symm]
  · rw [Finset.sum_pair hNonzero, Finset.sum_pair hNonzero, hMapNeg2]
    rcases hRootCases with h | h <;> rw [h] <;> simp [hNonzero, Ne.symm hNonzero]

private lemma frobenius_point_card_eq_fiber_sum [IsAlgClosed K] (W₀ : WeierstrassCurve (ZMod p)) (hΔ : W₀.Δ ≠ 0)
    (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p) (G : K → K → K)
    (Q : (W₀.baseChange K).toAffine.Point → Prop) (h0 : Q 0)
    (hs : ∀ x y h, Q (.some x y h) ↔ φ x = x ∧ φ y = G x y) :
    Nat.card {T // Q T} = ∑ x₀ : ZMod p, Nat.card {y // (W₀.baseChange K).toAffine.Equation
      (algebraMap (ZMod p) K x₀) y ∧ φ y = G (algebraMap (ZMod p) K x₀) y} + 1 := by
  have hDiscriminantNe2 : (W₀.baseChange K).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).2 hΔ
  have hns : ∀ x y, (W₀.baseChange K).toAffine.Equation x y →
      (W₀.baseChange K).toAffine.Nonsingular x y := fun x y h =>
    ((W₀.baseChange K).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hDiscriminantNe2).1 h
  have hinj := (algebraMap (ZMod p) K).injective
  let g : Option (Σ x₀ : ZMod p, {y // (W₀.baseChange K).toAffine.Equation
      (algebraMap (ZMod p) K x₀) y ∧ φ y = G (algebraMap (ZMod p) K x₀) y}) → {T // Q T} :=
    fun o => match o with
      | none => ⟨0, h0⟩
      | some ⟨x₀, y, hy⟩ =>
        ⟨.some _ _ (hns _ _ hy.1), (hs _ _ _).2 ⟨φ.commutes x₀, hy.2⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro (_ | ⟨x₀, y, hy⟩) (_ | ⟨x₁, y', hy'⟩) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (Affine.Point.some_ne_zero _)
      · exact absurd (congrArg Subtype.val h) (Affine.Point.some_ne_zero _)
      · have h' := congrArg Subtype.val h
        simp only [g, Affine.Point.some.injEq] at h'
        obtain ⟨h1, rfl⟩ := h'
        obtain rfl := hinj h1
        rfl
    · rintro ⟨_ | ⟨x, y, h⟩, hq⟩
      · exact ⟨none, rfl⟩
      · obtain ⟨hx, hy⟩ := (hs _ _ _).1 hq
        obtain ⟨x₀, rfl⟩ := exists_zmod_of_frobenius_fixed ((hφ x).symm.trans hx)
        exact ⟨some ⟨x₀, y, h.1, hy⟩, rfl⟩
  have : ∀ x₀ : ZMod p, Finite {y // (W₀.baseChange K).toAffine.Equation
      (algebraMap (ZMod p) K x₀) y ∧ φ y = G (algebraMap (ZMod p) K x₀) y} := fun x₀ =>
    finite_affine_y_fiber_with_predicate _ _ _
  rw [← Nat.card_eq_of_bijective g hg,
    Nat.card_congr (Equiv.optionEquivSumPUnit _ : _ ≃ _ ⊕ Unit), Nat.card_sum, Nat.card_sigma,
    Nat.card_unique]

private lemma fixed_fiber_card_eq_zmod_card (W₀ : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K)
    (hφ : ∀ z, φ z = z ^ p) (x₀ : ZMod p) :
    Nat.card {y // (W₀.baseChange K).toAffine.Equation (algebraMap (ZMod p) K x₀) y ∧
        φ y = y} = Nat.card {y₀ : ZMod p // W₀.toAffine.Equation x₀ y₀} := by
  have hinj := (algebraMap (ZMod p) K).injective
  symm
  refine Nat.card_eq_of_bijective (fun y₀ => ⟨algebraMap (ZMod p) K y₀.1,
    (W₀.toAffine.map_equation hinj _ _).2 y₀.2, φ.commutes _⟩) ⟨?_, ?_⟩
  · rintro ⟨a, _⟩ ⟨b, _⟩ h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  · rintro ⟨y, hy, hfix⟩
    obtain ⟨y₀, rfl⟩ := exists_zmod_of_frobenius_fixed ((hφ y).symm.trans hfix)
    exact ⟨⟨y₀, (W₀.toAffine.map_equation hinj _ _).1 hy⟩, rfl⟩

end HelperLemmas

open scoped Classical in
theorem signed_frobenius_kernel_card : SignedFrobeniusKernelCard := by
  intro W p _ hp K _ _ _ φ hφ s
  rw [primeTrace]
  set W₀ := W.map (Int.castRingHom (ZMod p)) with hWZero
  have hΔ : W₀.Δ ≠ 0 := by
    rw [hWZero, map_Δ, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hp
  have hN : (Nat.card {z : ZMod p × ZMod p // W₀.toAffine.Equation z.1 z.2} : ℤ) =
      ∑ x₀ : ZMod p, (Nat.card {y₀ : ZMod p // W₀.toAffine.Equation x₀ y₀} : ℤ) := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun a b => W₀.toAffine.Equation a b),
      Nat.card_sigma]
    push_cast
    rfl
  rw [hN]
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [frobenius_point_card_eq_fiber_sum W₀ hΔ φ hφ (fun x y => (W₀.baseChange K).toAffine.negY x y) _
      (by simp [frobeniusQuadraticAction]) fun x y h => by
        simp only [frobeniusQuadraticAction, Units.val_one, one_zsmul, zero_zsmul, add_zero]
        rw [add_comm, ← eq_neg_iff_add_eq_zero, Affine.Point.map_some,
          Affine.Point.neg_some, Affine.Point.some.injEq]]
    have hFiberSum : ∀ x₀ : ZMod p, (Nat.card {y // (W₀.baseChange K).toAffine.Equation
        (algebraMap (ZMod p) K x₀) y ∧
          φ y = (W₀.baseChange K).toAffine.negY (algebraMap (ZMod p) K x₀) y} : ℤ) =
        2 - Nat.card {y₀ : ZMod p // W₀.toAffine.Equation x₀ y₀} := fun x₀ => by
      have := fixed_and_negated_fiber_card_sum W₀ φ x₀
      rw [fixed_fiber_card_eq_zmod_card W₀ φ hφ] at this
      omega
    push_cast
    simp only [hFiberSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]
    simp
    ring
  · rw [frobenius_point_card_eq_fiber_sum W₀ hΔ φ hφ (fun _ y => y) _ (by simp [frobeniusQuadraticAction])
      fun x y h => by
        simp only [frobeniusQuadraticAction, Units.val_neg, Units.val_one, neg_one_zsmul, one_zsmul,
          zero_zsmul, add_zero, neg_add_eq_zero, Affine.Point.map_some, Affine.Point.some.injEq]
        exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩]
    simp only [fixed_fiber_card_eq_zmod_card _ φ hφ]
    push_cast
    simp
    ring

end ArithmeticResults
