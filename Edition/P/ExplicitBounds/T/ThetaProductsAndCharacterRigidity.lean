/- Reading edition
Expands balanced products of four theta translates in even-level coordinates and
establishes proportionality of transformed theta values under compatible linear and
character actions.
-/

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import P.ExplicitBounds.T.ThetaTranslationFourierDecomposition

section

open ArithBounds.HolomorphicDivision
namespace ArithBounds.CoordinateBoundParameters

open Complex Matrix Topology

theorem exists_character_of_fourfold_product {E A : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
    [CommGroup A] {S : Set E} (ho : IsOpen S) (hd : Dense S) {h : E → A} {s₀ : E} {c : A}
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y + z + w = s₀ → h x * h y * h z * h w = c) :
    ∃ (χ : E → A) (C : A), (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ w ∈ S, h w = C * χ w := by
  have hSubPreimageOpen : ∀ s : E, IsOpen {z | s - z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d1 : ∀ s : E, Dense {z | s - z ∈ S} := fun s =>
    hd.preimage (Homeomorph.subLeft s).isOpenMap
  have hAddPreimageOpen : ∀ s : E, IsOpen {z | s + z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d2 : ∀ s : E, Dense {z | s + z ∈ S} := fun s =>
    hd.preimage (Homeomorph.addLeft s).isOpenMap
  have e1 : ∀ s : E, ∃ z, z ∈ S ∧ s - z ∈ S := fun s =>
    (hd.inter_of_isOpen_left (d1 s) ho).nonempty
  choose w hw using e1
  let φ : E → A := fun s => h (w s) * h (s - w s)
  have hTripleProductEq : ∀ s z, z ∈ S → s - z ∈ S → h z * h (s - z) * φ (s₀ - s) = c := by
    intro s z a b
    rw [← H z a (s - z) b _ (hw (s₀ - s)).1 _ (hw (s₀ - s)).2 (by abel)]
    simp only [φ, mul_assoc]
  have hPhiAddOnS : ∀ x y, x ∈ S → y ∈ S → φ (x + y) = h x * h y := by
    intro x y a b
    have p := hTripleProductEq (x + y) x a (by simpa using b)
    have q := hTripleProductEq (x + y) _ (hw _).1 (hw _).2
    rw [← q] at p
    have := mul_right_cancel p
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have hPhiMulEq : ∀ s t, φ s * φ t = φ 0 * φ (s + t) := by
    intro s t
    obtain ⟨z, ⟨⟨hSubMemS, hZMemS⟩, hTranslateMemS⟩, hLastTranslateMemS⟩ := (((hd.inter_of_isOpen_left (d1 s) ho).inter_of_isOpen_right
      (d1 0) (hSubPreimageOpen 0)).inter_of_isOpen_right (d2 t) (hAddPreimageOpen t)).nonempty
    have a := hPhiAddOnS _ _ hSubMemS hZMemS
    have b := hPhiAddOnS _ _ hTranslateMemS hLastTranslateMemS
    have c := hPhiAddOnS _ _ hSubMemS hTranslateMemS
    have d := hPhiAddOnS _ _ hZMemS hLastTranslateMemS
    rw [show z + (s - z) = s by abel] at a
    rw [show 0 - z + (t + z) = t by abel] at b
    rw [show z + (0 - z) = 0 by abel] at c
    rw [show s - z + (t + z) = s + t by abel] at d
    rw [a, b, c, d]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨fun s => φ s / φ 0, φ (w 0) / h (w 0), fun x y => ?_, fun x hx => ?_⟩
  · rw [div_mul_div_comm, hPhiMulEq, mul_div_mul_left_eq_div]
  · rw [div_mul_div_comm, hPhiMulEq, hPhiAddOnS _ _ (hw 0).1 hx, mul_comm (φ 0), mul_div_mul_right_eq_div,
      mul_div_cancel_left]

theorem dense_nonzero_of_differentiable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analytic_on_nhd_of_differentiable_on isOpen_univ hf.differentiableOn
  intro z
  by_contra hz
  apply hn
  have : f =ᶠ[𝓝 z] 0 := by
    rw [mem_closure_iff_frequently, Filter.not_frequently] at hz
    filter_upwards [hz] with y hy
    simpa using hy
  funext y
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    this (Set.mem_univ y)

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {m : ℕ}

omit [DecidableEq n] in
theorem real_symplectic_add_left (a b c : RealCoordinatePair n) :
    symplecticPairing3 (a + b) c = symplecticPairing3 a c + symplecticPairing3 b c := by
  simp only [symplecticPairing3, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem real_symplectic_add_right (a b c : RealCoordinatePair n) :
    symplecticPairing3 a (b + c) = symplecticPairing3 a b + symplecticPairing3 a c := by
  simp only [symplecticPairing3, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem real_symplectic_smul_left (r : ℝ) (a b : RealCoordinatePair n) :
    symplecticPairing3 (r • a) b = r * symplecticPairing3 a b := by
  simp only [symplecticPairing3, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem real_symplectic_smul_right (r : ℝ) (a b : RealCoordinatePair n) :
    symplecticPairing3 a (r • b) = r * symplecticPairing3 a b := by
  simp only [symplecticPairing3, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem real_symplectic_skew (a b : RealCoordinatePair n) :
    symplecticPairing3 a b = - symplecticPairing3 b a := by
  simp only [symplecticPairing3]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem real_symplectic_zero_right (a : RealCoordinatePair n) : symplecticPairing3 a 0 = 0 := by simp [symplecticPairing3]

theorem neg_one_zpow_mul_self2 (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem theta_add_integral_pair (h : IsPeriodMatrix Ω) (l : (n → ℤ) × (n →
    ℤ)) (y : RealCoordinatePair n) :
    theta7 Ω (y + integerToRealPair l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * expPiI
      (-(symplecticPairing3 (integerToRealPair l) y : ℝ)) * theta7 Ω y := by
  have := congrFun (h.theta_lattice_translation l) y
  simp only [twisted_translate, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← exp_pi_i_add]
  simp [exp_pi_i_zero]

theorem balanced_theta_product_holomorphic (h : IsPeriodMatrix Ω) {a b c d : RealCoordinatePair n}
    (hs : a + b + c + d = 0) :
    IsThetaForm Ω 1 fun x => theta7 Ω ((1 / 2 : ℝ) • x + a) * theta7 Ω
      ((1 / 2 : ℝ) • x + b) *
      theta7 Ω ((1 / 2 : ℝ) • x + c) * theta7 Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  have := IsThetaForm.abelianProd (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ =>
    h) (l := fun _ => 1)
    (G := fun i => twisted_translate 1 (![a, b, c, d] i) (theta7 Ω)) (fun i =>
      h.theta_is_theta_form.twisted_translate h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, real_symplectic_smul_left,
        real_symplectic_smul_right, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, twisted_translate, LinearMap.smul_apply, LinearMap.id_apply,
    ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : expPiI (symplecticPairing3 a y) * expPiI (symplecticPairing3 b y) * expPiI
    (symplecticPairing3 c y) * expPiI (symplecticPairing3 d y) = 1 := by
    rw [← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_add, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← real_symplectic_add_left, ← real_symplectic_add_left, ← real_symplectic_add_left, hs, real_symplectic_skew,
      real_symplectic_zero_right]
    simp [exp_pi_i_zero]
  linear_combination (-(theta7 Ω (y + a) * theta7 Ω (y + b) * theta7 Ω
    (y + c) * theta7 Ω (y + d))) * e

theorem balanced_theta_product_expansion (h : IsPeriodMatrix Ω) (hm : Even m) (h0 : m ≠ 0)
    {a b c d : RealCoordinatePair n} (hs : a + b + c + d = 0) :
    ∃ e : BoundedCoordinatePair n m → ℂ, ∀ x : RealCoordinatePair n, ∑ i, e i * thetaCoordinates m Ω x i =
      theta7 Ω ((m / 2 : ℝ) • x + a) * theta7 Ω ((m / 2 : ℝ) • x + b) *
      theta7 Ω ((m / 2 : ℝ) • x + c) * theta7 Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ :=
    h.exists_theta_translate_expansion hm h0 (balanced_theta_product_holomorphic h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • integerToRealPair l) =
        (1 / 2 : ℝ) • x + integerToRealPair ((k : ℤ) • l) := by
      ext i <;> simp [integerToRealPair] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • integerToRealPair l = (2 : ℝ) • integerToRealPair ((k : ℤ) • l) := by
      ext i <;> simp [integerToRealPair] <;> ring
    simp only [twisted_translate, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have hDoubleHalfEq : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at hDoubleHalfEq
    subst hDoubleHalfEq
    simp only [add_right_comm y (integerToRealPair l'), theta_add_integral_pair h]
    have s := neg_one_zpow_mul_self2 (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : expPiI ((1 : ℝ) * symplecticPairing3 ((2 : ℝ) • integerToRealPair l') ((2 : ℝ) • y)) * expPiI
      (-(symplecticPairing3 (integerToRealPair l') (y + a) : ℝ)) *
        expPiI (-(symplecticPairing3 (integerToRealPair l') (y + b) : ℝ)) * expPiI
          (-(symplecticPairing3 (integerToRealPair l') (y + c) : ℝ)) *
        expPiI (-(symplecticPairing3 (integerToRealPair l') (y + d) : ℝ)) = 1 := by
      have z : symplecticPairing3 (integerToRealPair l') a + symplecticPairing3
        (integerToRealPair l') b + symplecticPairing3 (integerToRealPair l') c + symplecticPairing3
        (integerToRealPair l') d = 0 := by
        rw [← real_symplectic_add_right, ← real_symplectic_add_right, ← real_symplectic_add_right, hs,
          real_symplectic_zero_right]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_zero]
      congr 1
      simp only [real_symplectic_add_right, real_symplectic_smul_left, real_symplectic_smul_right]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (theta7 Ω (y + a) * theta7 Ω (y + b) * theta7 Ω
      (y + c) * theta7 Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end ArithBounds.CoordinateBoundParameters

end

section

open ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Complex ComplexConjugate NumberField
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : RationalAlgebraicClosure →+* ℂ}

open Matrix in
theorem transformed_theta_proportional {n : Type} [Fintype n] [DecidableEq n]
    {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : RealCoordinatePair n → ℂ} (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (hm : Even m)
      (hF : IsThetaForm Ω 1 F) (hF' : IsThetaForm Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, twisted_translate 1 ((m : ℝ) • integerToRealPair l) F = F) (hl' : ∀ l,
      twisted_translate 1 ((m : ℝ) • integerToRealPair l) F' = F')
    (T : RealCoordinatePair n →ₗ[ℝ] RealCoordinatePair n) (Λ : AddSubgroup (RealCoordinatePair n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (integerToRealPair l) = integerToRealPair (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (integerToRealPair l) = (m : ℝ) • integerToRealPair l' → ∃ l'',
      integerToRealPair l = (m : ℝ) • integerToRealPair l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (expPiI (symplecticPairing3 a b)) = expPiI (symplecticPairing3 (T a) (T b)))
    (h₅ : ∀ l, integerToRealPair l ∈ Λ) (h₆ : ∀ b : BoundedCoordinatePair n m, boundedToRealPair b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (theta7 Ω a) = d * theta7 Ω' (T a) := by
  have k : (Fintype.card (BoundedCoordinatePair n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_torsion_fourier_sum (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := torsion_fourier_sum_eq_smul_theta h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := smul_torsion_point_is_lattice b
  have hu' : (m : ℝ) • T (boundedToRealPair b) = integerToRealPair (u + (2 : ℤ) • U u) := by
    rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := twisted_lattice_sum_eq_smul_theta h' hm hF' hl' hu'
  choose r hr using fun c : BoundedCoordinatePair n m => exists_residue_translation (m := m)
    (integerRepresentatives c + (2 : ℤ) • U (integerRepresentatives c))
  choose w hw using fun c => hr c 0
  simp only [show integerRepresentatives (0 : BoundedCoordinatePair n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (integerRepresentatives c + (-1 : ℤ) • integerRepresentatives c') (w c + (-1 : ℤ) • w c') (by
      rw [lattice_cast_add, lattice_cast_zsmul, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [lattice_cast_add, lattice_cast_zsmul]
      push_cast
      module)
    rw [← Int.cast_natCast, ← lattice_cast_zsmul] at hl
    exact residue_eq_of_lifts_congruent (l := l) (by rw [← lattice_cast_injective hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (theta7 Ω a) = c * c₁ * theta7 Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - boundedToRealPair b))
    have e' := congrFun hc' (T (a - boundedToRealPair b))
    rw [twistedLatticeSum, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => expPiI (-2 * symplecticPairing3 (T (boundedToRealPair b))
        (integerToRealPair (integerRepresentatives c))) • signedLatticeTranslate (integerRepresentatives c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ =>
      (twisted_lattice_summand_periodic hm hl' hu' (integerRepresentatives (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [torsionFourierSum, signedLatticeTranslate, twisted_translate, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (exp_pi_i_ne_zero (symplecticPairing3 (T (boundedToRealPair b))
      (T (a - boundedToRealPair b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (integerRepresentatives l))
    rw [map_neg, map_add, symplectic_neg_left, symplectic_neg_left, symplectic_add_left,
      symplectic_add_left, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), exp_pi_i_int,
      map_zpow₀, map_neg,
      map_one, ← exp_pi_i_int,
        exp_pi_i_eq_of_add_two_int (s := ((integerRepresentatives l + (2 : ℤ) • U (integerRepresentatives l)).1 ⬝ᵥ
        (integerRepresentatives l + (2 : ℤ) • U (integerRepresentatives l)).2 :
          ℤ)) (t := ((integerRepresentatives l).1 ⬝ᵥ (integerRepresentatives l).2 : ℤ))
        ((integerRepresentatives l).1 ⬝ᵥ (U (integerRepresentatives l)).2 + (U (integerRepresentatives l)).1 ⬝ᵥ
          (integerRepresentatives l).2 + 2 * ((U (integerRepresentatives l)).1 ⬝ᵥ (U (integerRepresentatives l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end ArithBounds.CoordinateBoundParameters

end
