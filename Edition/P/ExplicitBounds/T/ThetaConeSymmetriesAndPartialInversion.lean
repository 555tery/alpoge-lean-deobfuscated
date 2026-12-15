/- Reading edition
Bounds the finite family of monomial theta cone symmetries and decomposes the theta series
along one coordinate to derive a partial inversion formula.
-/

import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import P.ExplicitBounds.T.ThetaTranslateNormComparison
import P.ExplicitBounds.T.ThetaConeRelationsAndCompactness

section
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
variable {M M' : End ℂ (BoundedCoordinatePair (Fin g) r → ℂ)}

theorem IsThetaConeSymmetry.one2 : IsThetaConeSymmetry (1 : End ℂ (BoundedCoordinatePair (Fin g) r → ℂ)) :=
  ⟨⟨1, fun _ => 1, fun _ => one_pow _, fun _ _ h => h, fun _ _ => (one_mul _).symm⟩, fun _ h => h⟩

theorem IsThetaConeSymmetry.mul (h : IsThetaConeSymmetry M) (h' : IsThetaConeSymmetry M') :
    IsThetaConeSymmetry (M * M') := by
  obtain ⟨⟨π, ε, a, b, c⟩, d⟩ := h
  obtain ⟨⟨π', ε', a', b', c'⟩, d'⟩ := h'
  refine ⟨⟨π.trans π', fun x => ε x * ε' (π x), fun x => by rw [mul_pow, a, a', one_mul],
    fun x y k => b' _ _ (b _ _ k), fun y x => ?_⟩, fun y k => d _ (d' _ k)⟩
  rw [End.mul_apply, c, c', mul_assoc, Equiv.trans_apply]

theorem IsThetaConeSymmetry.norm_map3 (z : r ≠ 0) (h : IsThetaConeSymmetry M) (y) : ‖M y‖ = ‖y‖ := by
  obtain ⟨⟨π, ε, a, -, c⟩, -⟩ := h
  have k : ∀ b, ‖M y b‖ = ‖y (π b)‖ := fun b => by
    rw [c, norm_mul, Complex.norm_eq_one_of_pow_eq_one (a b) (by positivity), one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
  · rw [k]; exact norm_le_pi_norm y _
  · rw [← π.apply_symm_apply b, ← k]; exact norm_le_pi_norm _ _

theorem IsThetaConeSymmetry.support_of_symmetry_support (h : IsThetaConeSymmetry M) {y}
    (k : MeetsEveryFourTorsionCoset (M y · ≠ 0)) : MeetsEveryFourTorsionCoset (y · ≠ 0) := by
  obtain ⟨⟨π, ε, -, a, c⟩, -⟩ := h
  intro b
  obtain ⟨b', h1, h2⟩ := k (π.symm b)
  refine ⟨π b', by simpa only [Equiv.apply_symm_apply] using a _ _ h1, ?_⟩
  rw [c] at h2
  exact right_ne_zero_of_mul h2

theorem finite_theta_symmetries_card_le (z : r ≠ 0) :
    {M : End ℂ (BoundedCoordinatePair (Fin g) r → ℂ) | IsThetaConeSymmetry M}.Finite ∧
    {M : End ℂ (BoundedCoordinatePair (Fin g) r → ℂ) | IsThetaConeSymmetry M}.ncard ≤
      (r ^ g * r ^ g * (2 * r ^ 2)) ^ (r ^ g * r ^ g) := by
  have n0 : 2 * r ^ 2 ≠ 0 := by positivity
  have : NeZero (2 * r ^ 2) := ⟨n0⟩
  have hζ := Complex.isPrimitiveRoot_exp _ n0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * r ^ 2 : ℕ))
  let F : (BoundedCoordinatePair (Fin g) r → BoundedCoordinatePair (Fin g) r × Fin (2 * r ^ 2)) →
    End ℂ (BoundedCoordinatePair (Fin g) r → ℂ) := fun p =>
    LinearMap.pi fun b => ζ ^ ((p b).2 : ℕ) • LinearMap.proj (p b).1
  have s : {M : End ℂ (BoundedCoordinatePair (Fin g) r → ℂ) | IsThetaConeSymmetry M} ⊆ F '' Set.univ := by
    rintro M ⟨⟨π, ε, a, -, c⟩, -⟩
    choose i h1 h2 using fun b => hζ.eq_pow_of_pow_eq_one (a b)
    refine ⟨fun b => (π b, ⟨i b, h1 b⟩), trivial, LinearMap.ext fun y => funext fun b => ?_⟩
    simp [F, c, h2]
  refine ⟨(Set.finite_univ.image F).subset s, (Set.ncard_le_ncard s (Set.finite_univ.image F)).trans
    ((Set.ncard_image_le Set.finite_univ).trans_eq ?_)⟩
  simp [Set.ncard_univ]

theorem IsThetaConeSymmetry.exists_left_inverse (z : r ≠ 0) (h : IsThetaConeSymmetry M) :
    ∃ M', IsThetaConeSymmetry M' ∧ M' * M = 1 := by
  have p : ∀ n : ℕ, IsThetaConeSymmetry (M ^ n) := fun n => by
    induction n with
    | zero => exact pow_zero M ▸ IsThetaConeSymmetry.one2
    | succ n k => exact pow_succ M n ▸ k.mul h
  obtain ⟨i, j, e, k⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => M ^ n)
    p (finite_theta_symmetries_card_le z).1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt e
  refine ⟨M ^ t, p t, LinearMap.ext fun y => ?_⟩
  have e1 : (M ^ i) ((M ^ t * M) y - y) = 0 := by
    rw [map_sub, ← End.mul_apply, ← pow_succ, ← pow_add, ← add_assoc, ← k, sub_self]
  have e2 := (p i).norm_map3 z ((M ^ t * M) y - y)
  rw [e1, norm_zero] at e2
  exact sub_eq_zero.1 (norm_eq_zero.1 e2.symm)

theorem bounded_eq_of_sub_mem_lattice (z : r ≠ 0) {b b' : BoundedCoordinatePair (Fin g) r}
    (h : boundedToRationalPair b' - boundedToRationalPair b ∈ integerLattice2 (Fin g)) : b = b' := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_exists_int_pair.1 h
  have hDivNe : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  have key : ∀ (x y : Fin r) (m : ℤ), (y : ℚ) / r - (x : ℚ) / r = m → x = y := fun x y m e => by
    have e1 : ((y : ℕ) : ℤ) - (x : ℕ) = r * m := by
      have : ((y : ℕ) : ℚ) - (x : ℕ) = r * m := by rw [← e]; field_simp
      exact_mod_cast this
    have a := x.2
    have b := y.2
    have : m = 0 := by
      rcases lt_trichotomy m 0 with k | k | k
      · nlinarith
      · exact k
      · nlinarith
    rw [this] at e1
    exact Fin.ext (by omega)
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (congrFun (congrArg Prod.snd hl) i))

theorem level_smul_bounded_mem_lattice (b : BoundedCoordinatePair (Fin g) r) (z : r ≠ 0) :
    r • boundedToRationalPair b ∈ integerLattice2 (Fin g) := by
  have hDivNe : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine mem_lattice_iff_exists_int_pair.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [intPairToRat3, boundedToRationalPair] <;> field_simp

theorem phase_pow_eq_one_of_integral_multiple (q : ℚ) (m : ℕ) (k : ℤ) (h : m * q = k) :
    expPiI q ^ (2 * m) = 1 := by
  rw [← exp_pi_i_two_mul_int k, expPiI, expPiI, ← Complex.exp_nat_mul]
  congr 1
  have : (k : ℂ) = m * q := by exact_mod_cast h.symm
  rw [this]; push_cast; ring

theorem exists_symmetry_of_theta_transform (d : 2 ∣ r) (z : r ≠ 0) (T : RationalCoordinatePair (Fin g) →
    RationalCoordinatePair (Fin g)) (φ : RationalCoordinatePair (Fin g) → ℚ)
    (h₁ : ∀ a a' (m : ℕ), m • (a' - a) ∈ integerLattice2 _ ↔ m • (T a' - T a) ∈ integerLattice2 _)
      (h₂ : 2 • T 0 ∈ integerLattice2 _)
    (h₃ : ∀ a, r • a ∈ integerLattice2 _ → ∃ k : ℤ, r ^ 2 * φ a = k)
    (h₄ : ∀ Ω, IsPeriodMatrix Ω → ∃ (Ω' : _) (c : ℂ), IsPeriodMatrix Ω' ∧ c ≠ 0 ∧ ∀ a,
      theta7 Ω' (rationalToRealPair a) = c * expPiI (φ a) * theta7 Ω (rationalToRealPair (T a))) :
    ∃ M : End ℂ (BoundedCoordinatePair (Fin g) r → ℂ), IsThetaConeSymmetry M ∧ ∀ Ω Ω' (c : ℂ),
      IsPeriodMatrix Ω →
      (∀ a, theta7 Ω' (rationalToRealPair a) = c * expPiI (φ a) * theta7 Ω (rationalToRealPair (T a))) →
        thetaValueVector r Ω' = c • M (thetaValueVector r Ω) := by
  have t : ∀ b : BoundedCoordinatePair (Fin g) r, r • T (boundedToRationalPair b) ∈ integerLattice2 (Fin g) :=
    fun b => by
    have e1 := (h₁ 0 (boundedToRationalPair b) r).1 (by
      rw [sub_zero]; exact level_smul_bounded_mem_lattice b z)
    obtain ⟨s, hs⟩ := d
    have e2 : r • T 0 ∈ integerLattice2 (Fin g) := by
      rw [hs, mul_comm, mul_smul]; exact nsmul_mem h₂ _
    simpa only [smul_sub, sub_add_cancel] using add_mem e1 e2
  choose π l hl using fun b => exists_torsion_rep_add_lattice z (t b)
  have k : ∀ b b' (m : ℕ), m • (boundedToRationalPair b' - boundedToRationalPair b) ∈ integerLattice2 _ ↔
    m • (boundedToRationalPair (π b') - boundedToRationalPair (π b)) ∈ integerLattice2 _ :=
    fun b b' m => by
      rw [h₁, hl, hl, add_sub_add_comm, smul_add]
      exact add_mem_cancel_right (nsmul_mem (sub_mem (mem_lattice_iff_exists_int_pair.2 ⟨_,
        rfl⟩) (mem_lattice_iff_exists_int_pair.2 ⟨_, rfl⟩)) _)
  have inj : Function.Injective π := fun b b' e => bounded_eq_of_sub_mem_lattice z (by
    simpa only [one_smul] using (k b b' 1).2 (by rw [e, sub_self, smul_zero]; exact zero_mem _))
  let ψ : BoundedCoordinatePair (Fin g) r → ℚ := fun b =>
    φ (boundedToRationalPair b) + (((l b).1 ⬝ᵥ (l b).2 : ℤ) - rationalSymplecticPairing (intPairToRat3 (l b))
      (boundedToRationalPair (π b)))
  let M : End ℂ (BoundedCoordinatePair (Fin g) r → ℂ) :=
    LinearMap.pi fun b => expPiI (ψ b) • LinearMap.proj (π b)
  have e : ∀ Ω Ω' (c : ℂ), IsPeriodMatrix Ω →
    (∀ a, theta7 Ω' (rationalToRealPair a) = c * expPiI (φ a) * theta7 Ω (rationalToRealPair (T a))) →
      thetaValueVector r Ω' = c • M (thetaValueVector r Ω) := fun Ω Ω' c s h => funext fun b => by
    have : M (thetaValueVector r Ω) b = expPiI (ψ b) * thetaValueVector r Ω (π b) := rfl
    rw [Pi.smul_apply, this, thetaValueVector, thetaValueVector, h, hl, real_pair_cast_add,
      real_cast_int_pair_to_rat, theta_add_lattice2 s, ← real_cast_int_pair_to_rat, real_symplectic_cast_rat]
    simp only [ψ, smul_eq_mul]
    rw [Rat.cast_add, exp_pi_i_add]
    push_cast
    ring
  refine ⟨M, ⟨⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), fun b => expPiI (ψ b),
    fun b => ?_, fun b b' h => (k b b' 4).1 h, fun y b => rfl⟩, ?_⟩, e⟩
  · obtain ⟨u, hu⟩ := h₃ _ (level_smul_bounded_mem_lattice b z)
    obtain ⟨v, hWitness⟩ :=
      mem_lattice_iff_exists_int_pair.1 (level_smul_bounded_mem_lattice (π b) z)
    have : r * rationalSymplecticPairing (intPairToRat3 (l b)) (boundedToRationalPair (π b)) =
      ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1 : ℤ) := by
      have : r * rationalSymplecticPairing (intPairToRat3 (l b)) (boundedToRationalPair (π b)) = rationalSymplecticPairing
        (intPairToRat3 (l b)) (r • boundedToRationalPair (π b)) := by
        rw [rationalSymplecticPairing, rationalSymplecticPairing, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
          dotProduct_smul, nsmul_eq_mul,
          nsmul_eq_mul, mul_sub]
      rw [this, hWitness]
      simp [rationalSymplecticPairing, intPairToRat3, dotProduct]
    refine phase_pow_eq_one_of_integral_multiple _ _ (u + r ^ 2 * ((l b).1 ⬝ᵥ (l b).2) - r *
      ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1)) ?_
    simp only [ψ]
    rw [Int.cast_sub, Int.cast_mul (r : ℤ), ← this, Int.cast_add, ← hu, Int.cast_mul]
    generalize (((l b).1 ⬝ᵥ (l b).2 : ℤ) : ℚ) = w
    push_cast
    ring
  · rintro _ ⟨Ω, c, s, c0, rfl⟩
    obtain ⟨Ω', c', s', c1, h⟩ := h₄ Ω s
    refine ⟨Ω', c * c'⁻¹, s', mul_ne_zero c0 (inv_ne_zero c1), ?_⟩
    rw [e Ω Ω' c' s h, map_smul, smul_smul, inv_mul_cancel_right₀ c1]

end ArithBounds.CoordinateBoundParameters.oddChar.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem summable_theta_series (h : IsPeriodMatrix Ω) (z : Fin g → ℂ) :
    Summable fun l : Fin g → ℤ =>
      expPiI ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)) := by
  obtain ⟨c, c₀, hc⟩ := exists_pos_def_l1_lower_bound h.2
  exact Summable.of_norm_bounded (summable_exp_neg_lattice_l1.mul_left _) fun l =>
    theta_term_norm_le_exp_decay (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by
      rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := z)
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l

def splitIntegerCoordinate2 (i : Fin g) : {m : Fin g → ℤ // m i = 0} × ℤ ≃ (Fin g → ℤ) where
  toFun p := p.1.1 + Pi.single i p.2
  invFun l := (⟨l - Pi.single i (l i), by simp⟩, l i)
  left_inv p := by ext <;> simp [p.1.2]
  right_inv l := by simp

theorem dot_mul_vec_single_of_symmetric (h : Ω.IsSymm) (i : Fin g) (x : Fin g → ℂ) :
    x ⬝ᵥ Ω *ᵥ Pi.single i 1 = (Ω *ᵥ x) i := by
  rw [dot_product_mul_vec_comm_of_symm h, single_one_dotProduct]

theorem theta_series_eq_sum_jacobi_theta (h : IsPeriodMatrix Ω) (z : Fin g → ℂ) (i : Fin g) :
    thetaSeries3 Ω z = ∑' m : {m : Fin g → ℤ // m i = 0},
    expPiI ((fun j => (m.1 j : ℂ)) ⬝ᵥ (Ω *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (Ω *ᵥ fun j => (m.1 j : ℂ)) i) (Ω i i) := by
  rw [thetaSeries3, ← (splitIntegerCoordinate2 i).tsum_eq]
  refine ((splitIntegerCoordinate2 i).summable_iff.2 (summable_theta_series h z)).tsum_prod.trans
    (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : (fun j => (splitIntegerCoordinate2 i (m, k) j : ℂ)) = (fun j =>
    (m.1 j : ℂ)) + (k : ℂ) • Pi.single i 1 := by
    ext j
    by_cases e : j = i <;> simp [splitIntegerCoordinate2, e]
  rw [Function.comp_apply, e, jacobiTheta₂_term, expPiI, expPiI, ← Complex.exp_add]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct,
    dot_mul_vec_single_of_symmetric h.1, single_one_dotProduct, smul_eq_mul, two_nsmul, Pi.add_apply,
      Pi.smul_apply]
  simp only [mulVec_single_one, col_apply]
  congr 1
  push_cast
  ring

theorem exists_partial_theta_inversion (s : IsPeriodMatrix Ω) (i : Fin g) :
    ∃ (Ω' : _) (c : ℂ), IsPeriodMatrix Ω' ∧ ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ ∀ a : RealCoordinatePair (Fin g),
    theta7 Ω' a = c * theta7 Ω (Function.update a.1 i (a.2 i),
      Function.update a.2 i (-a.1 i)) := by
  obtain ⟨τ, t⟩ : ∃ τ, τ = Ω i i := ⟨_, rfl⟩
  have τ₁ : 0 < τ.im := t ▸ s.2.diag_pos (i := i)
  have τ₀ : τ ≠ 0 := by
    rintro rfl
    simp at τ₁
  obtain ⟨e, he⟩ : ∃ e : Fin g → ℂ, e = Pi.single i 1 := ⟨_, rfl⟩
  have e₁ : ∀ x, x ⬝ᵥ e = x i := fun x => by rw [he, dotProduct_single_one]
  have e₁' : ∀ x, e ⬝ᵥ x = x i := fun x => by rw [he, single_one_dotProduct]
  have e₂ : ∀ x, x ⬝ᵥ Ω *ᵥ e = (Ω *ᵥ x) i := fun x => by rw [he, dot_mul_vec_single_of_symmetric s.1]
  have e₃ : e i = 1 := by simp [he]
  have e₄ : (Ω *ᵥ e) i = τ := by simp [he, t]
  obtain ⟨W, w⟩ :
    ∃ W, W = Ω - τ⁻¹ • vecMulVec (Ω *ᵥ e - e) (Ω *ᵥ e - e) - (2 : ℂ) • vecMulVec e e := ⟨_, rfl⟩
  have w₁ : ∀ x, W *ᵥ x = Ω *ᵥ x - (((Ω *ᵥ x) i - x i) / τ) • (Ω *ᵥ e - e) - (2 * x i) • e :=
    fun x => by
    rw [w, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
      dotProduct_comm _ x, dotProduct_sub, e₂, e₁, e₁']
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    ring
  have w₂ : W i i = -1 / τ := by
    simp only [w, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply, e₃, e₄, ← t,
      smul_eq_mul]
    field_simp
    ring
  have y : W.IsSymm := by
    rw [IsSymm, w]
    simp only [transpose_sub, transpose_smul, transpose_vecMulVec, s.1.eq]
  have S : IsPeriodMatrix W := by
    refine ⟨y, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k =>
      congrArg Complex.im (y.apply j k))
      fun x x₀ => ?_⟩
    have q : ∀ (A : Matrix (Fin g) (Fin g) ℂ) x,
      star x ⬝ᵥ A.map Complex.im *ᵥ x = (complexifyVector x ⬝ᵥ A *ᵥ complexifyVector x).im :=
      fun A x => by rw [im_complexify_dot_product, im_mul_vec_complexify, star_trivial]
    obtain ⟨l, hl⟩ : ∃ l, (Ω *ᵥ complexifyVector x) i = x i - l * τ :=
      ⟨(x i - (Ω *ᵥ complexifyVector x) i) / τ, by field_simp; ring⟩
    have c : complexifyVector (x + l.re • Pi.single i 1) = complexifyVector x + (l.re : ℂ) • e := by
      ext j
      by_cases e : j = i <;> simp [complexifyVector, he, e]
    have k : star x ⬝ᵥ W.map Complex.im *ᵥ x = star (x + l.re • Pi.single i 1) ⬝ᵥ Ω.map Complex.im
      *ᵥ
        (x + l.re • Pi.single i 1) + l.im ^ 2 * τ.im := by
      rw [q, q, c, w₁]
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct,
        dotProduct_sub, e₁, e₁', e₂, e₄, hl, smul_eq_mul, show complexifyVector x i = x i from rfl,
          sub_sub_cancel_left, neg_div,
        mul_div_cancel_right₀ _ τ₀, Pi.add_apply, Pi.smul_apply]
      simp
      ring
    rw [k]
    by_cases b : l.im = 0
    · rw [b, sq, mul_zero, zero_mul, add_zero]
      refine s.2.dotProduct_mulVec_pos fun z => x₀ ?_
      rw [z, real_vector_cast_zero, eq_comm, add_eq_zero_iff_eq_neg] at c
      have : l = l.re := Complex.ext rfl (by simpa using b)
      rw [c, ← this, mulVec_neg, mulVec_smul, Pi.neg_apply, Pi.smul_apply, e₄, smul_eq_mul,
        eq_sub_iff_add_eq,
        neg_add_cancel, eq_comm, Complex.ofReal_eq_zero] at hl
      have := congrFun z i
      simp only [Pi.add_apply, hl, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, zero_add,
        Pi.zero_apply] at this
      simpa [this] using z
    · have := s.2.posSemidef.dotProduct_mulVec_nonneg (x + l.re • Pi.single i 1)
      positivity
  have c₀ : (-Complex.I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [τ₀]
  have exceptionRateNNReal : ∀ z, thetaSeries3 W (z - (z i / τ) • (Ω *ᵥ e - e)) =
      (-Complex.I * τ) ^ (1 / 2 : ℂ) * expPiI (z i ^ 2 / τ) * thetaSeries3 Ω z := fun z => by
    rw [theta_series_eq_sum_jacobi_theta S _ i, theta_series_eq_sum_jacobi_theta s _ i, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have m₀ : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
    generalize (fun j => (m.1 j : ℂ)) = m at m₀
    rw [w₂, ← t, jacobiTheta₂_functional_equation _ τ, w₁]
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, e₁, e₂, e₃, e₄, m₀, smul_eq_mul,
      two_nsmul,
      Pi.sub_apply, Pi.smul_apply, expPiI]
    generalize (-Complex.I * τ) ^ (1 / 2 : ℂ) = c at c₀
    have : ∀ a b d j : ℂ, c * a * (b * (1 / c * d * j)) = a * b * d * j :=
      fun _ _ _ _ => by field_simp
    rw [this, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> field_simp <;> ring
  refine ⟨W, _, S, ?_, c₀, fun a => ?_⟩
  · rw [← norm_pow, ← Complex.cpow_nat_mul, ← t]
    simp
  have p₁ : complexifyVector (Function.update a.1 i (a.2 i)) = complexifyVector a.1 +
    (complexifyVector a.2 i - complexifyVector a.1 i) • e := by
    ext j
    by_cases e : j = i <;> simp [complexifyVector, he, e]
  have p₂ : complexifyVector (Function.update a.2 i (-a.1 i)) = complexifyVector a.2 -
    (complexifyVector a.2 i + complexifyVector a.1 i) • e := by
    ext j
    by_cases e : j = i <;> simp [complexifyVector, he, e]
  simp only [theta7, periodMap, p₁, p₂]
  generalize complexifyVector a.1 = p
  generalize complexifyVector a.2 = q
  obtain ⟨z, hz⟩ : ∃ z, z = Ω *ᵥ (p + (q i - p i) • e) + (q - (q i + p i) • e) := ⟨_, rfl⟩
  have z₁ : z i = (Ω *ᵥ p) i - p i + (q i - p i) * τ := by
    simp only [hz, mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, e₃, e₄,
      smul_eq_mul]
    ring
  have z₂ : W *ᵥ p + q = z - (z i / τ) • (Ω *ᵥ e - e) := by
    rw [z₁, add_div, mul_div_cancel_right₀ _ τ₀, w₁, hz, mulVec_add, mulVec_smul]
    module
  rw [← hz, z₂, exceptionRateNNReal, mul_assoc, mul_left_comm, ← mul_assoc (expPiI _), ← exp_pi_i_add]
  congr 3
  simp only [add_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, e₁, e₁', e₂,
    smul_eq_mul, z₁]
  field_simp
  ring

end ArithBounds.CoordinateBoundParameters.oddChar.Cone

end

end
