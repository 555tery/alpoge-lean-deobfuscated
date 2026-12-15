/- Reading edition
Uses rescaled affine covers and level-nine theta congruences to extend trivial inertia
action from three-power torsion to all prime-to-p torsion when p ≠ 3.
-/

import P.Periods.P.PadicThetaBalanceAndTorsionFixing
import P.Periods.T.ThetaSectionValuesAtRationalPoints

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

variable {K : AlgebraicIntermediateField2} [NumberField K] {A : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem AnalyticUniformization2.CoversSystem.exists_cover_kernel_in_nine_lattice {F : AnalyticUniformization2 A e g} {X : GaloisThetaSystem2 g k _ _}
    (cover : F.CoversSystem X) :
    ∃ Y : GaloisThetaSystem2 g (k * 9) _ _, F.CoversSystem Y ∧ ∀ a, Y.map a = 0 → ∃ l,
      a = (9 : ℝ) • integerToRealPair l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (RealCoordinatePair (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← nsmul_inv_smul2 (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.isPeriodMatrix, mul_ne_zero X.ne_zero (by
    decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h =>
      X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h =>
      ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o =>
        ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1,
          fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by
            simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by
      simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • integerToRealPair l = _
    rw [smul_comm, mul_smul, nsmul_inv_smul2 (by decide)]
  · obtain ⟨P, hP⟩ := X.isPeriodMatrix.exists_period_map_equiv
    change N.mulVec (periodMap X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec
      (periodMap X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

theorem IsPadicMaximizer.norm_level_nine_sub_lt_of_inertia {M : AlgebraicIntermediateField} {ε C Γ} [AddCommGroup C] {X : GaloisThetaSystem2 g (k * 9) C Γ}
    {Y : AlgebraicThetaModel M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : AlgebraicClosureRat →+* PadicAlgCl p} {a₀} (h : IsPadicMaximizer ι Y.θ a₀) (t : p ≠ 3)
      (hPeriod12 : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • integerToRealPair l) {σ : Γ} {γ : RingAut AlgebraicClosureRat}
      (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : IsResiduePowerAction2 ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ}
      (n₀ : n ≠ 0) {a a' : RationalCoordinatePair (Fin g)}
    (ha : X.map (n ^ 2 • rationalToRealPair a) = 0) (move : X.action σ (X.map (rationalToRealPair a)) = X.map
      (rationalToRealPair a')) (b : BoundedCoordinatePair (Fin g) 9) :
    ‖ι (rationalThetaCoordinates 9 ε Y.θ ((16 * n) • a) b - 1 * rationalThetaCoordinates 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι
      (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (exists_nonzero_half_theta_translate Y.thetaRelation 0).elim fun _ => left_ne_zero_of_mul
  have one := oddChar.padic_norm_character_eq_one (ε := ι) (oddChar.quartic_laws_of_complex_realization Y.thetaRelation)
  have eigenvector_eq_zero (m : ℕ) (x : RationalCoordinatePair (Fin g)) : rationalToRealPair (m • x) = m • rationalToRealPair x :=
    map_nsmul (AddMonoidHom.mk' rationalToRealPair real_pair_cast_add) m x
  have k₀ : 0 < 16 * k :=
    Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) :=
    mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : BoundedCoordinatePair (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : boundedToRealPair b' = boundedToRealPair b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [boundedToRealPair, b'] <;> push_cast <;> field_simp
  have tb : X.translatedTheta b' = twisted_translate 1 (rationalToRealPair (boundedToRationalPair b))
    (theta7 X.Ω) := by
    rw [show rationalToRealPair (boundedToRationalPair b) = boundedToRealPair b by
      ext <;> simp [boundedToRealPair, rationalToRealPair, boundedToRationalPair], ← hb]
    refine ite_eq_left fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((integerRepresentatives b).1 ⬝ᵥ l.2 - (integerRepresentatives b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, torsion_point_eq_inv_smul_lattice, symplectic_smul_left,
      symplectic_smul_left, symplectic_smul_right, symplectic_lattice_pair]
    push_cast
    ring
  obtain ⟨κ, hFourier⟩ : ∃ κ, ∀ x, κ * theta7 X.Ω (rationalToRealPair x) = e (Y.θ x / Y.θ a₀) :=
    ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← hPeriod12, Y.thetaRelation.hFourier, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (rationalSymplecticPairing (boundedToRationalPair b) x) * (Y.θ (x + boundedToRationalPair b) / Y.θ a₀)
  have v₁ (x) : κ * X.translatedTheta b' (rationalToRealPair x) = e (v x) := by
    rw [tb, twisted_translate, mul_left_comm, ← real_pair_cast_add, hFourier, symplectic_real_pair_cast,
      map_mul, Y.thetaRelation.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by
      simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + boundedToRationalPair b))
  obtain ⟨G, hG, law⟩ := X.exists_galois_theta_translate σ b'
  have value (m : ℕ) (x x' : RationalCoordinatePair (Fin g)) (m₀ : m ≠ 0)
    (hx : X.map (m ^ 2 • rationalToRealPair x) = 0)
      (u : X.action σ (X.map (rationalToRealPair x)) = X.map (rationalToRealPair x')) :
        (σ.1 κ • G + -κ • X.translatedTheta b') (rationalToRealPair ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, eigenvector_eq_zero _ x, law m _ _ m₀ hx u, ← eigenvector_eq_zero]
    simp [sub_eq_add_neg]
  have add (x y : AlgebraicClosureRat) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ :=
    map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
  let R : Subring ℂ := Subring.map e
    { carrier := {q | ‖ι q‖ ≤ 1}
      mul_mem' := fun u w => by simpa using mul_le_one₀ u (norm_nonneg _) w
      one_mem' := by simp
      add_mem' := fun u w => (add _ _).trans (max_le u w)
      zero_mem' := by simp
      neg_mem' := by simp }
  let P : Submodule R ℂ :=
    { carrier := e '' {q | ‖ι q‖ < 1}
      add_mem' := by
        rintro _ _ ⟨x, u, rfl⟩ ⟨y, w, rfl⟩
        exact ⟨x + y, (add x y).trans_lt (max_lt u w), map_add e x y⟩
      zero_mem' := ⟨0, by simp, map_zero e⟩
      smul_mem' := by
        rintro ⟨_, x, u, rfl⟩ _ ⟨y, w, rfl⟩
        exact ⟨x * y, by
          simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 :=
    padic_norm_nat_eq_one_of_not_dvd2 (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.IsThetaForm3 (σ.1 κ • G + -κ • X.translatedTheta b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.is_lattice_theta_translate_value b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ :=
    theta.toSection2.mem_of_torsion (P := P) (κ := κ) X.isPeriodMatrix (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.thetaRelation.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := exists_rational_pair_of_torsion hx
      exact ⟨_, le x, (hFourier x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := exists_rational_pair_of_torsion hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := mem_lattice_iff_real_int_pair.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [scaledLatticePoint, ← hl, eigenvector_eq_zero, smul_comm, nsmul_inv_smul2 (by decide), ← real_pair_cast_add, hFourier,
        ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ :=
        exists_rational_pair_of_torsion (x := (k * 9) • scaledLatticePoint ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2,
        ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, scaledLatticePoint, smul_inv_smul₀ (by
          positivity), lattice_cast_zsmul, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • rationalToRealPair x) = 0 := by
        rw [hx, smul_comm, scaledLatticePoint, nsmul_inv_smul2 (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by
        rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [eigenvector_eq_zero, hx, scaledLatticePoint, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := rationalToRealPair ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := exists_nsmul_mem_lattice ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by
        rw [Nat.cast_smul_eq_nsmul, ← eigenvector_eq_zero,
          (mem_lattice_iff_real_int_pair.1 hm).choose_spec]⟩)
  rw [value _ a a' (by
    positivity) (GaloisThetaSystem2.map_nsmul_eq_zero_of_dvd ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by
    rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [rationalThetaCoordinates, mul_div_assoc] using this

theorem AnalyticUniformization2.CoversSystem.inertia_fixed_of_three_power_fixed {F : AnalyticUniformization2 A e g} {X : GaloisThetaSystem2 g k _ _}
    (cover : F.CoversSystem X) {p : ℕ}
    [Fact p.Prime] {ι : AlgebraicClosureRat →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : absoluteFixingGroup2 K, IsResiduePowerAction2 ι 1 γ.1 → ∀ (j : ℕ) (P : GeometricPoints2 A),
      3 ^ j • P = 0 → γ • P = P) {γ : absoluteFixingGroup2 K}
    (f : IsResiduePowerAction2 ι 1 γ.1) {N : ℕ} {P : GeometricPoints2 A} (n : ¬ p ∣ N) (o : N • P = 0) :
      γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.exists_cover_kernel_in_nine_lattice
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, hPeriod12, hπ⟩ :=
    Abelian2.exists_model_of_period_uniformization (A := Abelian2.toVariety4 A) (j := X.map) ⟨F.dim_eq, X.isPeriodMatrix,
    ⟨fun a z => mem_lattice_iff_eq_int_pair.2
    (X.integral a z), _, X.ne_zero, fun l hl => (mem_lattice_iff_eq_int_pair.1 hl).elim fun a q =>
      q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.exponential.1, F.exponential.2, F.exponential.3, F.exponential.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := exists_padic_maximizer (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_nsmul_eq_zero ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j)
      ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.is_galois_of_algebraic_alg_closed τ (transfer15 b.le τ) rfl (m • a) (m • a) (h (transfer15 b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := exists_complex_aut_lifting_aut e γ.1
  let s : pointwiseFixingSubgroup2 (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.action_exp_eq_galois_smul (σ := s) hσ
  have inj : Function.Injective (Points4.mapPoints A (i := algebraMap K AlgebraicClosureRat) e rfl) :=
    map_points_injective_of_fields (Abelian2.toVariety4 A) e rfl
  refine fixes_torsion_of_bounded_difference (A := Abelian2.toVariety4 A) (γ := γ) (mul_ne_zero m₀ (by
    decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P :=
    (geometric_division_and_torsion K (Abelian2.toVariety4 A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : absoluteFixingGroup K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.hSurj28 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.hSurj28 Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.sub_mem_lattice_of_close t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o,
      ha', o', sub_zero,
      smul_zero])) (bal.norm_level_nine_sub_lt_of_inertia t hPeriod12 nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ :=
          complex_torsion_lifts_to_geometric (A := Abelian2.toVariety4 A)
          (algebraically_closed_torsion_of_geom geometric_division_and_torsion) rfl (by
            positivity) z
        exact (act R).trans
          (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' :=
        a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans
        (((Points2.mapPoints (Abelian2.toVariety4 A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

private theorem eq_zero_of_coprime_three_relation {G : Type} [AddCommGroup G] (U : AddMonoid.End G) {c : ℕ}
    (h : ¬ 3 ∣ c) {D : G}
    (q : c • D + 3 • U D = 0) (j : ℕ) (z : 3 ^ j • D = 0) : D = 0 := by
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r (eq_zero_of_coprime_nsmul_eq_zero ((Nat.prime_three.coprime_iff_not_dvd.2 h)) ?_ ?_)
    · rw [smul_smul, ← pow_succ', z]
    · rw [smul_comm, eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z,
        map_zero,
        neg_zero]

private theorem three_smul_end_eq_zero_on_torsion {G : Type} [AddCommGroup G] (div : ∀ P : G, ∃ Q,
    3 • Q = P) {k : ℕ}
    (k₀ : k ≠ 0) (S : AddMonoid.End G)
    (h : ∀ (j : ℕ) (P : G), 3 ^ j • P = 0 → ((1 + 3 • S) ^ k : AddMonoid.End G) P = P) (j : ℕ)
      (P : G)
    (o : 3 ^ j • P = 0) : (3 • S) P = 0 := by
  have z : 3 ^ j • (3 • S) P = 0 := by rw [← map_nsmul, o, map_zero]
  induction k using Nat.strong_induction_on generalizing S j P with | _ k ih => ?_
  by_cases d : 3 ∣ k
  · obtain ⟨k, rfl⟩ := d
    have e : (1 + 3 • S) ^ 3 = 1 + 3 • ((1 + 3 • (S + S * S)) * (3 • S)) := by noncomm_ring
    obtain ⟨Q, rfl⟩ := div P
    have o' : 3 ^ (j + 1) • Q = 0 := by rw [pow_succ, mul_smul, o]
    have q := ih k (by omega) (by omega) _ (fun j P o => by
      rw [← e, ← pow_mul]; exact h j P o) (j + 1) Q o'
      (by rw [← map_nsmul, o', map_zero])
    refine eq_zero_of_coprime_three_relation (S + S * S) (c := 1) (by norm_num) ?_ j z
    rw [map_nsmul, map_nsmul, smul_comm 1, smul_comm 3 3, ← smul_add, one_smul]
    exact q
  obtain ⟨U, hU⟩ : ∃ U : AddMonoid.End G, (1 + 3 • S) ^ k = 1 + (k • 1 + 3 • U) * (3 • S) := by
    clear ih h d k₀
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k r =>
      obtain ⟨U, hU⟩ := r
      refine ⟨U + S * (k • 1 + 3 • U), ?_⟩
      rw [pow_succ', hU, succ_nsmul 1 k]
      generalize (k • 1 : AddMonoid.End G) = T
      noncomm_ring
  refine eq_zero_of_coprime_three_relation U d ?_ j z
  have q := h j P o
  rw [hU] at q
  exact add_eq_left.1 q

theorem fix_three_power_of_fix_three {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (three : ∀ P, 3 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 3 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 3 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 3 • S := by
    choose q hq using div 3 three_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := three (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 3 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  exact add_eq_left.2 (three_smul_end_eq_zero_on_torsion (div 3 three_ne_zero) k₀ S h j P o)

section Model
open Matrix Module

theorem IsPadicDominant.isBalancedAtLevelNine_of_smul {g p : ℕ} [Fact p.Prime] {ι : RationalAlgebraicClosure →+* PadicAlgCl p}
    {e : RationalAlgebraicClosure →+* ℂ} {c c' : ℂ}
    {y y' : BoundedCoordinatePair (Fin g) 9 → RationalAlgebraicClosure} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a))
      (r : IsPadicDominant ι y) :
    IsPadicDominant ι y' := by
  intro a b
  obtain ⟨a₀, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
  obtain ⟨b', t, q, ne, le⟩ := r a₀ b
  obtain ⟨ne', le'⟩ := padic_max_of_proportional ι z h ⟨ne, fun a => (ha a).trans le⟩
  exact ⟨b', t, q, ne', le' a⟩

variable {K M : AlgebraicIntermediateField} [NumberField K] [NumberField M] {A : AbelianVariety4 K}
    {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ → RationalAlgebraicClosure}
  {g p : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)} {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A}
    [Fact p.Prime] {ι : RationalAlgebraicClosure →+* PadicAlgCl p}

omit [NumberField K] in
theorem inertia_fixes_torsion_iff_three_torsion (b : Abelian2.IsCompatibleTorsionModel A X π) (t : p ≠ 3)
    (all : (∀ γ : absoluteFixingGroup K, IsResiduePowerAction ι 1 γ.1 → ∀ (j : ℕ) (P : AlgebraicPoints2 A),
      3 ^ j • P = 0 → γ • P = P) →
      ∀ γ : absoluteFixingGroup K, IsResiduePowerAction ι 1 γ.1 → ∀ (N : ℕ) (P : AlgebraicPoints2 A), ¬ p ∣ N →
        N • P = 0 → γ • P = P) :
    (∀ γ : absoluteFixingGroup K, IsResiduePowerAction ι 1 γ.1 → ∀ (N : ℕ) (P : AlgebraicPoints2 A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : absoluteFixingGroup K, IsResiduePowerAction ι 1 γ.1 → ∀ P : AlgebraicPoints2 A, 3 • P = 0 →
        γ • P = P) ∧ ∃ a₀, IsPadicMaximizer ι X.θ a₀ := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 3 ^ j := fun d =>
    t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 1),
    (exists_padic_maximizer t fun τ f j y o => ?_).imp fun _ k => k.2⟩, fun ⟨three, a₀, u⟩ =>
      all fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_nsmul_eq_zero ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.is_galois_of_algebraic_alg_closed τ (transfer15 b.le τ) rfl (p ^ s • a) (p ^ s • a)
        (h (transfer15 b.le τ) f (m * 3 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.thetaData2.cont 162 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := exists_pow_fixing_finset γ.1 (S ∪ Finset.univ.image fun i => (β i : RationalAlgebraicClosure))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : IsResiduePowerAction ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using oddChar.residue_power_action_pow f k
  refine fix_three_power_of_fix_three (fun n z => (geometric_division_and_torsion K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ)
    (three γ f) k₀ fun j P o => ?_
  rw [← map_pow]
  refine fixes_torsion_of_bounded_difference m₀ (fun N P n o => ?_) _ P (odd j) o
  have N₀ : 0 < N := Nat.pos_of_ne_zero fun c => n (c ▸ dvd_zero _)
  obtain ⟨a', ha'⟩ :=
    b.hSurj28 (γ ^ k • P) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, by
      rw [smul_comm, o, smul_zero]⟩)
  obtain ⟨a, rfl⟩ := b.hSurj28 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N₀, o⟩)
  rw [← ha', ← map_sub, ← map_nsmul]
  exact hm _ (QuotientAddGroup.eq_iff_sub_mem.1
    ((b.is_galois_of_algebraic_alg_closed ⟨_, mem⟩ (γ ^ k) rfl a a' ha'.symm).symm.trans
    (u.fixesTorsion_of_coprime2 t (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Model

variable {K : AlgebraicIntermediateField2} [NumberField K] {A : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ} {g k : ℕ}

theorem AnalyticUniformization2.inertiaFixesTorsion_iff2 (F : AnalyticUniformization2 A e g) {Ω} {y : BoundedCoordinatePair (Fin g) 9 →
    AlgebraicClosureRat} (k₀ : k ≠ 0)
    (cover : IsCommensuratePeriodLattice F.exp.ker Ω k) (rep : RepresentsPoint3 e y (thetaNullValue 9 Ω)) (hLattice15 : HasThetaPresentation A)
      {w : Place4 K}
    (t : ¬ dividesInteger w 3) : InertiaFixesTorsion2 A w ↔ ∀ E : PadicEmbeddingAtPlace w, IsPadicDominant E.e y ∧
      ∀ s : absoluteFixingGroup2 K, IsResiduePowerAction2 E.e 1 s.1 →
      ∀ P : GeometricPoints2 A, 3 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, kappa, hy⟩ := rep
  obtain ⟨_, Y, hY⟩ := hLattice15 e g F
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  obtain ⟨P, hP⟩ := s.exists_period_map_equiv
  let j : RealCoordinatePair (Fin g) →+ Abelian2.ComplexPoints2 (Abelian2.toVariety4 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N.mulVec (periodMap Ω a)) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ :=
    Abelian2.exists_model_of_period_uniformization (A := Abelian2.toVariety4 A) (j := j) ⟨F.dim_eq, s,
      ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact mem_lattice_iff_eq_int_pair.2 ⟨_, P.injective (by
        rw [hP]; exact q.symm.trans (Abelian2.period_map_integer_eq_from_cols _
          l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := mem_lattice_iff_eq_int_pair.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2,
        (Abelian2.period_map_integer_eq_from_cols _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.exponential.1, F.exponential.2, F.exponential.3, F.exponential.4⟩, N₀, hj⟩ hε
  have point (c : BoundedCoordinatePair (Fin g) 9) :
    rationalToRealPair (boundedToRationalPair c) = boundedToRealPair c := by
      ext <;> simp [boundedToRealPair, rationalToRealPair, boundedToRationalPair]
  have value (c) : κ * e (y c) = X.c * e (X.θ (boundedToRationalPair c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.thetaRelation.hFourier (boundedToRationalPair c) :)
  have c₀ : X.c ≠ 0 := (exists_nonzero_half_theta_translate X.thetaRelation 0).elim fun _ => left_ne_zero_of_mul
  have coordWeight (E : PadicEmbeddingAtPlace w) (m : ℕ) : dividesInteger w m ↔ E.p ∣ m :=
    (PadicEmbeddingAbove.factor_membership_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have ne (E : PadicEmbeddingAtPlace w) : E.p ≠ 3 := fun q => t ((coordWeight E 3).2 q.dvd)
  have key (E : PadicEmbeddingAtPlace w) := inertia_fixes_torsion_iff_three_torsion (ι := E.e) b (ne E) fun h γ f N P n o =>
    hY.inertia_fixed_of_three_power_fixed (ne E) h f n o
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, (balanced_iff_balanced_at_level_nine (ne E)).2
    ((h E).1.isBalancedAtLevelNine_of_smul kappa value)⟩ γ f m R fun d => o ((coordWeight E m).2 d)⟩
  obtain ⟨three, maxCoordIndex⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((coordWeight E m).1 d)
  exact ⟨((balanced_iff_balanced_at_level_nine (ne E)).1 maxCoordIndex).isBalancedAtLevelNine_of_smul c₀ fun a => (value a).symm, three⟩

end Reduction24

end
