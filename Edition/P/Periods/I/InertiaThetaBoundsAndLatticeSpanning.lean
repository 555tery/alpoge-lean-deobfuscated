/- Reading edition
Relates inertia on prime-to-p torsion to theta bounds, establishes theta spanning, and
characterizes a discriminant condition using inertia.
-/

import P.Periods.A.AnalyticThetaConjugationAndDescent
import P.Periods.T.ThetaReductionAndInertiaTorsion
import P.Periods.L.LatticeThetaGaloisTransport
import P.ExplicitBounds.E.EightfoldPeriodAndHeightTransfer

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Module

theorem eq_zero_of_coprime_nsmul_eq_zero {G : Type} [AddCommGroup G] {a b : ℕ} (h : a.Coprime b) {x : G}
    (ha : a • x = 0)
    (hb : b • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes h
    (addOrderOf_dvd_of_nsmul_eq_zero ha)
    (addOrderOf_dvd_of_nsmul_eq_zero hb))

theorem fixes_two_power_torsion_of_pow_fixes {G : Type} [AddCommGroup G] (div : ∀ n : ℕ, n ≠ 0 → ∀ P : G, ∃ Q,
    n • Q = P)
    (f : AddMonoid.End G) (four : ∀ P, 4 • P = 0 → f P = P) {k : ℕ} (k₀ : k ≠ 0)
    (h : ∀ (j : ℕ) P, 2 ^ j • P = 0 → (f ^ k) P = P) (j : ℕ) (P : G) (o : 2 ^ j • P = 0) :
      f P = P := by
  obtain ⟨S, rfl⟩ : ∃ S : AddMonoid.End G, f = 1 + 4 * S := by
    choose q hq using div 4 four_ne_zero
    refine ⟨AddMonoidHom.mk' (fun P => f (q P) - q P) fun a b => ?_, AddMonoidHom.ext fun P => ?_⟩
    · have := four (q (a + b) - (q a + q b)) (by rw [smul_sub, smul_add, hq, hq, hq, sub_self])
      rw [map_sub, map_add] at this
      rw [sub_add_sub_comm]
      exact sub_eq_sub_iff_sub_eq_sub.1 this
    · change f P = P + 4 • (f (q P) - q P)
      rw [smul_sub, ← map_nsmul, hq, add_sub_cancel]
  obtain ⟨v, hWitness⟩ := Abelian2.geom_sum_two_power_factor (R := AddMonoid.End G) k₀
  obtain ⟨U, hU⟩ := hWitness S
  obtain ⟨Q, rfl⟩ := div (2 ^ v) (by positivity) P
  have q := DFunLike.congr_fun (hU ▸ geom_sum_mul (1 + 4 * S) k) Q
  generalize 1 + 4 * S = f at *
  replace q : 2 ^ v • (f Q - Q + 2 • U (f Q - Q)) = 0 :=
    q.trans (sub_eq_zero.2 (h (j + v) Q (by rw [pow_add, mul_smul, o])))
  rw [smul_add, smul_comm, ← map_nsmul U, smul_sub, ← map_nsmul] at q
  have z : 2 ^ j • (f (2 ^ v • Q) - 2 ^ v • Q) = 0 := by
    rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  rw [← sub_eq_zero]
  generalize f (2 ^ v • Q) - 2 ^ v • Q = D at q z
  clear o
  induction j with
  | zero => simpa using z
  | succ j r =>
    refine r ?_
    rw [eq_neg_of_add_eq_zero_left q, smul_neg, smul_smul, ← pow_succ, ← map_nsmul, z, map_zero,
      neg_zero]

theorem exists_pow_fixing_finset (γ : RingAut RationalAlgebraicClosure) (Z : Finset RationalAlgebraicClosure) :
    ∃ k ≠ 0, ∀ z ∈ Z, (γ ^ k) z = z := by
  choose k k₀ h using fun z : RationalAlgebraicClosure => show ∃ k ≠ 0, γ ^ k • z = z by
    have i := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z |>.isIntegral
    obtain ⟨a, b, l, e⟩ :=
      Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => γ ^ n • z) (fun n =>
      Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i,
        (Polynomial.aeval_algHom_apply (γ ^ n).toRingHom.toRatAlgHom z
        _).trans (by rw [minpoly.aeval, map_zero])⟩) ((minpoly ℚ z).rootSet_finite RationalAlgebraicClosure)
    exact ⟨b - a, by omega, smul_left_cancel (γ ^ a) (by
      rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' l.le, e])⟩
  refine ⟨∏ z ∈ Z, k z, Finset.prod_ne_zero_iff.2 fun z _ => k₀ z, fun z m => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem k m
  rw [e, pow_mul]
  exact pow_mem (MulAction.mem_stabilizer_iff.2 (h z)) c

variable {K L M : AlgebraicIntermediateField} [NumberField K] [NumberField L] [NumberField M] {A : AbelianVariety4 K}
    {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ → RationalAlgebraicClosure}
  {g p : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)} {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A}
    [Fact p.Prime] {ι : RationalAlgebraicClosure →+* PadicAlgCl p}

omit [NumberField K] in
theorem fixes_torsion_of_bounded_difference {γ : absoluteFixingGroup K} {l : ℕ} (l₀ : l ≠ 0)
    (h : ∀ (N : ℕ) (P : AlgebraicPoints2 A), ¬ p ∣ N → N • P = 0 → l • (γ • P - P) = 0) (N : ℕ)
      (P : AlgebraicPoints2 A) (n : ¬ p ∣ N)
    (o : N • P = 0) : γ • P = P := by
  have pp : p.Prime := Fact.out
  obtain ⟨s, l, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l₀ p pp.ne_one
  obtain ⟨Q, rfl⟩ : ∃ Q, l • Q = P :=
    (geometric_division_and_torsion K A l (right_ne_zero_of_mul l₀)).1 P
  refine sub_eq_zero.1 (eq_zero_of_coprime_nsmul_eq_zero ((pp.coprime_iff_not_dvd.2 n).pow_left s) ?_ ?_)
  · rw [smul_comm γ, ← smul_sub, ← mul_smul]
    exact h (N * l) Q (fun r => (pp.dvd_mul.1 r).elim n q) (by rw [mul_smul, o])
  · rw [smul_sub, smul_comm, o, smul_zero, sub_zero]

theorem exists_model_over_extension {ι : Type} [Fintype ι] {n l : ℕ} {W φ} (z : Abelian2.IsCompatiblePeriodFamily
    (n := Fin n) (ι := ι) X π W φ l) (le : K ≤ L)
    (f : ∀ γ : absoluteFixingGroup L, Abelian2.HasLevelEightActionLift ε π φ (transfer15 le γ)) :
      ∃ Y : AlgebraicThetaModel L e ε (Fin n), ∀ γ : absoluteFixingGroup L,
      ((∀ (j : ℕ) (P : AlgebraicPoints2 A), 2 ^ j • P = 0 → transfer15 le γ • P = P) → ∀ j,
        FixesTorsion2 Y.Φ γ (2 ^ j)) ∧
        ∀ a : RationalCoordinatePair (Fin n), ∃ a' : RationalCoordinatePair (Fin n), Y.Φ γ a = a' ∧ ∀ i,
          transfer15 le γ • π (φ i a) = π (φ i a') := by
  classical
  obtain ⟨c, θ, thetaRelation, law⟩ := z.exists_theta_data_with_action_lifts
  let w : absoluteFixingGroup L →* AddMonoid.End (AlgebraicPoints2 A) :=
    (DistribMulAction.toAddMonoidEnd (absoluteFixingGroup K) (AlgebraicPoints2 A)).comp (transfer15 le)
  let ρ : ι → RationalCoordinatePair (Fin n) →+ AlgebraicPoints2 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, hNNe6, hN⟩ := exists_nsmul_mem_lattice a
    obtain ⟨U, -, u⟩ := law _ (f γ) N hNNe6
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ integerLattice2 (Fin n) := z.low
  have up : ∀ a ∈ integerLattice2 (Fin n), ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ :=
    Abelian2.exists_quotient_action w ρ (integerLattice2 (Fin n)) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, coordWeight⟩ := exists_coprime_mul_pow_dvd (r := 2) l z.iso.ne
  have fx : ∀ γ : absoluteFixingGroup L, (∀ (j : ℕ) (P : AlgebraicPoints2 A), 2 ^ j • P = 0 →
    transfer15 le γ • P = P) →
      ∀ j, FixesTorsion2 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (Abelian2.eq_zero_of_odd_and_two_power_smul (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := coordWeight
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have thetaData2 : ArithmeticThetaData ε θ Φ := by
    refine theta_model_of_action_and_inertia thetaRelation ⟨fun γ N hNNe6 => ?_, fun N hNNe6 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N hNNe6
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : BoundedCoordinatePair (Fin n) N × ι =>
        exists_finite_fixer_of_point (ρ x.2 (boundedToRationalPair x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := exists_bounded_lattice_representative hNNe6 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (transfer15 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.exists_model_with_given_periods.eventually_inertia_fixes_two_primary.imp fun m hm γ i => fx γ (hm _ i)
  exact ⟨⟨θ, Φ, W, c, thetaData2, thetaRelation⟩, fun γ => ⟨fx γ, fun a => (t γ a).imp fun _ h => ⟨hΦ γ _ _ h, h⟩⟩⟩

theorem fixes_prime_to_p_of_fixes_two_power (b : Abelian2.IsCompatibleTorsionModel A X π) (t : p ≠ 2)
    (h : ∀ γ : absoluteFixingGroup K, IsResiduePowerAction ι 1 γ.1 → ∀ (j : ℕ) (P : AlgebraicPoints2 A),
      2 ^ j • P = 0 → γ • P = P) {γ : absoluteFixingGroup K}
    (f : IsResiduePowerAction ι 1 γ.1) : ∀ (N : ℕ) (P : AlgebraicPoints2 A), ¬ p ∣ N → N • P = 0 →
      γ • P = P := by
  obtain ⟨W, φ, l, -, -, z, z₁, -⟩ :=
    Abelian2.exists_split_eightfold_period_family (n := Fin (8 * g)) b (Fintype.equivOfCardEq (by simp))
  have hBase4 : ε (1 / 8) ^ 2 ^ 4 = 1 := e.injective (by
    rw [map_pow, X.thetaRelation.ex, map_one, expPiI, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
    congr 1
    push_cast
    ring)
  obtain ⟨K₁, _, le₁, hζ, -, hFixOne⟩ := TorsionTower.exists_bounded_extension_root_of_unity (K := K) (by norm_num) hBase4
  have fin := finite_geometric_torsion2 geometric_division_and_torsion A (by
    norm_num : 8 ≠ 0)
  obtain ⟨K₂, _, le₂, -, hFixTwo⟩ := TorsionTower.exists_torsion_field_of_bounded_degree
    ((DistribMulAction.toAddMonoidEnd (absoluteFixingGroup K) (AlgebraicPoints2 A)).comp (transfer15 le₁))
      fin le_rfl
    ((exists_finite_fixer_of_finite_set fin).imp fun S k γ => k (transfer15 le₁ γ))
  obtain ⟨Y, hY⟩ := exists_model_over_extension z (le₁.trans le₂) fun γ =>
    z₁ _ ⟨(hFixTwo (transfer15 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  let E : PadicEmbeddingAbove (IndexSet.primeOfPadicEmbedding (ι.comp (algebraMap K RationalAlgebraicClosure))) :=
    ⟨p, ι, fun _ => Iff.rfl⟩
  have h₁ := hFixOne γ (inertia_fixes_root_of_unity2 E (fun d =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    (Nat.Prime.dvd_of_dvd_pow Fact.out (Int.natCast_dvd_natCast.1 ((E.factor_membership_iff_prime_dvd _).1 d))))) f
      hBase4)
  have h₂ := (hFixTwo ⟨γ.1, h₁⟩).2 (h γ f 3)
  have u (τ : absoluteFixingGroup K₂) (i : IsResiduePowerAction ι 1 τ.1) :=
    (hY τ).1 (h (transfer15 (le₁.trans le₂) τ) i)
  refine fixes_torsion_of_bounded_difference z.iso.ne fun N P n o => ?_
  obtain ⟨a, rfl⟩ :=
    b.hSurj28 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, Nat.pos_of_ne_zero fun c =>
    n (c ▸ dvd_zero _), o⟩)
  obtain ⟨x, hx⟩ := z.hSurj28 fun _ => a
  obtain ⟨y, y₁, y₂⟩ := (hY ⟨γ.1, h₂⟩).2 x
  have := z.up _ (QuotientAddGroup.eq_iff_sub_mem.1 (y₁.symm.trans (fixes_prime_to_p_of_fixes_32 Y t (by
    decide) dvd_rfl
    (theta_reduction_of_fixes_two_power Y t (by decide) dvd_rfl u)
    (τ := ⟨γ.1, h₂⟩) f (u ⟨γ.1, h₂⟩ f 5) n x ((QuotientAddGroup.eq_zero_iff (N • x)).2
      (z.low _ fun i => by rw [map_nsmul, map_nsmul, hx, o]))))) 0
  rw [map_nsmul, map_sub, map_sub, ← y₂, hx] at this
  exact this

theorem fixes_prime_to_p_iff_four_and_theta (b : Abelian2.IsCompatibleTorsionModel A X π) (t : p ≠ 2) {r : ℕ} (r₀ : r ≠ 0)
    (hEightDvd : 8 ∣ r) :
    (∀ γ : absoluteFixingGroup K, IsResiduePowerAction ι 1 γ.1 → ∀ (N : ℕ) (P : AlgebraicPoints2 A), ¬ p ∣ N →
      N • P = 0 → γ • P = P) ↔
      (∀ γ : absoluteFixingGroup K, IsResiduePowerAction ι 1 γ.1 → ∀ P : AlgebraicPoints2 A, 4 • P = 0 →
        γ • P = P) ∧
        oddChar.HasPadicMaximalSupport ι fun c : BoundedCoordinatePair (Fin g) r => X.θ (boundedToRationalPair c) := by
  have pp : p.Prime := Fact.out
  have odd (j : ℕ) : ¬ p ∣ 2 ^ j :=
    fun d => t ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow d))
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  refine ⟨fun h => ⟨fun γ f P => h γ f _ P (odd 2),
    theta_reduction_of_fixes_two_power X t r₀ hEightDvd fun τ f j y o => ?_⟩,
    fun ⟨four, u⟩ _ => fixes_prime_to_p_of_fixes_two_power b t fun γ f => ?_⟩
  · obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ p pp.ne_one
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (eq_zero_of_coprime_nsmul_eq_zero ((pp.coprime_iff_not_dvd.2 (odd j)).pow_left s) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, sub_eq_zero]
      refine b.is_galois_of_algebraic_alg_closed τ (transfer15 b.le τ) rfl (p ^ s • a) (p ^ s • a) (h (transfer15 b.le τ) f
        (m * 2 ^ j) _ (fun r => (pp.dvd_mul.1 r).elim q (odd j)) ?_)
      rw [← map_nsmul, smul_comm, mul_smul, ← mul_smul]
      exact hm _ ((QuotientAddGroup.eq_zero_iff (2 ^ j • a)).1 o)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  classical
  obtain ⟨S, hS⟩ := X.thetaData2.cont 32 (by norm_num)
  let β := finBasis ℚ M
  obtain ⟨k, k₀, hk⟩ := exists_pow_fixing_finset γ.1 (S ∪ Finset.univ.image fun i => (β i : RationalAlgebraicClosure))
  have mem : ∀ z ∈ M, (γ ^ k).1 z = z :=
    fun z hz => LinearMap.congr_fun (β.ext (f₁ := ((γ ^ k).1.toRingHom.toRatAlgHom.comp
    M.val).toLinearMap) (f₂ := M.val.toLinearMap) fun i => hk _ (by simp)) ⟨z, hz⟩
  have f' : IsResiduePowerAction ι 1 (γ ^ k).1 := by
    simpa only [one_pow] using oddChar.residue_power_action_pow f k
  refine fixes_two_power_torsion_of_pow_fixes (fun n z => (geometric_division_and_torsion K A n z).1)
    (DistribMulAction.toAddMonoidEnd _ _ γ) (four γ f) k₀
    fun j P o => ?_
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
    (fixes_prime_to_p_of_fixes_32 X t r₀ hEightDvd u (τ := ⟨_, mem⟩) f' (hS ⟨_, mem⟩ fun z hz => hk z (by
      simp [hz])) n a
      ((QuotientAddGroup.eq_zero_iff (N • a)).2 (b.ker.1 ((map_nsmul π N a).trans o))))))

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.ThetaUniformization ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

theorem padic_max_of_proportional {I : Type} {p : ℕ} [Fact p.Prime] (ι : RationalAlgebraicClosure →+* PadicAlgCl p)
    {e : RationalAlgebraicClosure →+* ℂ} {c c' : ℂ}
    {y y' : I → RationalAlgebraicClosure} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem parity_bounds_iff_exists_padic_max {n g : ℕ} {y : BoundedCoordinatePair (Fin g) 8 → RationalAlgebraicClosure} :
    ThetaNullsDominated n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : RationalAlgebraicClosure →+* PadicAlgCl p), n < p → ∀ b : BoundedCoordinatePair (Fin g) 8, ∃ b',
      (∃ l, 4 • (boundedToRealPair b' - boundedToRealPair b) = integerToRealPair l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have controlled_approx_of_same_point (b b' : BoundedCoordinatePair (Fin g) 8) (t) :
    integerRepresentatives b' = integerRepresentatives b + 2 • t ↔
    4 • (boundedToRealPair b' - boundedToRealPair b) = integerToRealPair t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (controlled_approx_of_same_point b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (controlled_approx_of_same_point b c t).2 q⟩, rfl⟩, z, le a⟩

theorem theta_reduction_criterion : GoodReductionThetaCriterion := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, kappa, hy⟩
  rw [parity_bounds_iff_exists_padic_max]
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  obtain ⟨P, hP⟩ := s.exists_period_map_equiv
  let j : RealCoordinatePair (Fin g) →+ Abelian2.ComplexPoints2 (Abelian2.toVariety4 A) e :=
    (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ periodMap Ω a) := by rw [← hP]; rfl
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
  have point (c : BoundedCoordinatePair (Fin g) 8) :
    rationalToRealPair (boundedToRationalPair c) = boundedToRealPair c := by
      ext <;> simp [boundedToRealPair, rationalToRealPair, boundedToRationalPair]
  have value (c) : κ * e (y c) = X.c * e (X.θ (boundedToRationalPair c)) :=
    (congrFun hy c).symm.trans (point c ▸ X.thetaRelation.hFourier (boundedToRationalPair c) :)
  have c₀ : X.c ≠ 0 := (exists_nonzero_half_theta_translate X.thetaRelation 0).elim fun _ => left_ne_zero_of_mul
  have controlled_approx_of_same_point (c c' : BoundedCoordinatePair (Fin g) 8) :
    4 • (boundedToRationalPair c' - boundedToRationalPair c) ∈ integerLattice2 _ ↔ ∃ l,
    4 • (boundedToRealPair c' - boundedToRealPair c) = integerToRealPair l := by
    rw [mem_lattice_iff_real_int_pair,
      show rationalToRealPair (4 • (boundedToRationalPair c' - boundedToRationalPair c)) = 4 • (boundedToRealPair
      c' - boundedToRealPair c) by
        ext <;> simp [boundedToRealPair, rationalToRealPair, boundedToRationalPair]]
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : RationalAlgebraicClosure →+* PadicAlgCl p) (lt : n < p) :=
      (fixes_prime_to_p_iff_four_and_theta (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : PadicEmbeddingAbove (IndexSet.primeOfPadicEmbedding (ι.comp (algebraMap K RationalAlgebraicClosure))) :=
          ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d =>
          o (Int.natCast_dvd_natCast.1 ((E.factor_membership_iff_prime_dvd _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q =>
      ⟨(controlled_approx_of_same_point c c').1 q.1, padic_max_of_proportional ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : PadicEmbeddingAbove w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p :=
    (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.factor_membership_iff_prime_dvd _).1 ((PadicEmbeddingAbove.factor_membership_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (fixes_prime_to_p_iff_four_and_theta (ι := E'.e) b (by omega) (by
    decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q =>
      ⟨(controlled_approx_of_same_point c c').2 q.1, padic_max_of_proportional _ kappa value q.2⟩⟩ γ f m R
      fun d => o ((D.factor_membership_iff_prime_dvd _).2 (Int.natCast_dvd_natCast.2 d))

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : GaloisThetaSystem2 g k C Γ}

theorem GaloisThetaSystem2.translate_by_sixteen_period {l : RealCoordinatePair (Fin g)} (hl : X.map l = 0)
    (t : RealCoordinatePair (Fin g)) :
    twisted_translate 1 (16 • l) (twisted_translate 1 t (theta7 X.Ω)) = expPiI
      (2 * symplecticPairing3 ((16 : ℝ) • t) l) • twisted_translate 1 t (theta7 X.Ω) := by
  conv_rhs => rw [← (GaloisThetaSystem2.thetaChar_is_lattice_theta (X := X)).2 l hl]
  rw [twisted_translate_comp, twisted_translate_comp, add_comm,
    symplectic_skew _ t, symplectic_pairing_nsmul_right, symplectic_smul_left, smul_smul,
    ← exp_pi_i_add]
  congr 2
  push_cast
  ring

theorem lattice_theta_spanning : LatticeThetaSpanning := by
  classical
  intro g k C _ Γ X F hF
  have key (s : Finset (BoundedCoordinatePair (Fin g) (16 * k))) :
    ∀ c : _ → ℂ, F = ∑ b, c b • twisted_translate 1 (boundedToRealPair b) (theta7 X.Ω) →
      (∀ b ∉ s, c b ≠ 0 → IsInDualLattice X.map.ker ((16 : ℝ) • boundedToRealPair b)) →
        F ∈ Submodule.span ℂ (Set.range X.translatedTheta) := by
    induction s using Finset.induction with
    | empty =>
      refine fun c e hc => e ▸ sum_mem fun b _ => ?_
      rcases eq_or_ne (c b) 0 with h | h
      · simp [h]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ite_eq_left (hc b (by simp) h)⟩)
    | insert a s _ ih =>
      intro c e hc
      by_cases ha : IsInDualLattice X.map.ker ((16 : ℝ) • boundedToRealPair a)
      · exact ih c e fun b hb h => (eq_or_ne b a).elim (· ▸ ha) fun n => hc b (by simp [n, hb]) h
      obtain ⟨l, hl, ne⟩ :
        ∃ l, X.map l = 0 ∧
        1 - expPiI (2 * symplecticPairing3 ((16 : ℝ) • boundedToRealPair a) l) ≠ 0 := by
        by_contra! h
        refine ha fun l hl =>
          (Complex.exp_eq_one_iff.1 (sub_eq_zero.1 (h l hl)).symm).imp fun n hn => ?_
        exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero
          (show _ * (symplecticPairing3 ((16 : ℝ) • boundedToRealPair a) l : ℂ) = _ * (n : ℂ) by
            linear_combination hn)
      refine ih (fun b => (1 - expPiI (2 * symplecticPairing3 ((16 : ℝ) • boundedToRealPair a) l))⁻¹ *
        (c b *
        (expPiI (2 * symplecticPairing3 ((16 : ℝ) • boundedToRealPair b) l) - expPiI
          (2 * symplecticPairing3 ((16 : ℝ) • boundedToRealPair a) l)))) ?_ fun b hb h => hc b ?_ ?_
      · have e' := hF.2 l hl
        conv_lhs at e' => rw [e, twisted_translate_sum]
        simp only [twisted_translate_smul, GaloisThetaSystem2.translate_by_sixteen_period hl] at e'
        simp only [mul_smul, ← Finset.smul_sum, sub_smul, smul_sub, Finset.sum_sub_distrib, e',
          smul_comm (c _) (expPiI (2 * symplecticPairing3 ((16 : ℝ) • boundedToRealPair a) l)), ← e]
        rw [← smul_sub, eq_inv_smul_iff₀ ne, sub_smul, one_smul]
      · exact fun m => (Finset.mem_insert.1 m).elim (fun n => h (by simp [n])) hb
      · exact fun z => h (by simp [z])
  obtain ⟨c, e⟩ := X.isPeriodMatrix.exists_theta_translate_expansion (m := 16 * k) ⟨8 * k, by
    ring⟩ (mul_ne_zero (by norm_num) X.ne_zero) hF.1
    (by simpa using hF.toSection2.period)
  exact key Finset.univ c e fun b hb => absurd (Finset.mem_univ b) hb

end Reduction24

end

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.Embedding6 ArithBounds.TorsionTower
namespace Reduction24

open NumberField IntermediateField

variable {L : AlgebraicIntermediateField2} [NumberField L] {p n : ℕ}

private theorem exists_basis_norm_ge_one [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L)
    (ι : AlgebraicClosureRat →+* PadicAlgCl p) {γ : RingAut AlgebraicClosureRat}
    {z : AlgebraicClosureRat} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ :=
    IndexSet.exists_separating_integer_unramified (IndexSet.integral_norm_exponents_of_not_dvd_discr h)
    (ι.comp ((γ : AlgebraicClosureRat →+* AlgebraicClosureRat).comp (algebraMap L AlgebraicClosureRat)))
    (ι.comp (algebraMap L AlgebraicClosureRat)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) AlgebraicClosureRat
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (IndexSet.norm_le_of_basis_le
    ((ι.comp ((γ : AlgebraicClosureRat →+* AlgebraicClosureRat).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem inertia_discriminant_criterion : UnramifiedCriterion := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : AlgebraicIntermediateField2) := {}
    refine discr_not_dvd_of_inertia_fixes (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz =>
      h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((PadicEmbeddingAbove.factor_membership_iff_prime_dvd ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ AlgebraicClosureRat), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := exists_basis_norm_ge_one (h p hp.out hn) ι hz ne
  exact hi.not_gt (by
    simpa using f _ (IndexSet.norm_integer_le_one2 (ι.comp (algebraMap L AlgebraicClosureRat)) _))

end Reduction24

end
