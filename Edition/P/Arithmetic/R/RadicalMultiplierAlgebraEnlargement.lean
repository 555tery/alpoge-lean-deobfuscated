/- Reading edition
Defines the multiplier algebra of the radical of a principal ideal in a finite algebra,
proves closure, finiteness and saturation properties, and derives the radical multiplier
enlargement statement.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12

section AlgebraicTranscendence
variable {τ L : Type} [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
  (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ)

abbrev principalRadicalIdeal : Ideal O := (Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}).radical

omit [Fintype τ] in
theorem exists_mul_of_mem_span_singleton {y : O} (hy : y ∈ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D}) :
    ∃ c ∈ O, (y : L) = D • c := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy
  refine ⟨c, c.2, ?_⟩
  rw [← hc, Algebra.smul_def, mul_comm]
  rfl

omit [Fintype τ] in
theorem mem_principalRadical_iff {x : L} :
    x ∈ principalRadical O D ↔ ∃ h : x ∈ O, (⟨x, h⟩ : O) ∈ principalRadicalIdeal O D := by
  constructor
  · rintro ⟨hx, n, y, hy, h⟩
    refine ⟨hx, n, Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext ?_⟩⟩
    change y * algebraMap (MvPolynomial τ ℚ) L D = x ^ n
    rw [h, Algebra.smul_def, mul_comm]
  · rintro ⟨hx, n, hn⟩
    obtain ⟨c, hc, h⟩ := exists_mul_of_mem_span_singleton O D hn
    exact ⟨hx, n, c, hc, h⟩

omit [Fintype τ] in
theorem mul_mem_principalRadical {x y : L} (hy : y ∈ O) (hx : x ∈ principalRadical O D) : y * x ∈ principalRadical O D := by
  obtain ⟨hx, hI⟩ := (mem_principalRadical_iff O D).1 hx
  exact (mem_principalRadical_iff O D).2 ⟨O.mul_mem hy hx, Ideal.mul_mem_left _ (⟨y, hy⟩ : O) hI⟩

omit [Fintype τ] in
theorem add_mem_principalRadical {x y : L} (hx : x ∈ principalRadical O D) (hy : y ∈ principalRadical O D) :
    x + y ∈ principalRadical O D := by
  obtain ⟨hx, hxI⟩ := (mem_principalRadical_iff O D).1 hx
  obtain ⟨hy, hyI⟩ := (mem_principalRadical_iff O D).1 hy
  exact (mem_principalRadical_iff O D).2 ⟨O.add_mem hx hy, Ideal.add_mem _ hxI hyI⟩

omit [Fintype τ] in
theorem algebraMap_mem_principalRadical : algebraMap (MvPolynomial τ ℚ) L D ∈ principalRadical O D :=
  ⟨O.algebraMap_mem D, 1, 1, O.one_mem, by rw [pow_one, Algebra.smul_def, mul_one]⟩

def multiplierAlgebra : Subalgebra (MvPolynomial τ ℚ) L where
  carrier := multiplierSet (principalRadical O D)
  mul_mem' {a b} ha hb x hx := by
    rw [mul_assoc]
    exact ha _ (hb x hx)
  one_mem' x hx := by rwa [one_mul]
  add_mem' {a b} ha hb x hx := by
    rw [add_mul]
    exact add_mem_principalRadical O D (ha x hx) (hb x hx)
  zero_mem' x hx := by
    rw [zero_mul]
    simpa using mul_mem_principalRadical O D O.zero_mem hx
  algebraMap_mem' a x hx := mul_mem_principalRadical O D (O.algebraMap_mem a) hx

omit [Fintype τ] in
theorem coe_multiplierAlgebra : (multiplierAlgebra O D : Set L) = multiplierSet (principalRadical O D) := rfl

omit [Fintype τ] in
theorem le_multiplierAlgebra2 : O ≤ multiplierAlgebra O D := fun _ hy _ hx => mul_mem_principalRadical O D hy hx

theorem multiplierAlgebra_fg (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0) :
    (multiplierAlgebra O D).toSubmodule.FG := by
  refine (hfg.map (LinearMap.mulLeft (MvPolynomial τ ℚ) (algebraMap (MvPolynomial τ ℚ) L D)⁻¹)).of_le ?_
  intro y hy
  refine Submodule.mem_map.2 ⟨y * algebraMap (MvPolynomial τ ℚ) L D, (hy _ (algebraMap_mem_principalRadical O D)).1, ?_⟩
  rw [LinearMap.mulLeft_apply, mul_comm y, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]

theorem exists_pow_le_span_of_fg (hfg : O.toSubmodule.FG) : ∃ N : ℕ,
    principalRadicalIdeal O D ^ N ≤ Ideal.span {algebraMap (MvPolynomial τ ℚ) O D} := by
  have : Module.Finite (MvPolynomial τ ℚ) O := .of_fg hfg
  have : IsNoetherianRing O := IsNoetherianRing.of_finite (MvPolynomial τ ℚ) O
  exact Ideal.exists_pow_le_of_le_radical_of_fg le_rfl (IsNoetherian.noetherian _)

theorem multiplierAlgebra_primewise (hfg : O.toSubmodule.FG) (hD : algebraMap (MvPolynomial τ ℚ) L D ≠ 0)
    (hO : ProofSteps O.toSubmodule) : ProofSteps (multiplierAlgebra O D).toSubmodule := by
  obtain ⟨N, hN⟩ := exists_pow_le_span_of_fg O D hfg
  have hPowEqSmul : ∀ x ∈ principalRadical O D, ∃ c ∈ O, x ^ N = D • c := fun x hx => by
    obtain ⟨h, hI⟩ := (mem_principalRadical_iff O D).1 hx
    exact exists_mul_of_mem_span_singleton O D (hN (Ideal.pow_mem_pow hI N))
  intro x hx j hj
  have hxjMemO : x * j ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    exact ⟨a, ha, by rw [← smul_mul_assoc]; exact (hax j hj).1⟩
  have hw : (algebraMap (MvPolynomial τ ℚ) L D)⁻¹ * (x * j) ^ N ∈ O := hO _ fun π hπ => by
    obtain ⟨a, ha, hax⟩ := hx π hπ
    obtain ⟨c, hc, hcEq⟩ := hPowEqSmul _ (hax j hj)
    refine ⟨a ^ N, fun h => ha (hπ.dvd_of_dvd_pow h), ?_⟩
    rw [smul_mul_assoc, smul_pow, Algebra.smul_def, Algebra.smul_def] at hcEq
    rw [Algebra.smul_def, mul_left_comm, hcEq, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
    exact hc
  exact ⟨hxjMemO, N, _, hw, by rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]⟩

theorem mem_of_multiplierAlgebra_le (hfg : O.toSubmodule.FG)
    (hint : ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) (hle : multiplierAlgebra O D ≤ O)
    (r : L) (hr : IsIntegral (MvPolynomial τ ℚ) r) : r ∈ O := by
  obtain ⟨N, hN⟩ := exists_pow_le_span_of_fg O D hfg
  have hOIntegral : ∀ x ∈ O, IsIntegral (MvPolynomial τ ℚ) x := IsIntegral.of_mem_of_fg O hfg
  have step : ∀ k, (∀ x ∈ principalRadicalIdeal O D ^ (k + 1), r * (x : L) ∈ O) →
      ∀ x ∈ principalRadicalIdeal O D ^ k, r * (x : L) ∈ O := by
    intro k hk x hx
    apply hle
    intro j hj
    obtain ⟨hjLeft, hjRight⟩ := (mem_principalRadical_iff O D).1 hj
    have hrxjMemO : r * x * j ∈ O := by
      rw [mul_assoc]
      exact hk (x * ⟨j, hjLeft⟩) (by rw [pow_succ]; exact Ideal.mul_mem_mul hx hjRight)
    obtain ⟨_, n, c, hc, hjn⟩ := hj
    refine ⟨hrxjMemO, 2 * n, D • ((r * x) ^ (2 * n) * c ^ 2),
      hint _ (((hr.mul (hOIntegral _ x.2)).pow _).mul ((hOIntegral c hc).pow 2)), ?_⟩
    rw [mul_pow, pow_mul' j 2 n, hjn]
    simp only [Algebra.smul_def]
    ring
  have base : ∀ x ∈ principalRadicalIdeal O D ^ N, r * (x : L) ∈ O := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := exists_mul_of_mem_span_singleton O D (hN hx)
    rw [hxc, mul_smul_comm]
    exact hint _ (hr.mul (hOIntegral c hc))
  have down : ∀ i k, k + i = N → ∀ x ∈ principalRadicalIdeal O D ^ k, r * (x : L) ∈ O := by
    intro i
    induction i with
    | zero => intro k hk; rw [add_zero] at hk; subst hk; exact base
    | succ i ih => intro k hk; exact step k (ih (k + 1) (by omega))
  simpa using down N 0 (zero_add N) 1 (by simp)

end AlgebraicTranscendence

theorem radical_multiplier_enlargement : RadicalMultiplierEnlargement := by
  intro τ L _ _ _ _ _ _ O D hfg hD hint
  have hD' : algebraMap (MvPolynomial τ ℚ) L D ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD)
  exact ⟨multiplierAlgebra O D, coe_multiplierAlgebra O D, le_multiplierAlgebra2 O D, multiplierAlgebra_fg O D hfg hD',
    multiplierAlgebra_primewise O D hfg hD', fun hle => mem_of_multiplierAlgebra_le O D hfg hint hle⟩

end ArithmeticCore.Specialization12
