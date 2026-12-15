/- Reading edition
Constructs complex chart evaluation from homogeneous relations, recovers homogeneous
polynomial values by rescaling, and extends evaluation to localizations at primes
containing its kernel.
-/

import P.Hyperbolicity.T.TwistedDerivationsOnCharts
import P.Hyperbolicity.H.HomogeneousRelationIdealGenerators

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

theorem exists_chart_eval_hom (Y : ImportedModel k K) {y : Fin (Y.M + 1) → ℂ}
    (hy : ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 →
      aeval y G = 0) {b : Fin (Y.M + 1)} (hb : y b ≠ 0) :
    ∃ φ : Y.chart2 b →ₐ[k] ℂ, ∀ (P : MvPolynomial (Fin (Y.M + 1)) k) (w : Y.chart2 b),
      (w : K) = aeval (fun i => Y.x i / Y.x b) P → φ w = aeval (fun i => y i / y b) P := by
  let π : MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.chart2 b :=
    aeval fun i => ⟨Y.x i / Y.x b, coord_ratio_mem_chart2 Y b i⟩
  have hPiAeval : ∀ p, ((π p : Y.chart2 b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro p
    change (Y.chart2 b).val (π p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hπ : Function.Surjective π := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ (aeval (R := k) fun i => Y.x i / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact ha
    obtain ⟨p, hp⟩ := ha'
    exact ⟨p, Subtype.ext ((hPiAeval p).trans hp)⟩
  set z : Fin (Y.M + 1) → ℂ := fun i => y i / y b with hz
  have hzy : z = (y b)⁻¹ • y := by
    funext i
    simp [z, div_eq_inv_mul]
  have hle : RingHom.ker π ≤ RingHom.ker (aeval (R := k) z) := by
    have h1 : RingHom.ker π = RingHom.ker (aeval (R := k) fun i => Y.x i / Y.x b) := by
      ext p
      simp only [RingHom.mem_ker, ← hPiAeval]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [h1, JacobianRankCriterion.ker_aeval_dehomogenized _ _ (Y.x_ne b), Ideal.span_le]
    rintro G hG
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hG with rfl | ⟨⟨e, hG⟩, hx0⟩
    · simp [z, div_self hb]
    · rw [hzy, JacobianRankCriterion.aeval_smul_of_is_homogeneous10 hG, hy G e hG hx0, mul_zero]
  let χ : Y.chart2 b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
    (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
  have hχ : ∀ p, χ (π p) = aeval z p := by
    intro p
    have : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p) = Ideal.Quotient.mk _ p := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    change Ideal.Quotient.liftₐ _ (aeval z) hle
      ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π p)) = _
    rw [this]
    rfl
  refine ⟨χ, fun P w hw => ?_⟩
  have : w = π P := Subtype.ext (hw.trans (hPiAeval P).symm)
  rw [this, hχ]

theorem aeval_eq_coord_pow_mul_chart_eval (Y : ImportedModel k K) {y : Fin (Y.M + 1) → ℂ} {b : Fin (Y.M + 1)}
    (hb : y b ≠ 0) {φ : Y.chart2 b →ₐ[k] ℂ}
    (hφ : ∀ (P : MvPolynomial (Fin (Y.M + 1)) k) (w : Y.chart2 b),
      (w : K) = aeval (fun i => Y.x i / Y.x b) P → φ w = aeval (fun i => y i / y b) P)
    {F : MvPolynomial (Fin (Y.M + 1)) k} {e : ℕ} (hF : F.IsHomogeneous e) (w : Y.chart2 b)
    (hw : (w : K) = aeval Y.x F / Y.x b ^ e) : aeval y F = y b ^ e * φ w := by
  have hDivEq2 : ∀ {L : Type} [Field L] [Algebra k L] (v : Fin (Y.M + 1) → L),
      aeval (fun i => v i / v b) F = (v b)⁻¹ ^ e * aeval v F := by
    intro L _ _ v
    have : (fun i => v i / v b) = (v b)⁻¹ • v := by
      funext i
      simp [div_eq_inv_mul]
    rw [this, JacobianRankCriterion.aeval_smul_of_is_homogeneous10 hF]
  have hw' : (w : K) = aeval (fun i => Y.x i / Y.x b) F := by
    rw [hw, hDivEq2, inv_pow, div_eq_inv_mul]
  rw [hφ F w hw', hDivEq2, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb, one_pow, one_mul]

theorem exists_localization_eval_extension (Y : ImportedModel k K) {b : Fin (Y.M + 1)} (φ : Y.chart2 b →ₐ[k] ℂ)
    (q : PrimeSpectrum (Y.chart2 b)) (hq : RingHom.ker φ ≤ q.asIdeal) :
    ∃ ψ : localSubring2 Y b q →+* ℂ, ∀ w : Y.chart2 b,
      ψ ⟨w, mem_localRing_of_mem_chart Y b q w.2⟩ = φ w := by
  classical
  have hNonzero : ∀ s : Y.chart2 b, s ∉ q.asIdeal → φ s ≠ 0 := fun s hs h0 =>
    hs (hq ((RingHom.mem_ker).2 h0))
  have key : ∀ (v : K) (s s' a a' : Y.chart2 b), s ∉ q.asIdeal → s' ∉ q.asIdeal →
      (s : K) * v = a → (s' : K) * v = a' → φ a / φ s = φ a' / φ s' := by
    intro v s s' a a' hs hs' ha ha'
    have h : a * s' = a' * s := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, ← ha, ← ha']
      ring
    rw [div_eq_div_iff (hNonzero s hs) (hNonzero s' hs'), ← map_mul, ← map_mul, h]
  have hmem : ∀ v : localSubring2 Y b q, ∃ s : Y.chart2 b, s ∉ q.asIdeal ∧ (s : K) * v ∈ Y.chart2 b :=
    fun v => v.2
  choose s hs ha using hmem
  have hVal2 : ∀ (v : localSubring2 Y b q) (t c : Y.chart2 b), t ∉ q.asIdeal → (t : K) * v = c →
      φ ⟨_, ha v⟩ / φ (s v) = φ c / φ t := fun v t c ht hc =>
    key v (s v) t ⟨_, ha v⟩ c (hs v) ht rfl hc
  have h1 : (1 : Y.chart2 b) ∉ q.asIdeal := q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top
  refine ⟨{ toFun := fun v => φ ⟨_, ha v⟩ / φ (s v)
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_ }, ?_⟩
  · rw [hVal2 1 1 1 h1 (by simp), map_one, div_one]
  · intro v u
    have hsu : s v * s u ∉ q.asIdeal := fun h =>
      (q.isPrime.mem_or_mem h).elim (hs v) (hs u)
    rw [hVal2 (v * u) (s v * s u) (⟨_, ha v⟩ * ⟨_, ha u⟩) hsu (by
      simp only [Subalgebra.coe_mul, Subring.coe_mul]; ring)]
    rw [map_mul, map_mul, mul_div_mul_comm]
  · rw [hVal2 0 1 0 h1 (by simp), map_zero, zero_div]
  · intro v u
    have hsu : s v * s u ∉ q.asIdeal := fun h =>
      (q.isPrime.mem_or_mem h).elim (hs v) (hs u)
    rw [hVal2 (v + u) (s v * s u) (s u * ⟨_, ha v⟩ + s v * ⟨_, ha u⟩) hsu (by
      simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subring.coe_add]; ring)]
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (hNonzero _ (hs v)) (hNonzero _ (hs u))]
    ring
  · intro w
    change φ ⟨_, ha _⟩ / φ (s _) = φ w
    rw [hVal2 _ 1 w h1 (by simp), map_one, div_one]

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
