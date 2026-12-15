/- Reading edition
Establishes reindexing identities for lattices, symplectic pairings and theta
characteristics, then derives theta arithmetic compatibility under representation and
inertia hypotheses.
-/

import P.AdditionalResults.T.ThetaTranslationAndProductRealization
import P.AdditionalResults.R.RationalConjugateThetaCoordinates
import P.AdditionalResults.A.AlgebraicNumbersAsRationalClosure

open Module Matrix Transcendence.K Torsion5 Jacobian2
open AbelianVarietyArithmetic hiding AlgNumbers
open AlgebraicNumberField (AlgNumbers)
open scoped InnerProductSpace
noncomputable section
namespace diagonalEqualizer

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : ComplexSubfield} [NumberField M] {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers}
section
variable (q : n ≃ n')

def compPair (a : V n') : V n := (a.1 ∘ q, a.2 ∘ q)

def reindexRat : RatCharSpace n' →ₗ[ℚ] RatCharSpace n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem eval_symm_cancel (a : V n) : compPair q (compPair q.symm a) = a := by ext <;> simp [compPair]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem reindex_rat_symm_cancel (a : RatCharSpace n) : reindexRat q (reindexRat q.symm a) = a := by ext <;> simp [reindexRat]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem reindex_rat_mem_lattice {a : RatCharSpace n'} (h : a ∈ intLattice n') : reindexRat q a ∈ intLattice n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem sym_reindex (a b : V n') : sym (compPair q a) (compPair q b) = sym a b := by
  simp only [sym, compPair, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem rat_pairing_reindex (a b : RatCharSpace n') : hyPolar (reindexRat q a) (reindexRat q b) = hyPolar a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q) (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrix_mulVec_comp (Ω : Matrix n' n' ℂ) (x : n' → ℂ) : Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem period_map_reindex (Ω : Matrix n' n' ℂ) (a : V n') : remaining_condition (Ω.submatrix q q) (compPair q a) = remaining_condition Ω a ∘ q :=
  congrArg (· + hcLe2 a.2 ∘ q) (submatrix_mulVec_comp q Ω (hcLe2 a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem dot_period_map_reindex (Ω : Matrix n' n' ℂ) (a : V n') :
    hcLe2 (compPair q a).1 ⬝ᵥ remaining_condition (Ω.submatrix q q) (compPair q a) = hcLe2 a.1 ⬝ᵥ remaining_condition Ω a := by
  rw [period_map_reindex]
  exact comp_equiv_dotProduct_comp_equiv (hcLe2 a.1) (remaining_condition Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem theta_char_reindex (Ω : Matrix n' n' ℂ) (a : V n') : thetaChar (Ω.submatrix q q) (compPair q a) = thetaChar Ω a := by
  rw [thetaChar, thetaChar, dot_period_map_reindex, period_map_reindex]
  congr 1
  unfold Transcendence.K.doubleLowerThreshold
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg ex ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (remaining_condition Ω a ∘ q)) (submatrix_mulVec_comp q Ω fun i => (l i : ℂ))

theorem siegel_reindex (h : CellAssignment Ω') : CellAssignment (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem coefficient_space_reindex {F : V n' → ℂ} (h : coefficientSpace Ω' (intLattice n') F) :
    coefficientSpace (Ω'.submatrix q q) (intLattice n) fun a => F (compPair q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = compPair q x := ⟨_, (eval_symm_cancel q a).symm⟩
    have := eval_symm_cancel q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, dot_period_map_reindex, f2]
    rw [period_map_reindex]
    congr 2
    funext i
    simp
  · refine (s _ (reindex_rat_mem_lattice q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (compPair q.symm a)
    simp only [translateWitt, Pi.smul_apply] at this ⊢
    rw [← this, ← sym_reindex q.symm]
    rfl

end

theorem exists_conjugate_theta_data (h : CellAssignment Ω) (σ : RingAut ℂ) : ∃ Ω' F, CellAssignment Ω' ∧ coefficientSpace Ω' (intLattice n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : RatCharSpace n →ₗ[ℚ] RatCharSpace n, (∀ l ∈ intLattice n, U l ∈ intLattice n) ∧ ∀ a, N • a ∈ intLattice n →
      σ (thetaChar Ω (withTensor a)) = F (withTensor (U a)) ∧
        ∀ b, N • b ∈ intLattice n → σ (ex (hyPolar a b : ℚ)) = ex (hyPolar (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ := Jacobian2.J.exists_rational_conjugate_theta (siegel_reindex q.symm h) σ
  refine ⟨_, _, siegel_reindex q s, coefficient_space_reindex q f, fun N hN => ?_⟩
  obtain ⟨U, u1, hLeMul3⟩ := k N hN
  have m : ∀ a, N • a ∈ intLattice n → N • reindexRat q.symm a ∈ intLattice _ := fun a ha => by
    rw [← map_nsmul]
    exact reindex_rat_mem_lattice _ ha
  refine ⟨reindexRat q ∘ₗ U ∘ₗ reindexRat q.symm, fun l hl => reindex_rat_mem_lattice _ (u1 _ (reindex_rat_mem_lattice _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← theta_char_reindex q.symm]
    refine (hLeMul3 _ (m a ha)).1.trans (congrArg F ?_)
    exact (eval_symm_cancel q.symm _).symm
  · rw [← rat_pairing_reindex q.symm, (hLeMul3 _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, rat_pairing_reindex]

theorem theta_arithmetic_of_inertia_fixed {c : ℂ} {θ : RatCharSpace n → AlgNumbers} {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)}
    (h : termModel e Ω c ε θ) (k : Jacobian2.Lw ε θ Φ)
    (u : ∃ m, ∀ g : absoluteGaloisGroup M, InertiaAbove m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    AlgebraicAbsoluteValue ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (exists_nonzero_half_translate h 0).choose_spec
  refine ⟨fun r hr => AbstractTheta.transfer5 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.exceptionRateNNReal] using complex_theta_system h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable AlgNumbers := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgNumbers).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_complex_aut_of_embeddings e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, hCombined3⟩ := exists_conjugate_theta_data h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [translateWitt, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (hCombined3 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.exceptionRateNNReal, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end diagonalEqualizer

end
