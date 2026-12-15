/- Reading edition
Under the stated geometric and algebraic hypotheses, shows that a function transcendental
over the section ratio field prevents the divisor from being big.
-/

module
public import P.Arithmetic.V.ValuationBoundsForTwistedSections
public import P.Arithmetic.I.IndependentSectionsTimesPowers
public import P.Arithmetic.A.AtlasTranscendenceAndFiniteGeneration

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.BigByReduction
open ArithmeticCore.Complete2 ArithmeticCore.Complete2.Variety2 ArithmeticCore.V Module

variable {k : Type} [Field k] {V : Variety2 k}

variable [NumberField k]

theorem not_big_of_transcendental_over_ratios (hP : BoundedFunctionsDimBound) (hE : FiniteAtlasExistence) (hD :
    DualBasisAndAlgebraicRelations) (hC : ValuativeCenterExists)
    (A : V.Divisor2) {y : V.K} (hy : Transcendental (sectionRatioField A) y) : ¬ A.IsBig2 := by
  rintro ⟨c, hc, hZeros⟩
  obtain ⟨q, s, 𝒜, -, hExpandEq⟩ := hE k V Unit fun _ => A
  choose a ha using hExpandEq ()
  obtain ⟨C, hC2⟩ := hP k V.K (Fin (q + 1) ⊕ Unit) V.dim 𝒜.τ
    (Sum.elim (fun i => (a i)⁻¹) fun _ : Unit => y)
    (atlas_is_transcendence_basis hD 𝒜) (function_field_fg_of_atlas 𝒜)
  set n := V.dim
  obtain ⟨m, hDecomp3, hmM⟩ :=
    (hZeros.and_eventually (Filter.eventually_ge_atTop (⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1))).exists
  rw [span_sections_eq_regular_functions] at hDecomp3
  have hm : 0 < m := by omega
  have hMBound2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < c * (m : ℝ) ^ n := by positivity
  have hfin : 0 < finrank k (boundedPoleSubmodule A m) := by exact_mod_cast hpos.trans_le hDecomp3
  have := Module.finite_of_finrank_pos hfin
  set h := finrank k (boundedPoleSubmodule A m)
  let f : Fin h → V.K := fun i => (Module.finBasis k (boundedPoleSubmodule A m) i : V.K)
  have hf : LinearIndependent k f :=
    (Module.finBasis k (boundedPoleSubmodule A m)).linearIndependent.map' (boundedPoleSubmodule A m).subtype
      (Submodule.ker_subtype _)
  have hs : ∀ i, A.PoleOrderAtMost m (f i) := fun i => (Module.finBasis k (boundedPoleSubmodule A m) i).2
  have hind := linear_independent_pow_mul_sections A hm f hf hs hy
  have hbound := hC2 (2 * m) ((m + 1) * h)
    ((fun p : Fin (m + 1) × Fin h => y ^ (p.1 : ℕ) * f p.2) ∘ finProdFinEquiv.symm)
    (hind.comp _ finProdFinEquiv.symm.injective)
    fun j => isValuativelyBounded_pow_mul A hC 𝒜.U 𝒜.covers a ha y
      (Nat.lt_succ_iff.mp (finProdFinEquiv.symm j).1.2) (hs _)
  have hUniformBound6 : ((m : ℝ) + 1) * h ≤ C * (2 * m + 1) ^ n := by exact_mod_cast hbound
  have h3 : ((2 : ℝ) * m + 1) ^ n ≤ 3 ^ n * (m : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have key : c * ((m : ℝ) + 1) ≤ C * 3 ^ n := by
    have h1 : c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (C * 3 ^ n) * (m : ℝ) ^ n := by
      calc c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (h : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hDecomp3 (by positivity)
        _ = ((m : ℝ) + 1) * h := mul_comm _ _
        _ ≤ C * (2 * m + 1) ^ n := hUniformBound6
        _ ≤ C * (3 ^ n * (m : ℝ) ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (C * 3 ^ n) * (m : ℝ) ^ n := by ring
    nlinarith
  have hceil : (C : ℝ) * 3 ^ n / c < m := by
    have := Nat.le_ceil ((C : ℝ) * 3 ^ n / c)
    have hM : ((⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmM
    push_cast at hM
    linarith
  rw [div_lt_iff₀ hc] at hceil
  nlinarith

end ArithmeticCore.Complete2.BigByReduction
