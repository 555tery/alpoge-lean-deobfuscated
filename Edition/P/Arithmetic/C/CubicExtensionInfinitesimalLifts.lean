/- Reading edition
Constructs square-zero lifts of a cubic field extension that prescribe arbitrary
infinitesimal changes of the two underlying polynomial variables.
-/

module

public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial

namespace GenericCubicCoverExists

theorem bivariate_ring_hom_ext {S : Type*} [Semiring S] {g h : BivariateRatPolynomial →+* S} (h₁ : g (C X) = h (C X))
    (h₂ : g X = h X) : g = h := by
  refine Polynomial.ringHom_ext (fun c => ?_) h₂
  have : g.comp C = h.comp C :=
    Polynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
      ((g.comp C).comp C) ((h.comp C).comp C)) q) h₁
  exact RingHom.congr_fun this c

section Dual

variable (g : E[X])

abbrev squareZeroFstHom : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) →+* AdjoinRoot g :=
  (TrivSqZeroExt.fstHom (AdjoinRoot g) (AdjoinRoot g) (AdjoinRoot g)).toRingHom

def binaryInfinitesimalLift (α β : AdjoinRoot g) : BivariateRatPolynomial →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  eval₂RingHom (eval₂RingHom ((TrivSqZeroExt.inlHom _ _).comp
      ((AdjoinRoot.of g).comp ((algebraMap BivariateRatPolynomial E).comp (algebraMap ℚ BivariateRatPolynomial))))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι (C X))) + TrivSqZeroExt.inr α))
    (TrivSqZeroExt.inl (AdjoinRoot.of g (ι X)) + TrivSqZeroExt.inr β)

theorem binary_infinitesimal_lift_fst (α β : AdjoinRoot g) (m : BivariateRatPolynomial) :
    (binaryInfinitesimalLift g α β m).fst = AdjoinRoot.of g (ι m) := by
  have : (squareZeroFstHom g).comp (binaryInfinitesimalLift g α β) = (AdjoinRoot.of g).comp (algebraMap BivariateRatPolynomial E) :=
    bivariate_ring_hom_ext (by simp [binaryInfinitesimalLift, ι]) (by simp [binaryInfinitesimalLift, ι])
  exact RingHom.congr_fun this m

variable [Fact (Irreducible g)]

theorem is_unit_binary_infinitesimal_lift (α β : AdjoinRoot g) (m : nonZeroDivisors BivariateRatPolynomial) :
    IsUnit (binaryInfinitesimalLift g α β m) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, binary_infinitesimal_lift_fst, isUnit_iff_ne_zero]
  exact (map_ne_zero_iff _ (AdjoinRoot.of g).injective).2
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors m.2)

def fractionInfinitesimalLift (α β : AdjoinRoot g) : E →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  IsLocalization.lift (M := nonZeroDivisors BivariateRatPolynomial) (is_unit_binary_infinitesimal_lift g α β)

theorem fraction_infinitesimal_lift_fst (α β : AdjoinRoot g) (e : E) : (fractionInfinitesimalLift g α β e).fst = AdjoinRoot.of g e := by
  have : (squareZeroFstHom g).comp (fractionInfinitesimalLift g α β) = AdjoinRoot.of g :=
    IsLocalization.ringHom_ext (nonZeroDivisors BivariateRatPolynomial) (RingHom.ext fun m => by
      simp [fractionInfinitesimalLift, IsLocalization.lift_eq, binary_infinitesimal_lift_fst, ι])
  exact RingHom.congr_fun this e

instance instCharZeroAdjoinRoot : CharZero (AdjoinRoot g) :=
  charZero_of_injective_ringHom (AdjoinRoot.of g).injective

def liftedCubeRoot (u : E) (α β : AdjoinRoot g) : TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g) :=
  TrivSqZeroExt.inl (AdjoinRoot.root g) +
    TrivSqZeroExt.inr ((fractionInfinitesimalLift g α β u).snd / (3 * AdjoinRoot.root g ^ 2))

theorem eval_lifted_cube_root_eq_zero (u : E) (hu : u ≠ 0) (hg : g = X ^ 3 - C u) (α β : AdjoinRoot g) :
    g.eval₂ (fractionInfinitesimalLift g α β) (liftedCubeRoot g u α β) = 0 := by
  have key : (X ^ 3 - C u : E[X]).eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) = 0 := by
    rw [← hg]; exact AdjoinRoot.eval₂_root g
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at key
  have hs : AdjoinRoot.root g ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), eq_comm, map_eq_zero_iff _ (AdjoinRoot.of g).injective] at key
    exact hu key
  rw [congrArg (fun q : E[X] => q.eval₂ (fractionInfinitesimalLift g α β) (liftedCubeRoot g u α β)) hg]
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
  ext
  · simp [liftedCubeRoot, fraction_infinitesimal_lift_fst, key]
  · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_pow, liftedCubeRoot, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, add_zero, zero_add, TrivSqZeroExt.snd_zero, smul_eq_mul, nsmul_eq_mul]
    rw [show Nat.pred 3 = 2 from rfl]
    field_simp
    ring

end Dual

theorem shifted_polynomial_ratio_ne_zero (f : BivariateRatPolynomial) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    ι (f - C (C a)) / ι (f - C (C b)) ≠ 0 := by
  have hpos : 0 < f.degree := natDegree_pos_iff_degree_pos.1 hd
  have hNonzero : ∀ c : ℚ, ι (f - C (C c)) ≠ 0 := fun c => by
    refine (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).2 ?_
    exact (hm.sub_of_left (lt_of_le_of_lt degree_C_le hpos)).ne_zero
  exact div_ne_zero (hNonzero a) (hNonzero b)

theorem exists_cubic_infinitesimal_lifts (f : BivariateRatPolynomial) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree)
    (g : E[X]) [Fact (Irreducible g)] (hg : g = X ^ 3 - C (ι (f - C (C a)) / ι (f - C (C b)))) :
    ∃ Ψ : AdjoinRoot g → AdjoinRoot g →
        AdjoinRoot g →+* TrivSqZeroExt (AdjoinRoot g) (AdjoinRoot g),
      (∀ α β z, (Ψ α β z).fst = z) ∧ (∀ α β, (Ψ α β (AdjoinRoot.of g (ι (C X)))).snd = α) ∧
        ∀ α β, (Ψ α β (AdjoinRoot.of g (ι X))).snd = β := by
  set u := ι (f - C (C a)) / ι (f - C (C b))
  have hu : u ≠ 0 := shifted_polynomial_ratio_ne_zero f a b hm hd
  refine ⟨fun α β =>
    AdjoinRoot.lift (fractionInfinitesimalLift g α β) (liftedCubeRoot g u α β) (eval_lifted_cube_root_eq_zero g u hu hg α β),
    fun α β z => ?_, fun α β => ?_, fun α β => ?_⟩
  · induction z using AdjoinRoot.induction_on with
    | ih p =>
      rw [AdjoinRoot.lift_mk]
      change squareZeroFstHom g _ = _
      rw [hom_eval₂, ← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
      congr 1
      · exact RingHom.ext fun e => fraction_infinitesimal_lift_fst g α β e
      · simp [liftedCubeRoot]
  · simp [AdjoinRoot.lift_of, fractionInfinitesimalLift, IsLocalization.lift_eq, binaryInfinitesimalLift, ι]
  · simp [AdjoinRoot.lift_of, fractionInfinitesimalLift, IsLocalization.lift_eq, binaryInfinitesimalLift, ι]

end GenericCubicCoverExists

end ArithmeticCore.Deduction2.RationalValues2
