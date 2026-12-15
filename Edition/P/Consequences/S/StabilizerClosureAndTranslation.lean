/- Reading edition
Proves homogeneous components vanish at points where a polynomial vanishes on all nonzero
scalings, shows Zariski closure is translation compatible, and deduces that the stabilizer
of a generic point is closed.
-/

module
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField MvPolynomial importedLogForms Pointwise

namespace StabilizerClosureAndAvoidance
variable (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

theorem aeval_homogeneousComponent_eq_zero {E : Type} [Field E] [Infinite E] {n : ℕ}
    (h : MvPolynomial (Fin n) E) (z : Fin n → E) (hz : ∀ t : E, t ≠ 0 → aeval (t • z) h = 0) (d : ℕ) :
    aeval z (homogeneousComponent d h) = 0 := by
  classical
  let c : ℕ → E := fun i => aeval z (homogeneousComponent i h)
  let f : Polynomial E := ∑ i ∈ Finset.range (h.totalDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {t : E | t ≠ 0}) ?_ ?_
    · intro t ht
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot, f, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hz t ht]
      conv_rhs => rw [← sum_homogeneousComponent h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 (homogeneousComponent_isHomogeneous i h), mul_comm]
    · exact Set.infinite_of_finite_compl ((Set.finite_singleton (0 : E)).subset fun t ht => by simpa using ht)
  by_cases hd : d ≤ h.totalDegree
  · have := congrArg (fun g => Polynomial.coeff g d) hf
    simpa [f, c, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem aeval_eq_zero_iff_of_has_coords3 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.RationalPoint2 M}
    {x y : Fin (S.r + 1) → M} (hx : P.Has2 x) (hy : P.Has2 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.exists_finite_approx_smul hy
  rw [SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem const_self3 (c : S.G.RationalPoint2 S.E) : S.const S.E c = c := by
  have := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (RationalPoint2.has_rep c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact RationalPoint2.Has2.ext this (RationalPoint2.has_rep c)

theorem zariskiClosure_translate {A : Set (S.G.RationalPoint2 S.E)} {δ : S.G.RationalPoint2 K} (h :
    S.zariskiDominated A δ) (b : S.G.RationalPoint2 S.E) :
    S.zariskiDominated ((· + b) '' A) (δ + S.const K b) := by
  intro q e hq hEvalZero
  have hEvalVanish : ∀ p ∈ A, aeval (p + b).1.rep q = 0 := fun p hp => hEvalZero _ ⟨p, hp, rfl⟩
  set y := (-b).1.rep
  have hyAux : (S.const K (-b)).Has2 fun l => algebraMap S.E K (y l) := by
    have := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (RationalPoint2.has_rep (-b))
    simpa [ProductCompatibility.const] using this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete K δ _ _ _ (RationalPoint2.has_rep δ) hyAux
  let g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    aeval (Sum.elim X fun m => C (y m)) (S.G.law j l)
  have hg : ∀ {M : Type} [CommRing M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (z : Fin (S.r + 1) → M) (l), aeval z (g l) = aeval (Sum.elim z fun m => algebraMap S.E M (y m)) (S.G.law j l) := by
    intro M _ _ _ _ z l
    have := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4
      ((aeval z : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] M).restrictScalars S.k)
      (Sum.elim X fun m => C (y m)) (S.G.law j l)
    refine this.symm.trans (congrArg (fun w => aeval w (S.G.law j l)) (funext fun s => ?_))
    cases s <;> simp
  have hBindVanishes : ∀ p ∈ A, ∀ t : S.E, t ≠ 0 → aeval (t • p.1.rep) (bind₁ g q) = 0 := by
    intro p hp t ht
    rw [aeval_bind₁]
    simp only [hg, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hw : ∃ l, aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) ≠ 0
    · obtain ⟨l, hl⟩ := hw
      have hs := S.G.sound S.E p (-b) _ _ ((RationalPoint2.has_rep p).smul ht) (RationalPoint2.has_rep (-b)) j l hl
      have hs' : (p + b).Has2 fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) := by
        rw [← sub_neg_eq_add]
        exact hs
      exact (aeval_eq_zero_iff_of_has_coords3 S (RationalPoint2.has_rep _) hs' hq).1 (hEvalVanish p hp)
    · push_neg at hw
      rw [show (fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l)) = 0 from funext hw]
      have h0 := SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq (0 : S.E) (p + b).1.rep
      rwa [zero_smul, hEvalVanish p hp, mul_zero] at h0
  have hδ : aeval δ.1.rep (bind₁ g q) = 0 := by
    rw [← sum_homogeneousComponent (bind₁ g q), map_sum]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous d _) fun p hp =>
      aeval_homogeneousComponent_eq_zero _ _ (hBindVanishes p hp) d
  rw [aeval_bind₁] at hδ
  simp only [hg] at hδ
  have hs := S.G.sound K δ _ _ _ (RationalPoint2.has_rep δ) hyAux j l₀ hjl
  have hs' : (δ + S.const K b).Has2 fun l =>
      aeval (Sum.elim δ.1.rep fun m => algebraMap S.E K (y m)) (S.G.law j l) := by
    rw [← sub_neg_eq_add, ← map_neg]
    exact hs
  exact (aeval_eq_zero_iff_of_has_coords3 S hs' (RationalPoint2.has_rep _) hq).1 hδ

theorem mem_stabilizer_of_specialises_translate {P : S.G.RationalPoint2 K} {u : S.G.RationalPoint2 S.E}
    (h : P.Specialises2 S.E (P + S.const K u)) : u ∈ S.specialisationStabilizer P := by
  rw [ProductCompatibility.mem_stabilizer_iff2]
  intro x hx
  have h2 := ProductCompatibility.SpecialisationLemmas.specialises_add_const S hx u
  rw [const_self3] at h2
  exact fun q e hq h0 => h2 q e hq (h q e hq h0)

end StabilizerClosureAndAvoidance

theorem stabilizer_closure_holds : StabilizerClosureAndAvoidance := by
  intro S K _ _ _ _ P _
  refine ⟨fun p hp => ?_, fun A U hA hU => ⟨fun p hp => hA.1 hp.1, ?_⟩⟩
  · rw [ProductCompatibility.mem_stabilizer_iff2]
    intro x hx
    have h1 := StabilizerClosureAndAvoidance.zariskiClosure_translate S hp x
    rw [StabilizerClosureAndAvoidance.const_self3] at h1
    have h2 : S.zariskiDominated (S.specialisations P) (p + x) := fun q e hq hEvalZero => h1 q e hq (by
      rintro s ⟨b, hb, rfl⟩
      exact hEvalZero _ (by show b + x ∈ S.specialisations P; rw [add_comm]; exact (S.mem_stabilizer_iff2 P b).1 hb x hx))
    rw [ProductCompatibility.locus_vanishing_iff_specialises] at h2
    rw [add_comm]
    exact h2
  · classical
    have key : ∀ u ∈ U, ∃ (g : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), g.IsHomogeneous e ∧
        (∀ p ∈ S.specialisations P, p + u ∈ S.specialisations P → aeval p.1.rep g = 0) ∧ aeval P.1.rep g ≠ 0 := by
      intro u hu
      by_contra hNonzero
      push_neg at hNonzero
      apply hU u hu
      apply StabilizerClosureAndAvoidance.mem_stabilizer_of_specialises_translate S
      have hDataZ : S.zariskiDominated {p | p ∈ S.specialisations P ∧ p + u ∈ S.specialisations P} P := fun q e hq hEvalZero =>
        hNonzero q e hq fun p hp hpu => hEvalZero p ⟨hp, hpu⟩
      have h1 := StabilizerClosureAndAvoidance.zariskiClosure_translate S hDataZ u
      rw [← ProductCompatibility.locus_vanishing_iff_specialises]
      exact fun q e hq hEvalZero => h1 q e hq (by rintro s ⟨p, hp, rfl⟩; exact hEvalZero _ hp.2)
    choose! g e hg hDepAux hgAux2 using key
    intro f d hf hEvalZero
    have hProdBound := hA.2 (f * ∏ u ∈ U, g u) (d + ∑ u ∈ U, e u)
      (hf.mul (IsHomogeneous.prod _ _ _ fun u hu => hg u hu)) (by
        intro p hp
        rw [map_mul, map_prod]
        by_cases hpAux2 : ∀ u ∈ U, p + u ∉ S.specialisations P
        · rw [hEvalZero p ⟨hp, hpAux2⟩, zero_mul]
        · push_neg at hpAux2
          obtain ⟨u, hu, hpu⟩ := hpAux2
          rw [Finset.prod_eq_zero hu (hDepAux u hu p (hA.1 hp) hpu), mul_zero])
    rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hProdBound
    rcases hProdBound with h | ⟨u, hu, h⟩
    · exact h
    · exact absurd h (hgAux2 u hu)

end ArithmeticResults.LogCotangent2
