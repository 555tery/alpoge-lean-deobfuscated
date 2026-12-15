/- Reading edition
Studies algebras presented by v² + h(x)v = f(x), building the explicit two-generator
presentation, proving reducedness and formal unramifiedness under nondegeneracy, and
constructing a dualising unramified derivation.
-/

import P.SurfaceInequalities.H.HyperellipticModelReductionStatements

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.Surfaces
open SmoothCurveData hiding X
open Polynomial KaehlerDifferential
open scoped TensorProduct

structure IsBoundedPlanePresentation {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (h f : R[X]) (x v : B) : Prop where
  rep : ∀ b, ∃ p q : R[X], b = aeval x p + aeval x q * v
  uniq : ∀ {p q : R[X]}, aeval x p + aeval x q * v = 0 → p = 0 ∧ q = 0
  eq : v ^ 2 + aeval x h * v = aeval x f

theorem IsBoundedPlanePresentation.is_reduced_of_discriminant_ne_zero {k B : Type} [Field k] [CommRing B] [Algebra k B] {h f : k[X]} {x v : B} (H : IsBoundedPlanePresentation h f x v)
    (h0 : h ^ 2 + 4 * f ≠ 0) : IsReduced B := by
  rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
  intro z hz
  obtain ⟨P, Q, rfl⟩ := H.rep z
  obtain ⟨h1, h2⟩ := H.uniq (p := P ^ 2 + Q ^ 2 * f) (q := Q * (2 * P - Q * h)) (by
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat]
    linear_combination hz - aeval x Q ^ 2 * H.eq)
  have hQ : Q = 0 := by
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · have : Q ^ 2 * (h ^ 2 + 4 * f) = 0 := by linear_combination 4 * h1 - (2 * P + Q * h) * h3
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right h0)
  subst hQ
  have hP : P = 0 := by simpa using h1
  simp [hP]

abbrev evalPolynomial2 {k : Type} [Field k] (h f : k[X]) : k[X][X] := X ^ 2 + C h * X - C f

theorem adjoin_root_is_presentation {k : Type} [Field k] (h f : k[X]) :
    IsBoundedPlanePresentation h f (AdjoinRoot.of (evalPolynomial2 h f) X) (AdjoinRoot.root (evalPolynomial2 h f)) := by
  have hm : (evalPolynomial2 h f).Monic := by unfold evalPolynomial2; monicity!
  have hd : (evalPolynomial2 h f).degree = 2 := by unfold evalPolynomial2; compute_degree!
  have ev : ∀ p : k[X], aeval (AdjoinRoot.of (evalPolynomial2 h f) X) p = AdjoinRoot.of (evalPolynomial2 h f) p := fun p => by
    rw [← AdjoinRoot.algebraMap_eq, Polynomial.aeval_algebraMap_apply, aeval_X_left_apply]
  refine ⟨fun z => ?_, fun {P Q} e => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    have h1 : (g %ₘ evalPolynomial2 h f).degree ≤ 1 := Order.le_of_lt_succ (hd ▸ degree_modByMonic_lt g hm :)
    refine ⟨(g %ₘ evalPolynomial2 h f).coeff 0, (g %ₘ evalPolynomial2 h f).coeff 1, ?_⟩
    have e1 : AdjoinRoot.mk (evalPolynomial2 h f) g = AdjoinRoot.mk (evalPolynomial2 h f) (g %ₘ evalPolynomial2 h f) := by
      conv_lhs => rw [← modByMonic_add_div g (evalPolynomial2 h f)]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [e1, ev, ev]
    conv_lhs => rw [eq_X_add_C_of_degree_le_one h1]
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    ring
  · rw [ev, ev] at e
    have e' : AdjoinRoot.mk (evalPolynomial2 h f) (C P + C Q * X) = 0 := by
      simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using e
    rw [AdjoinRoot.mk_eq_zero] at e'
    have h0 : C P + C Q * X = 0 := by
      refine eq_zero_of_dvd_of_degree_lt e' ?_
      rw [hd, add_comm]; exact degree_linear_lt
    exact ⟨by simpa using congrArg (coeff · 0) h0, by simpa using congrArg (coeff · 1) h0⟩
  · have := AdjoinRoot.mk_self (f := evalPolynomial2 h f)
    rwa [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C, sub_eq_zero, ← ev h,
      ← ev f] at this

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {h f : R[X]} {x v : B}

def rel (h f : R[X]) : MvPolynomial (Fin 2) R :=
  .X 0 ^ 2 + aeval (MvPolynomial.X 1) h * .X 0 - aeval (MvPolynomial.X 1) f

theorem aeval_pair_aeval_second_var (x v : B) (p : R[X]) :
    MvPolynomial.aeval ![v, x] (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) p) = aeval x p := by
  rw [← Polynomial.aeval_algHom_apply]; simp

theorem aeval_rel_eq_zero2 (e : v ^ 2 + aeval x h * v = aeval x f) : MvPolynomial.aeval ![v, x] (rel h f) = 0 := by
  simp only [rel, map_sub, map_add, map_mul, map_pow, aeval_pair_aeval_second_var]
  simp [e]

theorem IsBoundedPlanePresentation.aeval_surjective (H : IsBoundedPlanePresentation h f x v) : Function.Surjective (MvPolynomial.aeval (R := R) ![v, x]) := by
  intro b
  obtain ⟨p, q, rfl⟩ := H.rep b
  refine ⟨aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0, ?_⟩
  simp only [map_add, map_mul, aeval_pair_aeval_second_var]
  simp

theorem reduce (h f : R[X]) (g : MvPolynomial (Fin 2) R) : ∃ p q : R[X],
    g - (aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0) ∈ Ideal.span {rel h f} := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨p, q, h⟩ := hf
    obtain ⟨p', q', h'⟩ := hg
    refine ⟨p + p', q + q', ?_⟩
    convert add_mem h h' using 1
    simp only [map_add]; ring
  | mul_X g n hf =>
    obtain ⟨p, q, e⟩ := hf
    fin_cases n
    · refine ⟨q * f, p - q * h, ?_⟩
      have hr : rel h f ∈ Ideal.span {rel h f} := Ideal.subset_span rfl
      convert add_mem (Ideal.mul_mem_right (MvPolynomial.X 0) _ e)
        (Ideal.mul_mem_left _ (aeval (MvPolynomial.X 1) q) hr) using 1
      simp only [rel, map_mul, map_sub]; simp; ring
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩
      convert Ideal.mul_mem_right (MvPolynomial.X 1) _ e using 1
      simp only [map_mul]; simp; ring

theorem IsBoundedPlanePresentation.ker_aeval_eq_span_rel (H : IsBoundedPlanePresentation h f x v) :
    RingHom.ker (MvPolynomial.aeval (R := R) ![v, x]) = Ideal.span {rel h f} := by
  have hk : Ideal.span {rel h f} ≤ RingHom.ker (MvPolynomial.aeval (R := R) ![v, x]) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact aeval_rel_eq_zero2 H.eq
  refine le_antisymm (fun g hg => ?_) hk
  obtain ⟨p, q, e⟩ := reduce h f g
  have h0 := hk e
  rw [RingHom.mem_ker] at hg h0
  rw [map_sub, hg, zero_sub, neg_eq_zero] at h0
  simp only [map_add, map_mul, aeval_pair_aeval_second_var] at h0
  obtain ⟨rfl, rfl⟩ := H.uniq (by simpa using h0)
  simpa using e

def IsBoundedPlanePresentation.exists_decomp2 (H : IsBoundedPlanePresentation h f x v) : Algebra.Presentation R B (Fin 2) (Fin 1) where
  toGenerators := Algebra.Generators.ofSurjective ![v, x] H.aeval_surjective
  relation := fun _ => rel h f
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val, Set.range_const]
    exact H.ker_aeval_eq_span_rel.symm

theorem IsBoundedPlanePresentation.lift (H : IsBoundedPlanePresentation h f x v) {T : Type} [CommRing T] [Algebra R T] {x' v' : T}
    (e : v' ^ 2 + aeval x' h * v' = aeval x' f) : ∃ ψ : B →ₐ[R] T, ψ x = x' ∧ ψ v = v' := by
  let ψ : B →ₐ[R] T := (Ideal.Quotient.liftₐ (RingHom.ker (MvPolynomial.aeval (R := R) ![v, x]))
    (MvPolynomial.aeval ![v', x']) (fun q hq => by
      rw [H.ker_aeval_eq_span_rel, Ideal.mem_span_singleton] at hq
      obtain ⟨c, rfl⟩ := hq
      rw [map_mul, aeval_rel_eq_zero2 e, zero_mul])).comp (Ideal.quotientKerAlgEquivOfSurjective H.aeval_surjective).symm.toAlgHom
  have k : ∀ q, ψ (MvPolynomial.aeval ![v, x] q) = MvPolynomial.aeval ![v', x'] q := fun q => by
    have e : MvPolynomial.aeval ![v, x] q =
      Ideal.quotientKerAlgEquivOfSurjective H.aeval_surjective (Ideal.Quotient.mk _ q) := rfl
    simp only [ψ, AlgHom.comp_apply, e]
    erw [AlgEquiv.symm_apply_apply]
    rfl
  exact ⟨ψ, by simpa using k (.X 1), by simpa using k (.X 0)⟩

theorem IsBoundedPlanePresentation.is_reduced_fibre_of_monic_discriminant (H : IsBoundedPlanePresentation h f x v) (hm : (h ^ 2 + 4 * f).Monic) (k : Type) [Field k] [Algebra R k] :
    IsReduced (k ⊗[R] B) := by
  have H' := adjoin_root_is_presentation (h.map (algebraMap R k)) (f.map (algebraMap R k))
  have := H'.is_reduced_of_discriminant_ne_zero (by simpa using (hm.map (algebraMap R k)).ne_zero)
  have e := H'.eq
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at e
  obtain ⟨ψ, h1, h2⟩ := H.lift e
  obtain ⟨χ, h3, h4⟩ := H'.lift (T := k ⊗[R] B) (x' := Algebra.TensorProduct.includeRight (R := R) x)
    (v' := Algebra.TensorProduct.includeRight (R := R) v) (by
      rw [aeval_map_algebraMap, aeval_map_algebraMap, aeval_algHom_apply, aeval_algHom_apply, ← H.eq]
      simp only [map_add, map_mul, map_pow])
  let Ψ : k ⊗[R] B →ₐ[k] _ := Algebra.TensorProduct.lift (Algebra.ofId k _) ψ (fun _ _ => Commute.all _ _)
  have e' : χ.comp Ψ = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun b => ?_)
    obtain ⟨p, q, rfl⟩ := H.rep b
    simp only [map_add, map_mul, ← aeval_algHom_apply]
    simp [Ψ, h1, h2, h3, h4]
  refine isReduced_of_injective Ψ fun s t e => ?_
  have := congrArg χ e
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, e'] at this

def HasNondegenerateNodes (h f : R[X]) : Prop := ∀ (k : Type) [CommRing k] [IsDomain k] [Algebra R k] (x v : k),
  v ^ 2 + aeval x h * v = aeval x f → 2 * v + aeval x h = 0 → aeval x h.derivative * v = aeval x f.derivative →
    aeval x h.derivative ^ 2 - 2 * (aeval x h.derivative.derivative * v - aeval x f.derivative.derivative) ≠ 0

theorem hRootBound2 (hH : HasNondegenerateNodes h f) (rep : ∀ b, ∃ p q : R[X], b = aeval x p + aeval x q * v)
    (e1 : v ^ 2 + aeval x h * v = aeval x f) (e2 : 2 * v + aeval x h = 0)
    (e3 : aeval x h.derivative * v = aeval x f.derivative) : Algebra.FormallyUnramified R B := by
  have u : IsUnit (aeval x h.derivative ^ 2 - 2 * (aeval x h.derivative.derivative * v -
      aeval x f.derivative.derivative)) := by
    by_contra hu
    obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits hu
    let π := Ideal.Quotient.mkₐ R M
    refine hH (B ⧸ M) (π x) (π v) ?_ ?_ ?_ ?_ <;> simp only [aeval_algHom_apply]
    · simpa only [map_add, map_mul, map_pow] using congrArg π e1
    · simpa only [map_add, map_mul, map_ofNat, map_zero] using congrArg π e2
    · simpa only [map_mul] using congrArg π e3
    · have : π _ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hm
      simpa only [map_sub, map_mul, map_pow, map_ofNat] using this
  have d2 := congrArg (D R B) e2
  have d3 := congrArg (D R B) e3
  rw [two_mul, map_add, map_add, map_zero, Derivation.map_aeval] at d2
  rw [Derivation.leibniz, Derivation.map_aeval, Derivation.map_aeval] at d3
  have hxBound3 : D R B x = 0 := u.smul_eq_zero.1 (by
    linear_combination (norm := module) aeval x h.derivative • d2 - (2 : B) • d3)
  have coordWeight : D R B v = 0 := u.smul_eq_zero.1 (by
    linear_combination (norm := module) aeval x h.derivative • d3 -
      (aeval x h.derivative.derivative * v - aeval x f.derivative.derivative) • d2)
  refine ⟨subsingleton_of_forall_eq 0 fun ω => ?_⟩
  have : Submodule.span B (Set.range (D R B)) ≤ ⊥ := Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨p, q, rfl⟩ := rep b
    simp [Derivation.map_aeval, hxBound3, coordWeight])
  exact this (span_range_derivation R B ▸ Submodule.mem_top)

theorem IsBoundedPlanePresentation.exists_dualising_nodal_derivation2 (hIndexJ : WeightedCopyFamily.JacobianDerivationExists) (H : IsBoundedPlanePresentation h f x v) (hH : HasNondegenerateNodes h f) :
    ∃ δ : Derivation R B B, δ x = -(2 * v + aeval x h) ∧ IsDualising2 δ ∧ IsNodal2 δ := by
  obtain ⟨δ, hδ⟩ := hIndexJ R B 1 H.exists_decomp2
  have hDeltaPos : ∀ p, δ (MvPolynomial.aeval ![v, x] p) =
      MvPolynomial.aeval ![v, x] (jacobianDet2 (fun _ : Fin 1 => rel h f) p) := hδ
  have jac : ∀ p, jacobianDet2 (fun _ : Fin 1 => rel h f) p = MvPolynomial.pderiv 0 p *
      (aeval (MvPolynomial.X 1) h.derivative * .X 0 - aeval (MvPolynomial.X 1) f.derivative) -
        MvPolynomial.pderiv 1 p * (2 * MvPolynomial.X 0 + aeval (MvPolynomial.X 1) h) := fun p => by
    unfold jacobianDet2
    rw [Matrix.det_fin_two]
    simp [rel, Derivation.map_aeval, MvPolynomial.pderiv_X, mul_comm]
  have hxBound3 := hDeltaPos (.X 1)
  have coordWeight := hDeltaPos (.X 0)
  simp only [jac, map_sub, map_mul, map_add, ← aeval_algHom_apply, map_ofNat] at hxBound3 coordWeight
  replace hxBound3 : δ x = -(2 * v + aeval x h) := by simpa [MvPolynomial.pderiv_X] using hxBound3
  replace coordWeight : δ v = aeval x h.derivative * v - aeval x f.derivative := by simpa [MvPolynomial.pderiv_X] using coordWeight
  refine ⟨δ, hxBound3, ⟨1, _, hδ⟩, ?_⟩
  let π := Ideal.Quotient.mkₐ R (Ideal.span (Set.range δ))
  have z : ∀ b, π (δ b) = 0 := fun b => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨b, rfl⟩)
  refine hRootBound2 (x := π x) (v := π v) hH (fun b => ?_) ?_ ?_ ?_ <;> simp only [aeval_algHom_apply]
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ b
    obtain ⟨p, q, rfl⟩ := H.rep b
    exact ⟨p, q, by rw [map_add, map_mul]⟩
  · simpa only [map_add, map_mul, map_pow] using congrArg π H.eq
  · simpa only [hxBound3, map_add, map_mul, map_ofNat, map_neg, neg_eq_zero] using z x
  · simpa only [coordWeight, map_sub, map_mul, sub_eq_zero] using z v

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2.Surfaces
