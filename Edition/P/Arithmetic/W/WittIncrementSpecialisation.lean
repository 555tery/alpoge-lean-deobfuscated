/- Reading edition
Constructs a polynomial family of Witt vector increments and proves that specialising its
auxiliary coordinates recovers the original coefficients and preserves weighted submodule
bounds.
-/

import P.Arithmetic.D.DirectionalWittJetReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2.WittGroundRelation
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

abbrev AuxiliaryWittPolynomial2 (m : ℕ) (S ν κ : Type) [CommRing S] (A : Finset κ) : Type :=
  CoordPolynomial (CoordPolynomial S fun _ : ν × A => m + 1) fun _ : κ => m + 1

def formalDirectionalDerivative (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector p (CoordPolynomial S fun _ : ν × A => m + 1) :=
  WittVector.mk p fun j => if h : j < m + 1 then X ⟨(q, j), h⟩ else C ((derivJacobian p ρ x v A q).coeff j)

def coeffSpecialization (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (CoordPolynomial S fun _ : ν × A => m + 1) →ₐ[S] S :=
  aeval fun q => (derivJacobian p ρ x v A q.1.1).coeff q.1.2

def liftedLinearIncrement (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector p (AuxiliaryWittPolynomial2 m S ν κ A) :=
  ∑ a, WittVector.map (algebraMap S _) (v l a) * wittVariables p (fun _ : κ => m + 1) _ a

def formalWittSubstitution (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    CoordinateFamily p (σ ⊕ ν) (AuxiliaryWittPolynomial2 m S ν κ A) :=
  Sum.elim (fun s => liftedLinearIncrement v A (.inl s)) fun i =>
    (eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l) +
        liftedLinearIncrement v A l) (ρ i) -
      eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l)) (ρ i) -
      ∑ l, eval₂ (WittVector.map (algebraMap K _)) (fun l => WittVector.map (algebraMap S _) (x l))
        (pderiv l (ρ i)) * liftedLinearIncrement v A l) +
    ∑ a ∈ Aᶜ, (∑ l, eval₂ (WittVector.map (algebraMap K _))
        (fun l => WittVector.map (algebraMap S _) (x l)) (pderiv l (ρ i)) *
          WittVector.map (algebraMap S _) (v l a)) * wittVariables p (fun _ : κ => m + 1) _ a +
    ∑ a : A, WittVector.map C (formalDirectionalDerivative (m := m) ρ x v A (i, a)) *
      wittVariables p (fun _ : κ => m + 1) _ a


private theorem map_eval₂ {R T U ι : Type} [CommRing R] [CommRing T] [CommRing U] (f : R →+* T)
    (g : T →+* U) (z : ι → WittVector p T) (P : MvPolynomial ι (WittVector p R)) :
    WittVector.map g (eval₂ (WittVector.map f) z P) =
      eval₂ (WittVector.map (g.comp f)) (fun l => WittVector.map g (z l)) P := by
  rw [eval₂_comp_left]
  congr 1

private theorem C_comp_algebraMap :
    (C : S →+* CoordPolynomial S fun _ : κ => m + 1).comp (algebraMap K S) =
      algebraMap K (CoordPolynomial S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  simp [MvPolynomial.algebraMap_apply]

private theorem specialise_C (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (s : S) :
    (coeffSpecialization (m := m) ρ x v A).toRingHom (C s) = s := by
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coeffSpecialization, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

private theorem map_specialise_comp_algebraMap (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) :
    (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom).comp
        (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)) = algebraMap K (CoordPolynomial S fun _ : κ => m + 1) := by
  refine RingHom.ext fun k => ?_
  rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, map_C,
    specialise_C, MvPolynomial.algebraMap_apply]

private theorem map_specialization_constant (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (s : WittVector p S) :
    WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
      (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) s) = WittVector.map C s := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_eq, map_C, specialise_C, WittVector.map_coeff]

private theorem map_specialization_variable (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (a : κ) :
    WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
      (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) =
        wittVariables p (fun _ : κ => m + 1) S a := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk]
  split_ifs
  · exact map_X _ _
  · exact map_zero _

private theorem map_specialise_formalDerivative (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (q : ν × A) :
    WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
      (WittVector.map (C : (CoordPolynomial S fun _ : ν × A => m + 1) →+* AuxiliaryWittPolynomial2 m S ν κ A)
        (formalDirectionalDerivative (m := m) ρ x v A q)) =
        WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1) (derivJacobian p ρ x v A q) := by
  refine WittVector.ext fun n => ?_
  simp only [WittVector.map_coeff, formalDirectionalDerivative, WittVector.coeff_mk, map_C]
  congr 1
  split_ifs with h
  · rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coeffSpecialization]
    exact aeval_X _ _
  · rw [specialise_C]

private theorem map_specialise_linearIncrement (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
      (liftedLinearIncrement (m := m) v A l) = linearWittDirections p m v l := by
  simp only [liftedLinearIncrement, linearWittDirections, map_sum, map_mul, map_specialization_constant, map_specialization_variable]

private theorem map_C_evalWittPolynomial (x : CoordinateFamily p (σ ⊕ ν) S) (P : MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1) (evalWittPolynomial p K x P) =
      eval₂ (WittVector.map (algebraMap K (CoordPolynomial S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l)) P := by
  rw [ArithmeticCore.UniformSelection.SplitGadget.evalWittPolynomial, coe_eval₂Hom, map_eval₂, C_comp_algebraMap]

private theorem witt_substitution_inl (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (s : σ) :
    translatedCoordinateDirections p m ρ x v (.inl s) = linearWittDirections p m v (.inl s) := by
  simp [translatedCoordinateDirections, translatedWittCoordinates]

private theorem witt_substitution_inr (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (i : ν) :
    translatedCoordinateDirections p m ρ x v (.inr i) =
      eval₂ (WittVector.map (algebraMap K (CoordPolynomial S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + linearWittDirections p m v l) (ρ i) -
      WittVector.map C (evalWittPolynomial p K x (ρ i)) := by
  have key := congrArg (fun f => f (ρ i)) (MvPolynomial.ringHom_ext
      (f := (eval₂Hom (WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1)) (linearWittDirections p m v)).comp
        ((aeval (fun l => C (x l) + X l)).toRingHom.comp
          (MvPolynomial.map (WittVector.map (algebraMap K S)))))
      (g := eval₂Hom (WittVector.map (algebraMap K (CoordPolynomial S fun _ : κ => m + 1)))
        (fun l => WittVector.map C (x l) + linearWittDirections p m v l)) ?_ ?_)
  · simp only [translatedCoordinateDirections, translatedWittCoordinates, Sum.elim_inr, eval₂_sub, eval₂_C]
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_eval₂Hom] at key
    rw [key]
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, map_C, AlgHom.coe_toRingHom, aeval_C,
      coe_eval₂Hom, eval₂_C, algebraMap_eq]
    refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  · intro l
    simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, aeval_X,
      coe_eval₂Hom, eval₂_X, eval₂_add, eval₂_C]

private theorem indexWeight_one_eq_weight_div_pow {ι : Type} (d : WittMultiIndex fun _ : ι => m + 1) :
    indexWeight p (1 : ι → ℝ) d =
      ((Finsupp.weight (fun q : CoordIndex fun _ : ι => m + 1 => p ^ q.1.2) d : ℕ) : ℝ) / p ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

theorem specialise_formalWittSubstitution (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (l : σ ⊕ ν) :
    WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
      (formalWittSubstitution ρ x v A l) = translatedCoordinateDirections p m ρ x v l := by
  cases l with
  | inl s =>
    simp only [formalWittSubstitution, Sum.elim_inl]
    rw [map_specialise_linearIncrement, witt_substitution_inl]
  | inr i =>
    rw [witt_substitution_inr]
    simp only [formalWittSubstitution, Sum.elim_inr, map_add, map_sub, map_sum, map_mul, map_eval₂,
      map_specialise_comp_algebraMap, map_specialization_constant, map_specialise_linearIncrement, map_specialization_variable, map_specialise_formalDerivative,
      ← map_C_evalWittPolynomial, derivJacobian]
    have hsum : ∑ l, WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1)
          (evalWittPolynomial p K x (pderiv l (ρ i))) * linearWittDirections p m v l =
        ∑ a ∈ Aᶜ, (∑ l, WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1)
          (evalWittPolynomial p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            wittVariables p (fun _ : κ => m + 1) S a +
        ∑ a : A, (∑ l, WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1)
          (evalWittPolynomial p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            wittVariables p (fun _ : κ => m + 1) S a := by
      rw [Finset.sum_coe_sort A (fun a => (∑ l, WittVector.map (C : S →+* CoordPolynomial S fun _ : κ => m + 1)
          (evalWittPolynomial p K x (pderiv l (ρ i))) * WittVector.map C (v l a)) *
            wittVariables p (fun _ : κ => m + 1) S a), Finset.sum_compl_add_sum]
      simp only [linearWittDirections, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [hsum]
    abel

theorem ev_monomial_coeff_eq_specialization (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1) (I : WittMultiIndex fun _ : κ => m + 1) :
    (ev S (fun _ : σ ⊕ ν => m + 1) (translatedCoordinateDirections p m ρ x v) (monomial I' 1)).coeff I =
      coeffSpecialization ρ x v A ((ev (CoordPolynomial S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1)
        (formalWittSubstitution ρ x v A) (monomial I' 1)).coeff I) := by
  have hN := funext (specialise_formalWittSubstitution (m := m) ρ x v A)
  rw [← hN]
  have hRealization : ev S (fun _ : σ ⊕ ν => m + 1) (fun l =>
      WittVector.map (MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom)
        (formalWittSubstitution (m := m) ρ x v A l)) (monomial I' 1) =
      MvPolynomial.map (coeffSpecialization (m := m) ρ x v A).toRingHom
        (ev (CoordPolynomial S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (formalWittSubstitution ρ x v A)
          (monomial I' 1)) := by
    simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow,
      WittVector.map_coeff]
  rw [hRealization, coeff_map]
  rfl

theorem specialise_mem_iSup_weight_mul (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
    (P : ℕ → Prop) (J : Submodule K S) (f : CoordPolynomial S fun _ : ν × A => m + 1)
    (hf : ∀ d, f.coeff d ≠ 0 →
      P (Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d) ∧ f.coeff d ∈ J) :
    coeffSpecialization ρ x v A f ∈ ⨆ (U : ℕ) (_ : P U), directionalDerivativeExactSpan p m ρ x v A U * J := by
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hP, hIndexJ⟩ := hf d (mem_support_iff.1 hd)
  refine Submodule.mem_iSup_of_mem
    (Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d)
    (Submodule.mem_iSup_of_mem hP ?_)
  have hMon : coeffSpecialization ρ x v A (monomial d (f.coeff d)) =
      ev K (fun _ : ν × A => m + 1) (derivJacobian p ρ x v A) (monomial d 1) * f.coeff d := by
    simp only [coeffSpecialization, ev, aeval_monomial, map_one, one_mul, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  rw [hMon]
  refine Submodule.mul_mem_mul (Submodule.mem_map_of_mem ?_) hIndexJ
  have hdeg := indexWeight_one_eq_weight_div_pow (p := p) d
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [weightAtLeast, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, hdeg]
  · rw [weightAtMost, mem_restrictSupport_iff]
    intro a ha
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha))
    rw [Set.mem_setOf_eq, hdeg]
end Frame

end ArithmeticCore.FixedDegree2.WittGroundRelation
