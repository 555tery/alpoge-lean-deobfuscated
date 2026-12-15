/- Reading edition
Proves minimal irreducible factor extraction over unique factorization domains, defines
interface statements for generic regular lifts and frame specializations, and lifts
regular systems from the identity specialization.
-/

import P.Arithmetic.B.BoundedInverseAndGenericRelations
import P.Vojta.E.EffectivePointModelRequirements

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open MvPolynomial

namespace ExistsMinimalRelationDivisor

theorem nat_degree_le_of_irreducible_eval_eq_zero {R K : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {ϑ : K} {p b : Polynomial R} (hp : Irreducible p)
    (hp0 : 0 < p.natDegree) (hPEvalZero : p.eval₂ f ϑ = 0) (hb : b ≠ 0) (hbEvalZero : b.eval₂ f ϑ = 0) :
    p.natDegree ≤ b.natDegree := by
  let : Algebra (FractionRing R) K := (IsFractionRing.lift hf).toAlgebra
  have hcomp : ∀ q : Polynomial R,
      Polynomial.aeval ϑ (q.map (algebraMap R (FractionRing R))) = q.eval₂ f ϑ := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hirr : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    ((hp.isPrimitive hp0.ne').irreducible_iff_irreducible_map_fraction_map).1 hp
  have hMinpolyEq := minpoly.eq_of_irreducible hirr (by rw [hcomp]; exact hPEvalZero)
  have hb' : b.map (algebraMap R (FractionRing R)) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero (FractionRing R) ϑ hb' (by rw [hcomp]; exact hbEvalZero)
  have hlc : (p.map (algebraMap R (FractionRing R))).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  rw [← hMinpolyEq, Polynomial.degree_mul_C hlc] at hle
  have := Polynomial.natDegree_le_natDegree hle
  rwa [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj] at this

theorem exists_irreducible_dvd_map_eq_zero2 {A K : Type} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A]
    [Field K] (φ : A →+* K) {W : A} (hW : W ≠ 0) (hφ : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW
  have hu' : φ (UniqueFactorizationMonoid.factors W).prod = 0 := by
    rw [← hu, map_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu'
  obtain ⟨V, hV, hV0⟩ := hu'
  exact ⟨V, UniqueFactorizationMonoid.irreducible_of_factor V hV,
    UniqueFactorizationMonoid.dvd_of_mem_factors hV, hV0⟩

theorem eval_option_equiv_left_eq_aeval7 {s : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] (ϑ : K)
    (t : Fin s → K)
    (V : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) V).eval₂ (aeval t).toRingHom ϑ =
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V := by
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom ϑ).comp
      (optionEquivLeft F (Fin s)).toRingEquiv.toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim ϑ t)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin s)) F →+* K => g V) key

end ExistsMinimalRelationDivisor

open ExistsMinimalRelationDivisor in
theorem exists_minimal_relation_divisor : ExistsMinimalRelationDivisor := by
  intro s F K _ _ _ W ϑ t hW ht hEvalW
  set φ := aeval (R := F) (fun o : Option (Fin s) => o.elim ϑ t) with hφ
  obtain ⟨V₀, hVSpec, hDvd, hVAux⟩ := exists_irreducible_dvd_map_eq_zero2 φ.toRingHom hW hEvalW
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 hVSpec.ne_zero
  set V := C (V₀.coeff α)⁻¹ * V₀ with hVDef
  have hunit : IsUnit (C (V₀.coeff α)⁻¹ : MvPolynomial (Option (Fin s)) F) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hα)).map C
  have hirr : Irreducible V := (irreducible_isUnit_mul hunit).2 hVSpec
  have hPhiVZero : φ V = 0 := by
    rw [hVDef, map_mul]
    exact mul_eq_zero_of_right _ hVAux
  have hinj : Function.Injective (aeval (R := F) t) := ht
  set p := optionEquivLeft F (Fin s) V with hp
  have hpdeg : p.natDegree = V.degreeOf none := natDegree_optionEquivLeft F V
  have hPEvalZero : p.eval₂ (aeval t).toRingHom ϑ = 0 := by rw [hp, eval_option_equiv_left_eq_aeval7]; exact hPhiVZero
  have hpIrred : Irreducible p := (MulEquiv.irreducible_iff
      (optionEquivLeft F (Fin s)).toMulEquiv).2 hirr
  have hpos : 0 < V.degreeOf none := by
    rw [← hpdeg, Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hPEvalZero
    have hc : p.coeff 0 = 0 := hinj (by simpa using hPEvalZero)
    have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact hpIrred.ne_zero this
  refine ⟨V, ?_, ⟨α, ?_⟩, hPhiVZero, hpos, fun b hb2 hbEvalZero => ?_⟩
  · refine dvd_trans ⟨C (V₀.coeff α), ?_⟩ hDvd
    rw [hVDef, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
  · rw [hVDef, coeff_C_mul, inv_mul_cancel₀ hα]
  · by_contra hb
    have := nat_degree_le_of_irreducible_eval_eq_zero (aeval t).toRingHom hinj hpIrred (hpdeg ▸ hpos) hPEvalZero hb hbEvalZero
    omega

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.WittConstruction ArithmeticCore.V.FrameSpecialization
open ArithmeticCore.V.HeightBounds3.SubstMap (subst RegularSystemExtension)
open ArithmeticCore.V.HeightBounds3 (InvMemOfValNeZero)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

def relationLiftStatement : Prop := RegularSystemExtension →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  IsRegularSystemAt (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : RationalPoint2 K F), InvMemOfValNeZero z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      IsRegularSystemAt (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def RelationStatement : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded2 g q → subst c q ≠ 0 →
      aeval t (subst c q) = 0 →
    HasBoundedRelation g ((g + 1) * (1 + ∑ k, ht (c k))) t

def relativeGrowthStatement (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded2 g θ →
      UnivariateCoefficientBound g W →
  UnivariateCoefficientBound g B → (∀ l, UnivariateCoefficientBound g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, Bounded2 g (num f) ∧ Bounded2 g (den f) ∧ evalParamsVars (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    evalParamsVars (algebraMap F K ∘ c) x (den f) ≠ 0) →
  evalCoeffPoly (algebraMap F K ∘ c) (x ∘ e) (evalParamsVars (algebraMap F K ∘ c) x θ) W = 0 →
  IsMinimalForEvaluation (algebraMap F K ∘ c) (x ∘ e) (evalParamsVars (algebraMap F K ∘ c) x θ) W →
  evalCoeffPoly (algebraMap F K ∘ c) (x ∘ e) (evalParamsVars (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, evalCoeffPoly (algebraMap F K ∘ c) (x ∘ e) (evalParamsVars (algebraMap F K ∘ c) x θ) B * x l =
    evalCoeffPoly (algebraMap F K ∘ c) (x ∘ e) (evalParamsVars (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ImportedModel γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      IsStandard (G^[4] g) 𝓜 (differenceChartEquations c) ∧ 𝓜.W = W ∧
      IsPoint2 𝓜 (algebraMap F K ∘ c) (x ∘ e) (evalParamsVars (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          VanishesOnIdeal (differenceChartEquations c) c'' →
        IsPoint2 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (evalParamsVars c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * evalParamsVars c'' (v' ∘ co) (den f) = evalParamsVars c'' (v' ∘ co) (num f)) ∧
          ∀ h, evalParamsVars (algebraMap F K ∘ c) x h = 0 → evalParamsVars c'' (v' ∘ co) h = 0

def relativeHeightModel : Prop := IndependentRelationsSpecialize → FrameRelationsSpecialize → ∀ a G, IsGrowthFunction a G →
    BoundedInverseAtRoot G → relativeGrowthStatement G

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open MvPolynomial Matrix ArithmeticCore.V ArithmeticCore.V.Vojta
open ArithmeticCore.V.HeightBounds3.SubstMap (subst RegularSystemExtension)
open ArithmeticCore.V.HeightBounds3 (InvMemOfValNeZero)

namespace CoordDualExistenceForTrivialPolynomial

def restrictedJacobian3 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem sum_eq_sum_compl_of_eq_zero2 {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι)
    (v a : ι → K)
    (hWitness : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [hWitness l l.2, zero_mul]),
    zero_add]

theorem is_regular_system_at_iff2 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    IsRegularSystemAt T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (restrictedJacobian3 T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (restrictedJacobian3 T ρ x *ᵥ fun l => v l) i := by
    intro v hWitness i
    rw [sum_eq_sum_compl_of_eq_zero2 T v _ hWitness]
    simp only [restrictedJacobian3, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h hDetAux4 => ?_, fun hDetAux4 v hWitness hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetAux4
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have hVZeroOnT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have hWitness : v = 0 := h v hVZeroOnT fun i hi => by rw [key v hVZeroOnT ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun hWitness j)
  · have hw : (restrictedJacobian3 T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by
      rw [← key v hWitness i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra hNonzero
      exact hDetAux4 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hNonzero, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact hWitness l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem aeval_subst {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem subst_algebra_map_eq_map_subst {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem aeval_mem_and_val_eq3 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : RationalPoint2 K F) (x : ι → F)
    (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have hValEqPhi : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [RationalPoint2.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← hValEqPhi]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← hValEqPhi]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, hValEqPhi, e2]
  exact ⟨(ev P).2, rfl⟩

def identityPoint (F : Type) [Field F] : RationalPoint2 F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem identity_point_val {F : Type} [Field F] (f : F) : (identityPoint F).val f = f := by
  unfold RationalPoint2.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem closure_identity_point_eq_top (F : Type) [Field F] : Subfield.closure ((identityPoint F).A : Set F) = ⊤ := by
  simp [identityPoint]

theorem is_regular_system_at_of_specialization {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : RationalPoint2 K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hZeroTerm : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : IsRegularSystemAt T (fun i => subst c (ρ i)) x) :
    IsRegularSystemAt T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [is_regular_system_at_iff2] at hx ⊢
  refine ⟨fun i hi => by rw [aeval_subst]; exact hZeroTerm i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (subst c (ρ i))
  have hJ' : restrictedJacobian3 T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [restrictedJacobian3, Q, subst_algebra_map_eq_map_subst, pderiv_map, aeval_map_algebraMap]
  have hSubstEvalEq : restrictedJacobian3 T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [restrictedJacobian3, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [hSubstEvalEq, ← AlgHom.map_det, ← (aeval_mem_and_val_eq3 z x x' hc hx' Q.det).2, h]
  simp only [RationalPoint2.val, zero_mem, dite_true]
  exact z.φ.map_zero

end CoordDualExistenceForTrivialPolynomial

theorem relation_lift : relationLiftStatement := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (CoordDualExistenceForTrivialPolynomial.identityPoint F).val ∘ c = c :=
      funext fun k => CoordDualExistenceForTrivialPolynomial.identity_point_val (c k)
  obtain ⟨K, importedKappa, hKSpec, x', z, hloc, hconst, hCoord, hZeroTerm, hind, -⟩ :=
    hlift F F γ ι (CoordDualExistenceForTrivialPolynomial.identityPoint F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (CoordDualExistenceForTrivialPolynomial.closure_identity_point_eq_top F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [CoordDualExistenceForTrivialPolynomial.identity_point_val] using hconst f (Subring.mem_top _)
  have hLiftSpec := CoordDualExistenceForTrivialPolynomial.is_regular_system_at_of_specialization z c ρ x x' hconst' hCoord hZeroTerm hx
  let g : Fin s → Finset.univ.map e := fun k =>
      ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have hCompIndependent := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have hCompEq : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [hCompEq] at hCompIndependent
  exact ⟨K, importedKappa, hKSpec, x', z, hloc, hconst', hCoord, hLiftSpec, hCompIndependent⟩

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

end

end
