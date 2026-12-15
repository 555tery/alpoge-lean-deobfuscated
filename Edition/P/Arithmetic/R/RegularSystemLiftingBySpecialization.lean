/- Reading edition
Characterizes regularity through a nonzero Jacobian determinant and uses specialization to
lift regular systems to solutions with algebraically independent designated coordinates
under a lifting hypothesis.
-/

module
public import P.Arithmetic.R.RelativeHeightReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open MvPolynomial Matrix ArithmeticCore.V ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst RegularSystemExtension)
open ArithmeticCore.V.Main7 (InvMemOfValNeZero)

namespace CoordinateExistence

def restrictedJacobian3 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem sum_mul_eq_sum_compl_of_eq_zero {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι) (v a : ι → K)
    (hWitness : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T), Finset.sum_eq_zero (fun l _ => by rw [hWitness l l.2, zero_mul]),
    zero_add]

theorem is_regular_system_at_iff2 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    IsRegularSystemAt T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (restrictedJacobian3 T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (restrictedJacobian3 T ρ x *ᵥ fun l => v l) i := by
    intro v hWitness i
    rw [sum_mul_eq_sum_compl_of_eq_zero T v _ hWitness]
    simp only [restrictedJacobian3, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h hDetOne5 => ?_, fun hDetOne5 v hWitness hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetOne5
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have hVZeroOnT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have hWitness : v = 0 := h v hVZeroOnT fun i hi => by rw [key v hVZeroOnT ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun hWitness j)
  · have hw : (restrictedJacobian3 T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by rw [← key v hWitness i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra hNonzero
      exact hDetOne5 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hNonzero, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact hWitness l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem aeval_subst {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K) (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem subst_algebra_map_eq_map_subst {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f = map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem aeval_mem_and_val_eq3 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : RationalPoint2 K F) (x : ι → F) (x' : ι → K)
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

theorem is_regular_system_at_of_specialization {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K] (z : RationalPoint2 K F)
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
  have hJ' : restrictedJacobian3 T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' = (aeval x').mapMatrix Q := by
    ext i j
    simp [restrictedJacobian3, Q, subst_algebra_map_eq_map_subst, pderiv_map, aeval_map_algebraMap]
  have hSubstEvalEq : restrictedJacobian3 T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [restrictedJacobian3, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [hSubstEvalEq, ← AlgHom.map_det, ← (aeval_mem_and_val_eq3 z x x' hc hx' Q.det).2, h]
  simp only [RationalPoint2.val, zero_mem, dite_true]
  exact z.φ.map_zero

end CoordinateExistence

theorem relation_lift : relationLiftStatement := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (CoordinateExistence.identityPoint F).val ∘ c = c := funext fun k => CoordinateExistence.identity_point_val (c k)
  obtain ⟨K, importedKappa, hKSpec, x', z, hloc, hconst, hCoord, hZeroTerm, hind, -⟩ :=
    hlift F F γ ι (CoordinateExistence.identityPoint F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (CoordinateExistence.closure_identity_point_eq_top F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [CoordinateExistence.identity_point_val] using hconst f (Subring.mem_top _)
  have hLiftSpec := CoordinateExistence.is_regular_system_at_of_specialization z c ρ x x' hconst' hCoord hZeroTerm hx
  let g : Fin s → Finset.univ.map e := fun k => ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have hCompIndependent := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have hCompEq : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [hCompEq] at hCompIndependent
  exact ⟨K, importedKappa, hKSpec, x', z, hloc, hconst', hCoord, hLiftSpec, hCompIndependent⟩

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
