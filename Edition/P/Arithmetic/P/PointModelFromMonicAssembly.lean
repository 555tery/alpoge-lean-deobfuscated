/- Reading edition
Develops specialization homomorphisms, polynomial evaluation compatibility, growth bounds,
and small auxiliary polynomial extraction from zero specializations to assemble the point
model from a monic generator.
-/

import P.Arithmetic.M.MinimalFactorAndRegularLift
import P.Vojta.M.MultivariatePolynomialSizeBounds

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.WittConstruction ArithmeticCore.V.FrameSpecialization
  ArithmeticCore.V.Vojta.PolynomialBoundProperties
open ArithmeticCore.V.HeightBounds3.SubstMap (subst RegularSystemExtension)
open ArithmeticCore.V.HeightBounds3 (InvMemOfValNeZero)
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

namespace AuxiliaryLemmas4

section Point
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

theorem val_coe (y : z.A) : z.val y = z.φ y := by
  simp [RationalPoint2.val]

theorem val_zero2 : z.val 0 = 0 := by
  simpa using val_coe z 0

theorem mem_and_val_mul {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') =
    z.val y * z.val y' := by
  have h := val_coe z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← val_coe, ← val_coe] at h
  exact h

variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)

def evalParamsVarsInSubring {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i =>
      ⟨u i, hu i⟩)

def evalIntoRing {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩

include hF

theorem subtype_comp_evalLift {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (evalParamsVarsInSubring z hF c u hu) = evalParamsVars (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [evalParamsVarsInSubring, evalParamsVars]
  · rintro (k | i) <;> simp [evalParamsVarsInSubring, evalParamsVars]

theorem comp_eval_params_and_vars {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (evalParamsVarsInSubring z hF c u hu) = evalParamsVars c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [evalParamsVarsInSubring, evalParamsVars]
  · rintro (k | i)
    · simp only [evalParamsVarsInSubring, RingHom.comp_apply, evalParamsVars, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← val_coe]
      exact (hF _).2
    · simp only [evalParamsVarsInSubring, RingHom.comp_apply, evalParamsVars, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← val_coe]

theorem subtype_comp_evalLiftPrime {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (evalIntoRing z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [evalIntoRing]
  · intro i; simp [evalIntoRing]

theorem phi_comp_evalLift {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (evalIntoRing z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [evalIntoRing, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← val_coe]
    exact (hF f).2
  · intro i
    simp only [evalIntoRing, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← val_coe]

theorem exists_eval_mem_of_integral {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    evalParamsVars (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (evalParamsVars (algebraMap F K ∘ c) u P) =
        evalParamsVars c (z.val ∘ u) P := by
  have e1 : evalParamsVars (algebraMap F K ∘ c) u P = (evalParamsVarsInSubring z hF c u hu P : K) :=
    (RingHom.congr_fun (subtype_comp_evalLift z hF c u hu) P).symm
  refine ⟨e1 ▸ (evalParamsVarsInSubring z hF c u hu P).2, ?_⟩
  rw [e1, val_coe, ← RingHom.comp_apply, comp_eval_params_and_vars z hF c u hu]

theorem specialize_parameter_eval {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    evalCoeffPoly (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (evalCoeffPoly (algebraMap F K ∘ c) u Θ q) = evalCoeffPoly c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (evalParamsVarsInSubring z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (evalParamsVars (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← subtype_comp_evalLift z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (evalParamsVars c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← comp_eval_params_and_vars z hF c u hu]
    · simp [ψ, val_coe z ⟨Θ, hΘ⟩]
  have e1 : evalCoeffPoly (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, val_coe, ← RingHom.comp_apply, h2]
  rfl

theorem eval2_mem_and_val_eq_eval2 {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val y) := by
  let ψ := Polynomial.eval₂RingHom (evalIntoRing z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (subtype_comp_evalLiftPrime z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (phi_comp_evalLift z hF u hu) p
    · simp [ψ, val_coe z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, val_coe, ← RingHom.comp_apply, h2]
  rfl

end Point

section RenameSection
variable {γ σ F : Type} [Field F]

theorem eval_params_vars_eq_aeval5 {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    evalParamsVars c x P = aeval (Sum.elim c x) P := by
  rw [evalParamsVars, aeval_def, algebraMap_int_eq]
  rfl

theorem subst_comp_eval {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : evalParamsVars c x (rename (Sum.map j id) P) = evalParamsVars (c ∘ j) x P := by
  rw [eval_params_vars_eq_aeval5, eval_params_vars_eq_aeval5, aeval_rename, Sum.elim_comp_map]
  rfl

theorem aeval_subst {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = evalParamsVars (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, evalParamsVars]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [evalParamsVars]

theorem aeval_subst_eq_eval_params (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = evalParamsVars c u P :=
  aeval_subst c u P

theorem subst_algebra_map_eq_map_subst {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem specialization_height_bound2 {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : IsRegularSystemAt T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) :
        IsRegularSystemAt T (fun i => subst c (ρ i)) x := by
  simpa only [IsRegularSystemAt, subst_algebra_map_eq_map_subst, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end RenameSection

section EmbeddingSection
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)

def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose

theorem apply_index (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2

def splitPowerCoordinates : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))

def specializeParamsHom {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom

def specializedPowerPolynomial (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (splitPowerCoordinates e) P)).map (specializeParamsHom c)

theorem aeval_option_eq_eval {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) =
        (specializedPowerPolynomial e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, specializedPowerPolynomial, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, specializedPowerPolynomial] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, specializedPowerPolynomial] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [splitPowerCoordinates, specializeParamsHom, optionEquivLeft_X_some]
    · simp [splitPowerCoordinates, specializeParamsHom, optionEquivLeft_X_none]
    · simp [splitPowerCoordinates, specializeParamsHom, optionEquivLeft_X_some]

end EmbeddingSection

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem has_small_aux_polynomial_mono9 {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : HasBoundedRelation d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : HasBoundedRelation d' r' t :=
  let ⟨H, h0, hIndexWeightEq, hc, hWitness⟩ := h
  ⟨H, h0, hIndexWeightEq.trans hd, fun α => (hc α).trans hr, hWitness⟩

theorem specialize_relation (relation : RelationStatement) (z : RationalPoint2 K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : Bounded2 g P) (hP0 : subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval (fun o => o.elim y fun t => x' t) (subst c P) = 0) :
    HasBoundedRelation g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set auxPolynomial := specializedPowerPolynomial e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [apply_index]
  have hgen : auxPolynomial.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← aeval_option_eq_eval, hw]
    exact hrel
  have hNonzero : auxPolynomial ≠ 0 := by
    intro h0
    apply hP0
    have h1 := aeval_option_eq_eval e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
        (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ :
            Finset.univ.map e) = t :=
          Subtype.ext (apply_index e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := auxPolynomial.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ auxPolynomial :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hCoeffKNeZero : auxPolynomial.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hNonzero
  have hConstantCoeffEq : R.coeff 0 = auxPolynomial.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have hEvalRZero : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, hRSpec⟩ := eval2_mem_and_val_eq_eval2 z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [hEvalRZero, val_zero2, hxe, hyv, Polynomial.eval₂_at_zero, hConstantCoeffEq] at hRSpec
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (splitPowerCoordinates e) P)).coeff k
  have hq : auxPolynomial.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((univariate_bound_option_equiv_left (bounded_rename20 hP _)).2
      k) ?_ ?_
  · rw [← hq]
    exact hCoeffKNeZero
  · rw [← hq]
    simpa using hRSpec.symm

end Relation

section Bounds
variable {a : ℕ} {G : ℕ → ℕ}

theorem cube_le_growth (hG : IsGrowthFunction a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem le_growth_of_admissible (hG : IsGrowthFunction a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (cube_le_growth hG b)

theorem le_growth_iterate (hG : IsGrowthFunction a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((le_growth_of_admissible hG _).trans' (by omega))

theorem iterate_growth_mono5 (hG : IsGrowthFunction a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (le_growth_iterate hG d b')

theorem growth_mul_bound (hG : IsGrowthFunction a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤
    G M := by
  refine le_trans ?_ (cube_le_growth hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith

theorem mul_one_sub_pow_le_of_le {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)

end Bounds

section Model
variable {F : Type} [Field F]

theorem univariate_coefficient_bound_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => polynomial_bound_mono h (hq.2 k)⟩

theorem is_standard_mono {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : ImportedModel γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (hWitness : IsStandard g 𝓜 I) : IsStandard g' 𝓜 I :=
  ⟨hWitness.1, hWitness.2.1, hWitness.2.2.1.trans h, polynomial_bound_mono h hWitness.2.2.2.1, univariate_coefficient_bound_mono h hWitness.2.2.2.2.1,
    fun f => univariate_coefficient_bound_mono h (hWitness.2.2.2.2.2.1 f), fun β => polynomial_bound_mono h (hWitness.2.2.2.2.2.2 β)⟩

theorem ht_nonneg2 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem eval_element_relation {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : Bounded2 N θ) (hEl2 : UnivariateCoefficientBound N el) (hdl : Bounded2 N dl) {v : F}
    (hD : evalParamsVars c (x ∘ e) dl ≠ 0)
    (hWitness : evalParamsVars c (x ∘ e) dl * v = evalCoeffPoly c (x ∘ e) (evalParamsVars c x θ) el) :
    QuotOfSize2 ((N + 1) ^ 2) (Sum.elim c x) v := by
  have hRename : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = evalParamsVars c (x ∘ e) P := by
    intro P
    rw [aeval_rename, eval_params_vars_eq_aeval5, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      evalParamsVars c (x ∘ e) :=
    RingHom.ext fun P => by simpa using hRename P
  have hIndexWeightEq := hEl2.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine polynomial_bound_mono ?_ (bounded_sum15 _ _ fun i hi =>
      polynomial_bound_mono (?_ : N + i * N ≤ N + N * N)
          (bounded_mul35 (bounded_rename20 (hEl2.2 i) _) (bounded_pow hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact polynomial_bound_mono (by nlinarith) (bounded_rename20 hdl _)
  · rw [hRename]
    exact hD
  · rw [hRename, hWitness]
    unfold evalCoeffPoly
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← eval_params_vars_eq_aeval5]

end Model

end AuxiliaryLemmas4

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds

namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.WittConstruction ArithmeticCore.V.FrameSpecialization
  ArithmeticCore.V.Vojta.PolynomialBoundProperties ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.AuxiliaryLemmas4
open ArithmeticCore.V.HeightBounds3.SubstMap (subst RegularSystemExtension)
open Fintype (card)

theorem point_model_from_monic_generator (generic2 : relationLiftStatement) (relation : RelationStatement)
    (model : relativeHeightModel) :
    boundedSpecializationStep := by
  intro hlift hAux hcover a G G' hStep hquot hRegular hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι hrho hρ
    het hx0 hnd
  obtain ⟨hGrowth3, hIterateLe⟩ := hStep
  obtain ⟨K, _, _, x', z, hloc, hF, hx, hRegular2, hind⟩ := generic2 hlift F γ ι s c e ρ x het
  have hAux2 := specialization_height_bound2 _ c ρ x' hRegular2
  obtain ⟨γ', _, c', j, θ, W, B, A, hEBound, hθ, hW, hB, hA, hMon, hRest⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ hAux2 hind
  dsimp only at hRest
  obtain ⟨hRestLeft, hRestMiddle, hRestRight, hBA⟩ := hRest
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have hValCompEq : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, evalParamsVars (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (evalParamsVars (algebraMap F K ∘ c) x' P) = evalParamsVars c x P := by
    intro P
    have h := exists_eval_mem_of_integral z hF c x' hxA P
    rwa [hvx] at h
  have hRename : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      evalParamsVars (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          evalParamsVars (algebraMap F K ∘ c) x' P := by
    intro P
    rw [subst_comp_eval, Function.comp_assoc, hEBound.1]
  have hNonzero : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, evalParamsVars c x P ≠ 0 →
      evalParamsVars (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [hRename] at h0
    apply hP
    rw [← (hspec P).2, h0, val_zero2]
  have hxNeZero : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, val_zero2])
  set g₁ := G g + a + g with hg₁
  have hIterBound := le_growth_of_admissible hGrowth3 g
  have hG1Le : g₁ ≤ G^[2] g := by
    have h := cube_le_growth hGrowth3 (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := hEBound.2.1
    omega
  obtain ⟨Φ, _, 𝓜, modelMap, co, sym, hModelUniv, -, hPoint, hModelSpec, huniv⟩ :=
      model hAux hcover a G hGrowth3 hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (polynomial_bound_mono (by omega) hθ) (univariate_coefficient_bound_mono (by omega) hW) (univariate_coefficient_bound_mono (by omega) hB)
    (fun l => univariate_coefficient_bound_mono (by omega) (hA l)) hMon hind hxNeZero
    (fun f => ⟨polynomial_bound_mono (by omega) (bounded_rename20 (hnd f).1 _),
      polynomial_bound_mono (by omega) (bounded_rename20 (hnd f).2.1 _), hNonzero _ (hnd f).2.2.1,
          hNonzero _ (hnd f).2.2.2⟩)
    hRestLeft hRestMiddle hRestRight hBA
  set N := G^[4] g₁ with hN
  have hNLeIterateSix : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact iterate_growth_mono5 hGrowth3 le_rfl hG1Le
  have hIterLe2 : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (iterate_growth_mono5 hGrowth3 hi le_rfl).trans (hIterateLe g)
  have hGLeN : G g ≤ N := by
    have h := iterate_growth_mono5 hGrowth3 (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have hIterateSevenLeGPrime : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact hIterLe2 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => ht_nonneg2 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => hEBound.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hEBound.2.1) (by positivity)
  by_cases hDenZero : evalParamsVars c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply hPoint.1.ne_zero
      rw [← aeval_subst, h0, map_zero]
    have hAevalZero : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [aeval_subst_eq_eval_params]
      exact hDenZero
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) hModelUniv.2.2.2.1 hsub hAevalZero
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (growth_mul_bound hGrowth3 (by omega) (hGLeN.trans hNLeIterateSix)).trans hIterateSevenLeGPrime
    refine has_small_aux_polynomial_mono9 hrel (hNLeIterateSix.trans (hIterLe2 6 (by omega))) ?_
    have := mul_one_sub_pow_le_of_le (Y := 0) hS le_rfl hC hM
    simpa using this
  have hGLeGPrime : G g ≤ G' g := by
    have h := hIterLe2 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases hExists19 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g h ∧ evalParamsVars c x h = 0 ∧
      evalParamsVars (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, hEvalZero45, hh'⟩ := hExists19
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, hPRegular⟩ := hRegular g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh hAux2
    rw [aeval_subst c x' h] at hPRegular
    have hrel := specialize_relation relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, hEvalZero45]) hPRegular
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := le_growth_of_admissible hGrowth3 (G g); omega)
      (hIterLe2 2 (by omega))
    refine has_small_aux_polynomial_mono9 hrel hGLeGPrime (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at hExists19
    obtain ⟨hMem, hVal⟩ := exists_eval_mem_of_integral z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [hValCompEq] at hVal
    obtain ⟨hRingMem, hValEq⟩ := exists_eval_mem_of_integral z hF c' x' hxA θ
    rw [hvx] at hValEq
    have hModelEval : ∀ f, modelMap f ∈ z.A ∧
        evalParamsVars c' (x ∘ e) 𝓜.dl * z.val (modelMap f) = evalCoeffPoly c' (x ∘ e) (evalParamsVars c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨hCoeffMem, hCoeffVal⟩ := specialize_parameter_eval z hF c' (x' ∘ e) (fun i => hxA _) hRingMem (𝓜.el f)
      rw [hValCompEq, hValEq] at hCoeffVal
      have hinv : (evalParamsVars (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ hMem (by rw [hVal]; exact hDenZero)
      have hmem : modelMap f ∈ z.A := by
        have h := hPoint.2.2 f
        have hq : modelMap f = (evalParamsVars (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            evalCoeffPoly (algebraMap F K ∘ c') (x' ∘ e) (evalParamsVars (algebraMap F K ∘ c') x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ hPoint.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv hCoeffMem
      refine ⟨hmem, ?_⟩
      rw [← hVal, ← mem_and_val_mul z hMem hmem, hPoint.2.2 f, hCoeffVal]
    have hWx : evalCoeffPoly c' (x ∘ e) (evalParamsVars c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, hWVal⟩ := specialize_parameter_eval z hF c' (x' ∘ e) (fun i => hxA _) hRingMem 𝓜.W
      rw [hValCompEq, hValEq, hPoint.2.1, val_zero2] at hWVal
      exact hWVal.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, evalParamsVars c' x θ, fun f => z.val (modelMap f),
        co, sym,
      ⟨hEBound.1, hEBound.2.1.trans hGLeGPrime, fun k => (hEBound.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hGLeGPrime) (by positivity))⟩,
      is_standard_mono (hNLeIterateSix.trans (hIterLe2 6 (by omega))) hModelUniv,
          ⟨isUnit_iff_ne_zero.mpr hDenZero, hWx, fun f => (hModelEval f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show modelMap (co l) = x' l from congrFun hModelSpec l, (hx l).2]
    · intro f
      have hq := eval_element_relation c' x e θ (𝓜.el f) 𝓜.dl (polynomial_bound_mono hGLeN hθ)
          (hModelUniv.2.2.2.2.2.1 f)
        hModelUniv.2.2.2.1 hDenZero (hModelEval f).2
      have hQuotientBound := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at hQuotientBound
      simp only [Sum.elim_inl, Sum.elim_inr] at hQuotientBound
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (cube_le_growth hGrowth3 N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := iterate_growth_mono5 hGrowth3 (i := 2) (j := 2) le_rfl hNLeIterateSix
        rw [← Function.iterate_add_apply] at h
        exact le_trans (hGrowth3.1 hsq) h
      have hGLeIter : G g ≤ G^[8] g := by
        have h := iterate_growth_mono5 hGrowth3 (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have hIterateNineLeGPrime : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact hIterateLe g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (growth_mul_bound hGrowth3 (by omega) hGLeIter).trans hIterateNineLeGPrime
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => ht_nonneg2 _
      rw [← add_assoc] at hQuotientBound
      exact hQuotientBound.trans (mul_one_sub_pow_le_of_le hS hX hC hM)
    · intro S _ c'' T Θ v' hVPrime hVPrimeCondition
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' hVPrime hVPrimeCondition
      refine ⟨h1, fun f => ?_, fun h hh hEvalZero45 => ?_⟩
      · simpa only [subst_comp_eval] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [hRename]; exact hExists19 h hh hEvalZero45)
        rwa [subst_comp_eval] at h4

end ArithmeticCore.V.FourPointHypotheses
