/- Reading edition
Shows that polynomial evaluation commutes with specialization and derives small height
relations, growth estimates and bounds for rational expressions.
-/

import P.ExplicitBounds.R.RelativeHeightSpecializationStatements
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.WittBounds
open ArithmeticCore MvPolynomial NumberField _root_.StatementData ArithmeticCore.V ArithmeticCore.V.Vojta
    ProjectiveEstimates.OrderedLevels
open Fintype (card)

namespace GrowthMonotone

section Point
variable {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F)

theorem val_coe (y : z.A) : z.val y = z.φ y := by
  simp [ArithmeticCore.V.RationalPoint2.val]

theorem val_zero2 : z.val 0 = 0 := by
  simpa using val_coe z 0

theorem mem_and_val_mul {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') =
    z.val y * z.val y' := by
  have h := val_coe z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← val_coe, ← val_coe] at h
  exact h

variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)

def evalPairIntoSubring {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i =>
      ⟨u i, hu i⟩)

def aevalIntoSubring {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩

include hF

theorem subtype_comp_eval_pair_into_subring {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (evalPairIntoSubring z hF c u hu) = evalParamsAndVars (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [evalPairIntoSubring, evalParamsAndVars]
  · rintro (k | i) <;> simp [evalPairIntoSubring, evalParamsAndVars]

theorem phi_comp_eval_pair_into_subring {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (evalPairIntoSubring z hF c u hu) = evalParamsAndVars c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [evalPairIntoSubring, evalParamsAndVars]
  · rintro (k | i)
    · simp only [evalPairIntoSubring, RingHom.comp_apply, evalParamsAndVars, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← val_coe]
      exact (hF _).2
    · simp only [evalPairIntoSubring, RingHom.comp_apply, evalParamsAndVars, coe_eval₂Hom, eval₂_X, Sum.elim_inr,
          Function.comp_apply]
      rw [← val_coe]

theorem subtype_comp_aeval_into_subring {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (aevalIntoSubring z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [aevalIntoSubring]
  · intro i; simp [aevalIntoSubring]

theorem phi_comp_aeval_into_subring {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (aevalIntoSubring z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [aevalIntoSubring, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← val_coe]
    exact (hF f).2
  · intro i
    simp only [aevalIntoSubring, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X, Function.comp_apply]
    rw [← val_coe]

theorem eval_pair_mem_and_val {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    evalParamsAndVars (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (evalParamsAndVars (algebraMap F K ∘ c) u
        P) =
        evalParamsAndVars c (z.val ∘ u) P := by
  have e1 : evalParamsAndVars (algebraMap F K ∘ c) u P = (evalPairIntoSubring z hF c u hu P : K) :=
    (RingHom.congr_fun (subtype_comp_eval_pair_into_subring z hF c u hu) P).symm
  refine ⟨e1 ▸ (evalPairIntoSubring z hF c u hu P).2, ?_⟩
  rw [e1, val_coe, ← RingHom.comp_apply, phi_comp_eval_pair_into_subring z hF c u hu]

theorem eval_univariate_mem_and_val {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K}
    (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    evalAtRoot (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (evalAtRoot (algebraMap F K ∘ c) u Θ q) = evalAtRoot c (z.val ∘ u)
          (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (evalPairIntoSubring z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (evalParamsAndVars (algebraMap F K ∘ c) u)
      Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← subtype_comp_eval_pair_into_subring z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (evalParamsAndVars c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← phi_comp_eval_pair_into_subring z hF c u hu]
    · simp [ψ, val_coe z ⟨Θ, hΘ⟩]
  have e1 : evalAtRoot (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1
      q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, val_coe, ← RingHom.comp_apply, h2]
  rfl

theorem eval_mem_and_val_eval {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val
          y) := by
  let ψ := Polynomial.eval₂RingHom (aevalIntoSubring z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (subtype_comp_aeval_into_subring z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (phi_comp_aeval_into_subring z hF u hu) p
    · simp [ψ, val_coe z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, val_coe, ← RingHom.comp_apply, h2]
  rfl

end Point

section RenameSection
variable {γ σ F : Type} [Field F]

theorem eval_pair_eq_aeval {S : Type} [CommRing S] (c : γ → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    evalParamsAndVars c x P = aeval (Sum.elim c x) P := by
  rw [evalParamsAndVars, aeval_def, algebraMap_int_eq]
  rfl

theorem eval_pair_rename_left {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : evalParamsAndVars c x (rename (Sum.map j id) P) = evalParamsAndVars (c
        ∘ j) x P := by
  rw [eval_pair_eq_aeval, eval_pair_eq_aeval, aeval_rename, Sum.elim_comp_map]
  rfl

theorem aeval_subst_eq_eval_pair_algebra_map {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (DifferentialSpecialization.RationalExtensions.subst c P) = evalParamsAndVars (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [DifferentialSpecialization.RationalExtensions.subst, evalParamsAndVars]
  | add p q hp hq => simp only [DifferentialSpecialization.RationalExtensions.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [DifferentialSpecialization.RationalExtensions.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [evalParamsAndVars]

theorem aeval_subst_eq_eval_pair (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (DifferentialSpecialization.RationalExtensions.subst c P) = evalParamsAndVars c u P :=
  aeval_subst_eq_eval_pair_algebra_map c u P

theorem subst_algebra_map {K : Type} [Field K] [Algebra F K] (c : γ → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    DifferentialSpecialization.RationalExtensions.subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K)
        (DifferentialSpecialization.RationalExtensions.subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [DifferentialSpecialization.RationalExtensions.subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [DifferentialSpecialization.RationalExtensions.subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [DifferentialSpecialization.RationalExtensions.subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem is_regular_system_at_of_algebra_map {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι)
    (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : IsRegularSystemAt T (fun i => DifferentialSpecialization.RationalExtensions.subst (algebraMap F K ∘ c) (ρ i)) x) :
        IsRegularSystemAt T (fun i => DifferentialSpecialization.RationalExtensions.subst c (ρ i)) x := by
  simpa only [IsRegularSystemAt, subst_algebra_map, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end RenameSection

section EmbeddingSection
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)

def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose

theorem embedding_index (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2

def splitPowerCoordinates : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))

def substCoeffsHom {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom

def specializeAsUnivariate (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (splitPowerCoordinates e) P)).map (substCoeffsHom c)

theorem aeval_subst_eq_eval_specialize_as_univariate {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (DifferentialSpecialization.RationalExtensions.subst c P) =
        (specializeAsUnivariate e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [DifferentialSpecialization.RationalExtensions.subst, specializeAsUnivariate, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [DifferentialSpecialization.RationalExtensions.subst, map_add, Polynomial.map_add, Polynomial.eval₂_add,
        specializeAsUnivariate] at hp hq ⊢;
        rw [hp, hq]
  | mul_X p n hp =>
    simp only [DifferentialSpecialization.RationalExtensions.subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul,
        specializeAsUnivariate] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [splitPowerCoordinates, substCoeffsHom, optionEquivLeft_X_some]
    · simp [splitPowerCoordinates, substCoeffsHom, optionEquivLeft_X_none]
    · simp [splitPowerCoordinates, substCoeffsHom, optionEquivLeft_X_some]

end EmbeddingSection

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem bounded_relation_mono2 {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : hasSmallHeightRelation d r t)
    (hd : d ≤ d')
    (hr : r ≤ r') : hasSmallHeightRelation d' r' t :=
  let ⟨H, h0, hIndexWeightEq, hc, hWitness⟩ := h
  ⟨H, h0, hIndexWeightEq.trans hd, fun α => (hc α).trans hr, hWitness⟩

theorem bounded_relation_of_specialized_zero (relation : BoundedRelationOfPolynomialRoot) (z : ArithmeticCore.V.RationalPoint2 K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι)
    (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : Bounded2 g P) (hP0 :
        DifferentialSpecialization.RationalExtensions.subst c P ≠ 0)
    (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval
        (fun o => o.elim y fun t => x' t) (DifferentialSpecialization.RationalExtensions.subst c P) = 0) :
    hasSmallHeightRelation g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set auxPolynomial := specializeAsUnivariate e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [embedding_index]
  have hgen : auxPolynomial.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← aeval_subst_eq_eval_specialize_as_univariate, hw]
    exact hrel
  have hPolyNeZero : auxPolynomial ≠ 0 := by
    intro h0
    apply hP0
    have h1 := aeval_subst_eq_eval_specialize_as_univariate e c P (L := MvPolynomial (Option (Finset.univ.map e)) F)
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
          Subtype.ext (embedding_index e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := auxPolynomial.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ auxPolynomial :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hCoeffKNeZero : auxPolynomial.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hPolyNeZero
  have hConstantCoeffEq : R.coeff 0 = auxPolynomial.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have hEvalRZero : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, hRSpec⟩ := eval_mem_and_val_eval z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [hEvalRZero, val_zero2, hxe, hyv, Polynomial.eval₂_at_zero, hConstantCoeffEq] at hRSpec
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (splitPowerCoordinates e) P)).coeff k
  have hq : auxPolynomial.coeff k = DifferentialSpecialization.RationalExtensions.subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.univariate_coeff_bound_of_bounded
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename hP _)).2
      k) ?_ ?_
  · rw [← hq]
    exact hCoeffKNeZero
  · rw [← hq]
    simpa using hRSpec.symm

end Relation

section Bounds
variable {a : ℕ} {G : ℕ → ℕ}

theorem parameter_add_input_add_two_cube_le_growth (hG : AdmissibleGrowth a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem le_growth_function (hG : AdmissibleGrowth a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (parameter_add_input_add_two_cube_le_growth hG b)

theorem le_iterate (hG : AdmissibleGrowth a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((le_growth_function hG _).trans' (by omega))

theorem iterate_le_iterate_of_le4 (hG : AdmissibleGrowth a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤
    G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (le_iterate hG d b')

theorem mul_one_add_sq_le_growth (hG : AdmissibleGrowth a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤
    G M := by
  refine le_trans ?_ (parameter_add_input_add_two_cube_le_growth hG M)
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
  ⟨hq.1.trans h, fun k => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 h (hq.2 k)⟩

theorem is_standard_mono {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : Construction6.FrameSpecialization γ s Φ
    Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (hWitness : IsStandard g 𝓜 I) : IsStandard g' 𝓜 I :=
  ⟨hWitness.1, hWitness.2.1, hWitness.2.2.1.trans h,
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 h hWitness.2.2.2.1,
      univariate_coefficient_bound_mono h hWitness.2.2.2.2.1,
    fun f => univariate_coefficient_bound_mono h (hWitness.2.2.2.2.2.1 f), fun β =>
        DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 h (hWitness.2.2.2.2.2.2 β)⟩

theorem height_nonneg3 [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem quot_of_size_of_bounded_univariate_eval {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : Bounded2 N θ) (hCoeffBound18 : UnivariateCoefficientBound N el) (hdl : Bounded2 N dl) {v : F}
    (hD : evalParamsAndVars c (x ∘ e) dl ≠ 0)
    (hWitness : evalParamsAndVars c (x ∘ e) dl * v = evalAtRoot c (x ∘ e) (evalParamsAndVars c x θ) el)
             :
    QuotOfSize2 ((N + 1) ^ 2) (Sum.elim c x) v := by
  have hEvalRename : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = evalParamsAndVars c (x ∘ e) P := by
    intro P
    rw [aeval_rename, eval_pair_eq_aeval, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom =
      evalParamsAndVars c (x ∘ e) :=
    RingHom.ext fun P => by simpa using hEvalRename P
  have hIndexWeightEq := hCoeffBound18.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 ?_
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_sum
        _ _ fun i hi =>
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (?_ : N + i * N ≤ N + N * N)
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename
              (hCoeffBound18.2 i) _) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
      (by nlinarith) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename hdl _)
  · rw [hEvalRename]
    exact hD
  · rw [hEvalRename, hWitness]
    unfold evalAtRoot
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← eval_pair_eq_aeval]

end Model

end GrowthMonotone

end ArithBounds.ProjectiveEstimates.WittBounds
