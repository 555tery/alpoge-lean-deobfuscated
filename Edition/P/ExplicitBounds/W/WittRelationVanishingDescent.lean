/- Reading edition
Proves weight bookkeeping for Frobenius lifts, products and substitutions in relation
ideals, bounds auxiliary exponents by the prime threshold, and combines them to show
vanishing polynomials descend into relation spaces with controlled weight.
-/

import P.ExplicitBounds.S.ScaledWittMatrixSubstitutions
import P.ExplicitBounds.W.WittConstantCoefficientFrobeniusLift
import P.ExplicitBounds.W.WittLinearFamilyDecomposition
import P.ExplicitBounds.W.WittWeightFiltrationEvaluation
import P.ExplicitBounds.W.WeightAtMostProductMembership
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section chart2
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem factor_distinguished_power (m N G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s)
    {Q : CoordPolynomial K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ vanishingOrderSubmodule p K m N s) (hγ : Q ∈ weightAtMost p _ K 1 γ) :
    ∃ Q' : CoordPolynomial K fun _ : Fin (N + 1) => m + 1,
      Q = X ⟨(0, 0), Nat.succ_pos m⟩ ^ (p ^ m * G) * Q' ∧ Q' ∈ weightAtMost p _ K 1 (γ - G) := by
  classical
  set v₀ : CoordIndex fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
  set s₀ : WittMultiIndex fun _ : Fin (N + 1) => m + 1 := Finsupp.single v₀ (p ^ m * G)
  have hPPowPos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hle : ∀ a ∈ Q.support, s₀ ≤ a := by
    intro a ha
    have h1 : s ≤ (a v₀ : ℝ) / (p : ℝ) ^ m := ((mem_restrictSupport_iff K).1 hQ) ha
    intro v
    by_cases hWitness : v = v₀
    · subst hWitness
      simp only [s₀, Finsupp.single_eq_same]
      have h2 : ((p ^ m * G : ℕ) : ℝ) ≤ a v₀ := by
        push_cast
        rw [le_div_iff₀ hPPowPos] at h1
        nlinarith
      exact_mod_cast h2
    · simp only [s₀]
      rw [Finsupp.single_apply, if_neg (fun h => hWitness h.symm)]
      exact Nat.zero_le _
  have hWeightEqG : indexWeight p 1 s₀ = G := by
    simp only [s₀, indexWeight, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, coordWeight]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    field_simp
    ring
  refine ⟨∑ a ∈ Q.support, monomial (a - s₀) (Q.coeff a), ?_, ?_⟩
  · rw [X_pow_eq_monomial, Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_mul, one_mul, add_tsub_cancel_of_le (hle a ha)]
  · rw [mem_weightAtMost_iff]
    intro b hb
    obtain ⟨a, ha, hba⟩ : ∃ a ∈ Q.support, b = a - s₀ := by
      have := Finset.mem_of_subset (support_sum) hb
      simp only [Finset.mem_biUnion] at this
      obtain ⟨a, ha, hb'⟩ := this
      exact ⟨a, ha, Finset.mem_singleton.1 (support_monomial_subset hb')⟩
    have hsum : a = b + s₀ := by rw [hba, tsub_add_cancel_of_le (hle a ha)]
    have := (mem_weightAtMost_iff.1 hγ) a ha
    rw [hsum, multiIndexWeight_add, hWeightEqG] at this
    linarith
end chart2


section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem weightAtMost_mono_le {a b : ℝ} (h : a ≤ b) : weightAtMost p dep K 1 a ≤ weightAtMost p dep K 1 b :=
  fun _ hQ => mem_weightAtMost_iff.2 fun c hc => (mem_weightAtMost_iff.1 hQ c hc).trans h

private theorem weightAtMost_mul_le4 (a b : ℝ) : weightAtMost p dep K 1 a * weightAtMost p dep K 1 b ≤ weightAtMost p dep K 1 (a +
    b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weightAtMost hx hy

private theorem span_sup_weight_mono (v : CoordPolynomial K dep) (J : Submodule K (CoordPolynomial K dep)) {D D' : ℝ} (h : D ≤
    D') :
    Submodule.span K {v} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D ≤
      Submodule.span K {v} * weightAtMost p dep K 1 D' ⊔ J * weightAtMost p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (weightAtMost_mono_le p h)) (mul_le_mul' le_rfl (weightAtMost_mono_le p h))

omit [Fact p.Prime] in
private theorem frobeniusLift_X2 (m : ℕ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) = X (zerothWittCoord m l) ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem frobenius_lift_X_mem_weight_at_most_one2 (m : ℕ) (l : ι) : wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X
    l) ∈ weightAtMost p _ K 1 1 := by
  rw [frobeniusLift_X2, X_pow_eq_monomial, mem_weightAtMost_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), index_weight_zeroth_coord_pow]
end sub

section num
private theorem kappa_sum_le (N q d t : ℕ) :
    (importedKappa5 N t + 1) * (importedKappa14 N q d t + 1) + (importedKappa20 N q t + 1) * importedKappa12 N q d t *
        (1 + importedKappa20 N q t *
        importedKappa15 N q t) +
      importedKappa12 N q d t ≤ evaluationWeightBound N q d t := by
  unfold evaluationWeightBound
  have hr : importedKappa5 N t + 1 ≤ importedKappa12 N q d t := by
    unfold importedKappa12
    nlinarith [Nat.zero_le ((4 * importedKappa10 N q t + 3) * (importedKappa10 N q t + 1) * (importedKappa5 N t + 1)), Nat.zero_le
        (importedKappa10
        N q t)]
  set T := importedKappa12 N q d t
  set degreeBound := importedKappa14 N q d t
  set kappaFifteen := importedKappa15 N q t
  set x := importedKappa20 N q t
  set e := importedKappa13 N q d t
  set B := T * (e + 1) + degreeBound + kappaFifteen + x + 4 with hB
  have hTLeB : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : kappaFifteen + 1 ≤ B := by omega
  have hSumAddThreeLeB : degreeBound + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hBLeCube : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (importedKappa5 N t + 1) * (degreeBound + 1) ≤ B ^ 3 * (degreeBound + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans hTLeB).trans hBLeCube)
  have h2 : (x + 1) * T * (1 + x * kappaFifteen) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * kappaFifteen ≤ (x + 1) * (kappaFifteen + 1) := by nlinarith
    have e2 : T * ((x + 1) * (kappaFifteen + 1)) ≤ B * (B * B) := Nat.mul_le_mul hTLeB (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * kappaFifteen) ≤ (x + 1) * (T * ((x + 1) * (kappaFifteen + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := hTLeB.trans hBLeCube
  calc (importedKappa5 N t + 1) * (degreeBound + 1) + (x + 1) * T * (1 + x * kappaFifteen) + T
      ≤ B ^ 3 * (degreeBound + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (degreeBound + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ hSumAddThreeLeB
    _ = B ^ 4 := by ring

private theorem kappa14_le_primeBound (N q d t u : ℕ) : importedKappa14 N q d t ≤ importedKappa22 N q d t u := by
  unfold importedKappa22
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem one_le_primeBound (N q d t u : ℕ) : 1 ≤ importedKappa22 N q d t u := by
  unfold importedKappa22
  exact Nat.one_le_pow _ _ (by omega)

private theorem exponent_le_kappa15 (N q t : ℕ) (g : MatrixMultiIndex N q (importedKappa5 N t)) :
    multiIndexProductExponent N q t g ≤ importedKappa15 N
    q t := by
  unfold multiIndexProductExponent importedKappa15
  have h : (∑ i, (g.2 i : ℕ)) ≤ N * importedKappa5 N t := by
    calc (∑ i, (g.2 i : ℕ)) ≤ ∑ _i : Fin N, importedKappa5 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * importedKappa5 N t := by simp
  calc importedKappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - importedKappa8 N q ≤ importedKappa9 N q t * ((∑ i, (g.2 i : ℕ)) -
         1) := Nat.sub_le _ _
    _ ≤ importedKappa9 N q t * (N * importedKappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h)
    _ = importedKappa9 N q t * N * importedKappa5 N t := by ring
end num


section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem square_relation_mem :
    wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.squareInterp,
            i)) -
            wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.energy, i)) *
              ∏ g : MatrixMultiIndex N q (importedKappa5 N t), wittFrobeniusSubstitution p _
                  (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.u g,
                  i)) ^ multiIndexProductExponent N q t g ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
        (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) := by
  have h := frobenius_lift_substitution_property N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inl
      1))) i (one_le_primeBound N q d t u)
  convert h using 1
  simp [specializedRelations, multiIndexRelations, map_sub, map_mul, map_prod, map_pow]

private theorem bezout_relation_mem :
    (∑ g : MatrixMultiIndex N q (importedKappa5 N t), wittFrobeniusSubstitution p (fun _ :
        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
        (PrimeCoordinates.PrimeFieldClosure p)
        (X (MultiIndexPresentationVariable.A g, i)) * ∏ g' ∈ Finset.univ.erase g, wittFrobeniusSubstitution p _
            (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.u g',
            i)) ^ multiIndexProductExponent N q t g') -
        C ((M : PrimeCoordinates.PrimeFieldClosure p) ^ importedKappa15 N q t) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
        (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) := by
  have h := frobenius_lift_substitution_property N q d t u p R σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (one_le_primeBound N q d t u)
  convert h using 1
  simp [specializedRelations, multiIndexRelations, productExceptIndex, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem power_substitution_weight (J : Submodule K (CoordPolynomial K dep)) {φ' ψ' V : CoordPolynomial K dep} {S D :
    ℝ} (T : ℕ) (hS : 0 ≤ S)
    (hDNonneg6 : 0 ≤ D) (hφ : φ' ∈ weightAtMost p dep K 1 1) (hψ : ψ' ∈ weightAtMost p dep K 1 1) (hV : V ∈ weightAtMost p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : CoordPolynomial K dep}
    (hDataZ : Z ∈ Submodule.span K {V ^ T} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 (D + T * (1 + S)) ⊔
      J * weightAtMost p dep K 1 (D + T * (1 + S)) := by
  have hWeightBoundNonneg : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have hPsiPowWeight : ψ' ^ T ∈ weightAtMost p dep K 1 T := by simpa using pow_mem_weight_le hψ T
  have hGeomSumWeight : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ weightAtMost p dep K 1 (T * (1 +
      S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := mul_mem_weightAtMost (pow_mem_weight_le hφ j) (pow_mem_weight_le (mul_mem_weightAtMost hψ hV) (T - 1 - j))
    refine weightAtMost_mono_le p ?_ h1
    have hExponentSumLe : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * weightAtMost p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel hGeomSumWeight
  have hPowSpanLe : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * weightAtMost p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K {V ^ T} * weightAtMost p dep K 1 D ⊔ J * weightAtMost p
      dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 (D + T * (1 + S)) ⊔ J * weightAtMost p dep K 1 (D + T * (1
          + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ←
        mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * weightAtMost p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * weightAtMost p dep K 1 (T * (1 + S))) * weightAtMost p dep K 1 D :=
            mul_le_mul' hPowSpanLe le_rfl
        _ = Submodule.span K {φ' ^ T} * weightAtMost p dep K 1 D ⊔
              J * (weightAtMost p dep K 1 (T * (1 + S)) * weightAtMost p dep K 1 D) := by
                  rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (weightAtMost_mono_le p (by linarith))) (mul_le_mul'
              le_rfl ?_)
          refine (weightAtMost_mul_le4 p _ _).trans (weightAtMost_mono_le p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * weightAtMost p dep K 1 D) = J * (Submodule.span K {ψ' ^ T} *
        weightAtMost p dep K 1 D) := by
                rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * weightAtMost p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (weightAtMost_mul_le4 p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact hPsiPowWeight
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (weightAtMost_mono_le p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hDataZ)
end phi


section type
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)

private theorem ev_composite_eq (i : Fin d) (g : MatrixMultiIndex N q (importedKappa5 N t)) (a : Fin (N - 1) →
    WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => importedKappa10 N q t + 1) :
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (composedWittMatrixFamily p N q d t σ B M i g a) Q =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (scaledWittInputFamily p N q d t M i g a)
        (ev (PrimeCoordinates.PrimeFieldClosure p) _ (twistFamily p (PrimeCoordinates.PrimeFieldClosure p)
            (importedKappa10 N q t) N fun k => (g.2 k : ℕ))
          (ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p)
              (importedKappa10 N q t) N (inverseMappedMatrix p N q d σ B i
              g.1)) Q)) := by
  rw [composedWittMatrixFamily]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← ev_map_eq, ← ev_map_eq]

private theorem ev_distinguished_var (i : Fin d) (g : MatrixMultiIndex N q (importedKappa5 N t))
    (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin (N + 1) => importedKappa10 N q t + 1) (scaledWittInputFamily p N q d t M i g a)
        (X ⟨(0, 0), Nat.succ_pos (importedKappa10 N q t)⟩) = X (zerothWittCoord (importedKappa10 N q t)
            (MultiIndexPresentationVariable.u g, i)) := by
  refine (ev_X (K := PrimeCoordinates.PrimeFieldClosure p) (dep := fun _ : Fin (N + 1) => importedKappa10 N q t + 1) _ _).trans ?_
  simp [scaledWittInputFamily, wittVariables, zerothWittCoord]

private theorem prod_frobenius_pow_mem_weight (i : Fin d) (s : Finset (MatrixMultiIndex N q (importedKappa5 N t))) :
    (∏ g ∈ s, wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.u g, i)) ^
        multiIndexProductExponent N q t g) ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (∑ g ∈ s,
            (multiIndexProductExponent N q t g : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most_one2 p (K :=
        PrimeCoordinates.PrimeFieldClosure p) (ι := MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin
        d) (importedKappa10 N q t)
      (MultiIndexPresentationVariable.energy, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    have h := pow_mem_weight_le (frobenius_lift_X_mem_weight_at_most_one2 p (K :=
        PrimeCoordinates.PrimeFieldClosure p) (ι := MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d)
        (importedKappa10 N q t)
      (MultiIndexPresentationVariable.u g, i)) (multiIndexProductExponent N q t g)
    rw [mul_one] at h
    exact mul_mem_weightAtMost h ih

private theorem vanishing_descends_to_relation (hAux25 : DerivativePreservesVanishing) (hM : ¬ (p : ℤ) ∣ M)
    (hDetCoeffNeZero2 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (a : Fin (N - 1) → WittVector p
        (PrimeCoordinates.PrimeFieldClosure p))
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => importedKappa10 N q t + 1) (γ :
        ℝ) (hP : P ∈ exactWeight p _ _ 1 γ)
    (hGammaNonneg9 : 0 ≤ γ) (hγ : γ ≤ importedKappa22 N q d t u)
    (hVanish24 : ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ importedKappa5 N t) →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (twistFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N e)
          (ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p)
              (importedKappa10 N q t) N (inverseMappedMatrix p N q d σ B i
              f)) P) ∈
        vanishingOrderSubmodule p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N
            ((importedKappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - importedKappa8 N q) *
            importedKappa12 N q d t +
          (importedKappa10 N q t + 1) * (importedKappa5 N t + 1)))
    (g : MatrixMultiIndex N q (importedKappa5 N t)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRowCombination p N q d t (importedKappa10 N q t + 1) i a) P ∈
      Submodule.span (PrimeCoordinates.PrimeFieldClosure p)
          {wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
              importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
              (MultiIndexPresentationVariable.u g, i)) ^
            (multiIndexProductExponent N q t g * importedKappa12 N q d t)} * weightAtMost p _ _ 1 ((importedKappa5 N t + 1) * (γ + 1)) ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) *
              weightAtMost p _ _ 1 ((importedKappa5 N t + 1) *
              (γ + 1)) := by
  classical
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  have hr0 : (0 : ℝ) ≤ (importedKappa5 N t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (importedKappa5 N t : ℝ) := Nat.cast_nonneg _
  have hWeightMem7 : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 γ := mem_weightAtMost_iff.2 fun b hb =>
      (mem_exactWeight_iff.1 hP b hb).le
  have hPx : ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRowCombination p N q d t (importedKappa10 N q t + 1) i
      a) P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 γ := by
    have h := ev_mem_weightAtMost_of_scaled (fun _ : Fin N => importedKappa10 N q t + 1)
      (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
      (wittRowCombination p N q d t (importedKappa10 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using linear_family_coeff_weight_bound2 p N q d t i a j hl) hWeightMem7
    simpa using h
  by_cases hG : multiIndexProductExponent N q t g = 0
  · rw [hG, zero_mul, pow_zero]
    refine Submodule.mem_sup_left ?_
    rw [← one_mul (ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRowCombination p N q d t (importedKappa10 N q t + 1) i a) P)]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (weightAtMost_mono_le p (by
        nlinarith) hPx)
  set e : Fin N → ℕ := fun k => (g.2 k : ℕ) with heDef2
  have hELeKappa : ∀ k, e k ≤ importedKappa5 N t := fun k => Nat.lt_succ_iff.1 (g.2 k).isLt
  have hIndexEq : multiIndexProductExponent N q t g = importedKappa9 N q t * ((∑ k, e k) - 1) - importedKappa8 N q := rfl
  have hsum : 1 ≤ ∑ k, e k := by
    by_contra h
    push_neg at h
    apply hG
    rw [hIndexEq, Nat.lt_one_iff.1 h]
    simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have hSubtrahendLe : importedKappa8 N q ≤ importedKappa9 N q t * ((∑ k, e k) - 1) := by
    by_contra h
    push_neg at h
    exact hG (by rw [hIndexEq]; omega)
  have hProdCastEq : ((multiIndexProductExponent N q t g * importedKappa12 N q d t : ℕ) : ℝ) =
      (importedKappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - importedKappa8 N q) * importedKappa12 N q d t := by
    rw [hIndexEq, Nat.cast_mul, Nat.cast_sub hSubtrahendLe, Nat.cast_mul, Nat.cast_sub hsum]
    push_cast
    ring
  have hx : ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRowCombination p N q d t (importedKappa10 N q t + 1) i a) P =
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (composedWittMatrixFamily p N q d t σ B M i g a +
          substitutedInverseMatrixFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁
          j₂ i g a) P :=
    DFunLike.congr_fun (ev_eq_of_truncate_eq fun j => truncate_linear_family_decomposition p N q d t σ B
        matrixIndex M M₀ shiftCoeff2 j₁ j₂ hM
        hDetCoeffNeZero2 i g a j) P
  have hsplit := ev_add_sub_linear_mem_relation (k := importedKappa22 N q d t u) P hP hγ hr0
    (composedWittMatrixFamily p N q d t σ B M i g a) (substitutedInverseMatrixFamily p N q d t σ B matrixIndex
        M M₀ shiftCoeff2 j₁ j₂ i g a)
    (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))
        (scaledInverseMatrixFamily p N q d t σ B M i g a)
    (fun j l hl => inverse_substitution_coeff_weight_bound p N q d t σ B M i g a j hl)
    (fun j l hl => relation_linear_coeff_exact_weight p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (PrimeCoordinates.PrimeFieldClosure p) _ (composedWittMatrixFamily p N q d t σ B M i g a +
    substitutedInverseMatrixFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) P) (∑ I ∈
        (wittAdditionPullback p _ (PrimeCoordinates.PrimeFieldClosure p) P).support
        with indexWeight p 1 I < 1,
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (composedWittMatrixFamily p N q d t σ B M i g a)
          (D p (PrimeCoordinates.PrimeFieldClosure p) I P) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (substitutedInverseMatrixFamily p N q d t σ B matrixIndex
            M M₀ shiftCoeff2 j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (weightAtMost_mono_le p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : indexWeight p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hEvalEstimate := hAux25 p (PrimeCoordinates.PrimeFieldClosure p) N (importedKappa5 N t)
      (importedKappa10 N q t) 1 (inverseMappedMatrix p N q d σ B i g.1) e P _
    (mapped_inverse_det_coeff_zero_ne_zero (p := p) (N := N) (q := q) (d := d) σ B hDetCoeffNeZero2 i g.1) hELeKappa (hVanish24 g.1
        e he0 hELeKappa) I
    (by exact_mod_cast hI1.le)
  have hEvalE : ev (PrimeCoordinates.PrimeFieldClosure p) _ (twistFamily p (PrimeCoordinates.PrimeFieldClosure p)
      (importedKappa10 N q t) N e)
      (ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p)
          (importedKappa10 N q t) N (inverseMappedMatrix p N q d σ B i g.1))
        (D p (PrimeCoordinates.PrimeFieldClosure p) I P)) ∈
      vanishingOrderSubmodule p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N
          ((multiIndexProductExponent N q t g * importedKappa12 N q d t : ℕ) : ℝ) := by
    rw [hProdCastEq]
    convert hEvalEstimate using 2
    push_cast
    ring
  have hExponentEstimate := power_scaled_matrix_ev_weight_bound (p := p) (N := N) (t :=
      t) (importedKappa10 N q t) e hELeKappa (inverseMappedMatrix p N q d
      σ B i g.1)
    (mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 (diff_mem_weight_eq I hP) b hb).le)
  obtain ⟨Q', hQ', hQEval2⟩ := factor_distinguished_power p (importedKappa10 N q t) N (multiIndexProductExponent N q t g *
      importedKappa12 N q d t)
    le_rfl hEvalE hExponentEstimate
  have hbase : ev (PrimeCoordinates.PrimeFieldClosure p) _ (composedWittMatrixFamily p N q d t σ B M i g a)
      (D p (PrimeCoordinates.PrimeFieldClosure p) I P) =
      wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
          importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.u
              g, i)) ^
              (multiIndexProductExponent N q t g * importedKappa12 N q d t) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (scaledWittInputFamily p N q d t M i g a) Q' := by
    rw [ev_composite_eq, hQ', map_mul, map_pow, ev_distinguished_var, frobeniusLift_X2, ← pow_mul]
  have hEvalQMem : ev (PrimeCoordinates.PrimeFieldClosure p) _ (scaledWittInputFamily p N q d t M i g a) Q' ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 ((importedKappa5 N t + 1) * γ) := by
    have h := ev_mem_weightAtMost_of_scaled (fun _ : Fin (N + 1) => importedKappa10 N q t + 1)
      (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
          (scaledWittInputFamily p N q d t M i g
          a) zero_le_one
      (fun k l hl => by simpa using substitution_family_coeff_weight_bound p N q d t M i g a k hl) hQEval2
    refine weightAtMost_mono_le p ?_ h
    have : (0 : ℝ) ≤ ((multiIndexProductExponent N q t g * importedKappa12 N q d t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hEvalMonomialMem : ev (PrimeCoordinates.PrimeFieldClosure p) _ (substitutedInverseMatrixFamily p N q d
      t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a) (monomial I 1) ∈
      weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (importedKappa5 N t + 1) := by
    have hMonomialWeight : (monomial I (1 : PrimeCoordinates.PrimeFieldClosure p)) ∈ weightAtMost p (fun _ : Fin N =>
        importedKappa10 N q t +
        1) (PrimeCoordinates.PrimeFieldClosure p) 1
        (indexWeight p 1 I) := mem_weightAtMost_iff.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := ev_mem_weightAtMost_of_scaled (fun _ : Fin N => importedKappa10 N q t + 1)
      (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
          (substitutedInverseMatrixFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2
          j₁ j₂ i g a) hr0
      (fun j l hl => relation_correction_coeff_weight_bound p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i g a j hl) hMonomialWeight
    exact weightAtMost_mono_le p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact weightAtMost_mono_le p (by nlinarith) (mul_mem_weightAtMost hEvalQMem hEvalMonomialMem)
end type


section top

theorem relation_weight_assembly : ExactWeightEvaluationReduction := by
  intro hAux25 N q d t u hN hd p _ hkp R _ σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hM hDetCoeffNeZero2 i a P γ hP hγ hVanish24
  classical
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeCoordinates.PrimeFieldClosure p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, energyScaledEvaluation, map_zero, mul_zero]
    exact zero_mem _
  have hGammaNonneg9 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← mem_exactWeight_iff.1 hP b (mem_support_iff.2 hb)]
    exact indexWeight_nonneg (fun _ => zero_le_one) b
  have hGammaLe : γ ≤ importedKappa22 N q d t u := hγ.trans (by exact_mod_cast kappa14_le_primeBound N q d t u)
  have hr0 : (0 : ℝ) ≤ (importedKappa5 N t : ℝ) := Nat.cast_nonneg _
  set J := relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
    (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) with hIndexJ
  set D : ℝ := ((importedKappa5 N t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (PrimeCoordinates.PrimeFieldClosure p) _ (wittRowCombination p N q d t (importedKappa10 N q t + 1) i
      a) P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 D := by
    have hWeightMem7 : P ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 γ :=
        mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 hP b hb).le
    have h := ev_mem_weightAtMost_of_scaled (fun _ : Fin N => importedKappa10 N q t + 1)
      (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1)
      (wittRowCombination p N q d t (importedKappa10 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using linear_family_coeff_weight_bound2 p N q d t i a j hl) hWeightMem7
    refine weightAtMost_mono_le p ?_ h
    nlinarith
  have hc : ((M : PrimeCoordinates.PrimeFieldClosure p) ^ importedKappa15 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p M).1 h)
  have h4 := mem_span_prod_pow_of_mem_each p J
    (fun g => wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.u g, i)))
    (fun g => wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p) (X
        (MultiIndexPresentationVariable.A g, i)))
    (multiIndexProductExponent N q t) (importedKappa12 N q d t) _ hc (fun g =>
        frobenius_lift_X_mem_weight_at_most_one2 p _ _) (fun g => frobenius_lift_X_mem_weight_at_most_one2 p _ _)
    (bezout_relation_mem p N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ i) hPx
    (fun g => vanishing_descends_to_relation p N q d t u σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ hAux25 hM
        hDetCoeffNeZero2 i a P γ hP hGammaNonneg9
        hGammaLe hVanish24 g)
  rw [Nat.cast_sum] at h4
  have hS0 : (0 : ℝ) ≤ ∑ g : MatrixMultiIndex N q (importedKappa5 N t), (multiIndexProductExponent N q t g : ℝ) :=
    Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have hDegreeSumNonneg : (0 : ℝ) ≤ D + Fintype.card (MatrixMultiIndex N q (importedKappa5 N t)) * importedKappa12 N q d t *
      (1 + ∑ g : MatrixMultiIndex N q (importedKappa5 N t), (multiIndexProductExponent N q t g : ℝ)) := by
    have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
    exact add_nonneg hD0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by
        linarith))
  have h5 := power_substitution_weight p J (importedKappa12 N q d t) hS0 hDegreeSumNonneg (frobenius_lift_X_mem_weight_at_most_one2
      p _ _) (frobenius_lift_X_mem_weight_at_most_one2 p _ _)
    (prod_frobenius_pow_mem_weight p N q d t i Finset.univ) (square_relation_mem p N q d t u σ B matrixIndex M M₀
        shiftCoeff2 j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine span_sup_weight_mono p _ _ ?_ h5
  have hcard : (Fintype.card (MatrixMultiIndex N q (importedKappa5 N t)) : ℝ) = importedKappa20 N q t := by
    simp [MatrixMultiIndex, importedKappa20, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hIndexSumLe : ∑ g : MatrixMultiIndex N q (importedKappa5 N t), (multiIndexProductExponent N q t g :
      ℝ) ≤ importedKappa20 N q t * importedKappa15 N q t := by
    calc ∑ g : MatrixMultiIndex N q (importedKappa5 N t), (multiIndexProductExponent N q t g : ℝ) ≤ ∑ _g :
        MatrixMultiIndex N q (importedKappa5 N t), (importedKappa15
           N q t : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast exponent_le_kappa15 N q t g
      _ = importedKappa20 N q t * importedKappa15 N q t := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have hCombinedBound : (((importedKappa5 N t + 1) * (importedKappa14 N q d t + 1) + (importedKappa20 N q t +
      1) * importedKappa12 N q d t *
      (1 + importedKappa20 N q t * importedKappa15 N q t) + importedKappa12 N q d t : ℕ) : ℝ) ≤ evaluationWeightBound N q d t := by
    exact_mod_cast kappa_sum_le N q d t
  push_cast at hCombinedBound
  rw [hcard, hD]
  have hT : (0 : ℝ) ≤ importedKappa12 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ importedKappa20 N q t := Nat.cast_nonneg _
  have h1 : ((importedKappa5 N t : ℝ) + 1) * (γ + 1) ≤ ((importedKappa5 N t : ℝ) + 1) * (importedKappa14 N q d t + 1) := by
    have : γ ≤ importedKappa14 N q d t := hγ
    nlinarith
  have h2 : (importedKappa20 N q t : ℝ) * importedKappa12 N q d t * (1 + ∑ g : MatrixMultiIndex N q (importedKappa5 N t),
      (multiIndexProductExponent N q t g
      : ℝ)) ≤
      importedKappa20 N q t * importedKappa12 N q d t * (1 + importedKappa20 N q t * importedKappa15 N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hT)
  have h3 : (importedKappa12 N q d t : ℝ) * (1 + ∑ g : MatrixMultiIndex N q (importedKappa5 N t),
      (multiIndexProductExponent N q t g : ℝ)) ≤
      importedKappa12 N q d t * (1 + importedKappa20 N q t * importedKappa15 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end ArithBounds.SubspaceTheorem2
