/- Reading edition
Establishes monotonicity lemmas for polynomial bounds and algebraic size, derivation chain
rules, and dual-derivation basis expansions to prove the spanning specialization reduction
from box estimates and quotient bounds.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.L.LocalPointEvaluationArithmetic
import P.Arithmetic.T.TangentSpecializationByUniqueness

noncomputable section

namespace ArithmeticCore.TangentBounds

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly (val_zero2 mem_and_val_mul val_sum7)
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep.TangentSpecialization (aeval_mem_and_val_eq2 val_ite_one_zero)

namespace SpecializedDerivationEstimates

theorem bounded_mono151 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptional_mono {σ R : Type} [CommRing R] {e e' : ℕ} (h : e ≤ e') {t : σ → R}
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, h0, hb, he⟩ := ht
  exact ⟨H, h0, bounded_mono151 h hb, he⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : AlgOfSize2 e y x) : AlgOfSize2 e' y x :=
  exceptional_mono h hx

theorem alg_of_size_zero {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize2 1 y 0 :=
  ⟨X none, X_ne_zero _, (polynomial_bound_properties2 (Option τ) Empty 0 0 0 0).2.2.1 none, by simp⟩

theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem val_inv_properties {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {f : K} (hf : f ∈ z.A) (hi : f⁻¹ ∈ z.A)
    (h0 : f ≠ 0) : z.val f⁻¹ = (z.val f)⁻¹ ∧ z.val f ≠ 0 := by
  have h1 : z.val f * z.val f⁻¹ = 1 := by
    rw [← mem_and_val_mul z hf hi, mul_inv_cancel₀ h0, ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_one2]
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

theorem derivation_aeval_eq_sum_pderiv23 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem sum_smul_derivation_apply {K τ : Type} [Field K] [CharZero K] [Fintype τ] (c : τ → K)
    (D : τ → Derivation ℚ K K) (u : K) : (∑ a, c a • D a) u = ∑ a, c a * D a u := by
  simp

theorem exists_dual_derivations (dual : LogJacobianBounds.DualDerivationsExist2) {K : Type} [Field K] [CharZero K] {n : ℕ} {v : Fin n → K}
    (hWitness : AlgebraicIndependent ℚ v) :
    ∃ δ : Fin n → Derivation ℚ K K, ∀ t s, δ t (v s) = if t = s then 1 else 0 := by
  classical
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range v) hWitness.to_subtype_range
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, hD⟩ := dual K ⊥ t ((↑) : t → K) hbot
  refine ⟨fun i => D ⟨v i, hst ⟨i, rfl⟩⟩, fun i j => ?_⟩
  rw [hD ⟨v i, hst ⟨i, rfl⟩⟩ ⟨v j, hst ⟨j, rfl⟩⟩]
  simp [Subtype.ext_iff, hWitness.injective.eq_iff]

theorem derivation_eq_sum_smul_of_dual (ext : LogJacobianBounds.DerivationBasisExtensionality) (E : IndependentParameterField) [DecidableEq E.τ] (D : E.τ → Derivation ℚ E.K E.K)
    (hy : IsTranscendenceBasis ℚ E.y) (hD : ∀ i j, D i (E.y j) = if i = j then 1 else 0)
    (d : Derivation ℚ E.K E.K) : d = ∑ a, d (E.y a) • D a := by
  classical
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ E.K)).1 hy
  refine sub_eq_zero.1 (ext E.K ⊥ E.K E.τ E.y hbot _ (fun q hq => ?_) fun j => ?_)
  · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hq
    rw [Derivation.sub_apply, sum_smul_derivation_apply]
    simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
  · rw [Derivation.sub_apply, sum_smul_derivation_apply]
    simp [hD]

theorem growth_le_lift_of_le_iterate {G G' : ℕ → ℕ} (hL : Lift G G') {g k x : ℕ} (hk : k ≤ 98) (hx : x ≤ G^[k] g) : G x ≤ G' g :=
  hL.le (hL.1.growth_le_step hx) (by omega)

end SpecializedDerivationEstimates

open SpecializedDerivationEstimates in
theorem spanning_specialization_reduction : SpanningSpecializationReduction := by
  intro dual ext G G' hL additionLawsExistIff cramer E _ g ι F _ _ x D z hy hD hF hgen
  obtain ⟨arithmetic, independence, dependent, -, -, -, -, deriv, -⟩ := additionLawsExistIff
  obtain ⟨hτ, -, hx⟩ := hF
  have hG := hL.1
  have hMemFamily : ∀ {f : E.K} {e : ℕ}, AlgOfSize2 e E.y f → e ≤ G' g → f ∈ z.A :=
    fun hf he => hgen _ (alg_of_size_mono2 he hf)
  have hZero := alg_of_size_zero E.y
  have h12 : G 1 ≤ G^[2] g := hG.growth_le_step (i := 1) (Nat.one_le_of_lt (hG.lowerTail g))
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ 1 → AlgOfSize2 (G^[2] g) E.y (m : E.K) :=
    fun m hm => alg_of_size_mono2 h12 ((arithmetic E 1 0 0 hZero hZero).2.2.2.2.2 m hm)
  have h1 : AlgOfSize2 (G^[2] g) E.y (1 : E.K) := by simpa using hint 1 (by norm_num)
  have h0 : AlgOfSize2 (G^[2] g) E.y (0 : E.K) := by simpa using hint 0 (by norm_num)
  have hg2 : g ≤ G^[2] g := hG.le_growth_iterate 2 g
  have hD2 : ∀ a, E.StructuralData (G^[2] g) fun i => D a (E.y i) := fun a =>
    ⟨hτ.trans hg2, hτ.trans hg2, fun i => by simp only [hD]; split_ifs; exacts [h1, h0]⟩
  have hCoeff2 : ∀ a l, AlgOfSize2 (G (G^[2] g)) E.y (D a (x l)) :=
    fun a l => deriv E (G^[2] g) (D a) (x l) (hD2 a) (alg_of_size_mono2 hg2 (hx l))
  have hDerivMem2 : ∀ a l, D a (x l) ∈ z.A := fun a l => hMemFamily (hCoeff2 a l) (growth_le_lift_of_le_iterate hL (k := 2) (by norm_num) le_rfl)
  have hXMem6 : ∀ l, x l ∈ z.A := fun l => hMemFamily (hx l) (hL.le (x := g) (i := 0) le_rfl (by norm_num))
  have hInvMemA : ∀ l, (x l)⁻¹ ∈ z.A := fun l =>
    hMemFamily (arithmetic E g _ _ (hx l) (hx l)).2.2.2.1 (growth_le_lift_of_le_iterate hL (k := 0) (by norm_num) le_rfl)
  have hxA : ∀ l, x l ∈ z.A ∧ z.val (x l) = (z.val ∘ x) l := fun l => ⟨hXMem6 l, rfl⟩
  refine ⟨fun a l => ?_, fun a => ?_, ?_⟩
  ·
    by_cases hl : x l = 0
    · simp [hl, val_zero2]
    · rw [div_eq_mul_inv, mem_and_val_mul z (hDerivMem2 a l) (hInvMemA l), (val_inv_properties z (hXMem6 l) (hInvMemA l) hl).1, div_eq_mul_inv]
  ·
    intro p hp hp0
    have hpx : aeval x p = 0 := by
      by_contra hNonzero
      have hm := aeval_mem_and_val_eq2 z x (z.val ∘ x) hxA p
      have hAtomCount2 : AlgOfSize2 (G g) E.y (aeval x p) :=
        (independence E g ι).1 x _ hx ⟨p, 1, hp, bounded_one g, by simp, by simp⟩
      have hi : (aeval x p)⁻¹ ∈ z.A :=
        hMemFamily (arithmetic E (G g) _ _ hAtomCount2 hAtomCount2).2.2.2.1 (growth_le_lift_of_le_iterate hL (k := 1) (by norm_num) le_rfl)
      exact (val_inv_properties z hm.1 hi hNonzero).2 (hm.2.trans hp0)
    have hc := derivation_aeval_eq_sum_pderiv23 (D a) x p
    rw [hpx, map_zero] at hc
    have hWitness := congrArg z.val hc
    rw [val_zero2 z, val_sum7 z Finset.univ (fun l => aeval x (pderiv l p) * D a (x l))
      fun l _ => z.A.mul_mem (aeval_mem_and_val_eq2 z x _ hxA (pderiv l p)).1 (hDerivMem2 a l)] at hWitness
    refine Eq.trans ?_ hWitness.symm
    simp only [weightTarget]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mem_and_val_mul z (aeval_mem_and_val_eq2 z x _ hxA (pderiv l p)).1 (hDerivMem2 a l), (aeval_mem_and_val_eq2 z x _ hxA (pderiv l p)).2,
      mul_comm]
  ·
    intro n hn T
    by_cases hind : AlgebraicIndependent ℚ (x ∘ T)
    · right
      obtain ⟨δ, hδ⟩ := exists_dual_derivations dual hind
      have hDeltaPos : ∀ t s, δ t (x (T s)) = if t = s then 1 else 0 := hδ
      have hg3 : g ≤ G (G^[2] g) := hg2.trans (hG.lowerTail _).le
      have hSolution : ∀ t, ∃ c : E.τ → E.K, ∀ s,
          ∑ a, z.val (D a (x (T s))) * z.val (c a) = if t = s then 1 else 0 := by
        intro t
        obtain ⟨c, hc, hcs⟩ := cramer E (G (G^[2] g)) ⊤ (Fin n) E.τ (fun s a => D a (x (T s)))
          (fun s => if t = s then 1 else 0) (hτ.trans hg3)
          (fun s => ⟨⟨IntermediateField.mem_top, by
            split_ifs
            exacts [alg_of_size_mono2 (hG.lowerTail _).le h1, alg_of_size_mono2 (hG.lowerTail _).le h0]⟩,
            fun a => ⟨IntermediateField.mem_top, hCoeff2 a (T s)⟩⟩)
          ⟨fun a => δ t (E.y a), fun s => by
            show ∑ a, D a (x (T s)) * δ t (E.y a) = if t = s then 1 else 0
            have h := DFunLike.congr_fun (derivation_eq_sum_smul_of_dual ext E D hy hD (δ t)) (x (T s))
            rw [hDeltaPos t s, sum_smul_derivation_apply] at h
            rw [h]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _⟩
        have hCMem : ∀ a, c a ∈ z.A := fun a =>
          hMemFamily (hc a).2 (growth_le_lift_of_le_iterate hL (k := 3) (by norm_num) (hG.growth_le_step le_rfl))
        refine ⟨c, fun s => ?_⟩
        have h2 : z.val (∑ a, D a (x (T s)) * c a) = z.val (if t = s then (1 : E.K) else 0) := congrArg z.val (hcs s)
        rw [val_ite_one_zero, val_sum7 z Finset.univ (fun a => D a (x (T s)) * c a)
          fun a _ => z.A.mul_mem (hDerivMem2 a (T s)) (hCMem a)] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun a _ => (mem_and_val_mul z (hDerivMem2 a (T s)) (hCMem a)).symm
      choose c hc using hSolution
      rw [Fintype.linearIndependent_iff]
      intro μ hμ t
      have hAtZero : ∀ a, ∑ s, μ s * z.val (D a (x (T s))) = 0 := fun a => by
        simpa [Finset.sum_apply] using congrFun hμ a
      calc μ t = ∑ s, μ s * (if t = s then 1 else 0) := by simp
        _ = ∑ s, μ s * ∑ a, z.val (D a (x (T s))) * z.val (c t a) :=
          Finset.sum_congr rfl fun s _ => by rw [hc t s]
        _ = ∑ a, (∑ s, μ s * z.val (D a (x (T s)))) * z.val (c t a) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by simp [hAtZero]
    · left
      obtain ⟨H, hHNonneg, hErrorBound, hHNonneg2⟩ := dependent E g (Fin n) (x ∘ T) ⟨hτ, by simpa using hn, fun s => hx (T s)⟩ hind
      refine ⟨H, hHNonneg, bounded_mono151 (hL.le (x := G g) (i := 1) le_rfl (by norm_num)) hErrorBound, ?_⟩
      have hm := aeval_mem_and_val_eq2 z (x ∘ T) (z.val ∘ x ∘ T) (fun s => hxA (T s)) H
      exact hm.2.symm.trans (by rw [hHNonneg2, val_zero2])

end ArithmeticCore.TangentBounds
