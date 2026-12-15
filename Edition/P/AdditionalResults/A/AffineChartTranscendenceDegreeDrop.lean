/- Reading edition
Uses prime vanishing ideals on normalized affine charts and strict decreases in
transcendence degree to derive a two-step dimension bound for additional homogeneous
equations.
-/

import P.AdditionalResults.P.PolynomialVanishingAcrossFieldExtensions
import P.AdditionalResults.R.RadicalIdealsFromChartDivisibility
import P.Consequences.Z.ZariskiDimensionOfPointSets

namespace AbelianSetting2

namespace CodimensionTwoHeightTransfer

open MvPolynomial ArithmeticResults.LogCotangent2 HomogeneousGenericPoints

section GaussianRayAgreement

variable {k : Type} [Field k] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k} {E : Type} [Field E]
  [Algebra k E]

private theorem constrained_zero_smul (hρ : Homogeneous2 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {y : Fin (r + 1) → E} (hy : IsConstrainedCommonZero ρ S y) {u : E} (hu : u ≠ 0) :
    IsConstrainedCommonZero ρ S (u • y) := by
  refine ⟨hy.1.smul hρ hu, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := hS p hp
  rw [aeval_smul_of_isHomogeneous19 hm, hy.2 p hp, mul_zero]

private def chartVanishingIdeal3 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k))
    (E : Type) [Field E] [Algebra k E] (b : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {a | ∀ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y → y b = 1 → aeval y a = 0}
  add_mem' {a c} ha hc y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha hc
    rw [map_add, ha y hy hyb, hc y hy hyb, add_zero]
  zero_mem' y _ _ := map_zero _
  smul_mem' c a ha y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha
    rw [smul_eq_mul, map_mul, ha y hy hyb, mul_zero]

private theorem mem_chartVanishingIdeal_iff {S : Set (MvPolynomial (Fin (r + 1)) k)} {b : Fin (r + 1)}
    {a : MvPolynomial (Fin (r + 1)) k} :
    a ∈ chartVanishingIdeal3 ρ S E b ↔ ∀ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y → y b = 1 → aeval y a = 0 :=
  Iff.rfl

private theorem coordinate_mul_vanishes_of_chart_mem (hρ : Homogeneous2 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {b : Fin (r + 1)} {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (hq2 : q ∈ chartVanishingIdeal3 ρ S E b) {y : Fin (r + 1) → E} (hy : IsConstrainedCommonZero ρ S y) :
    aeval y (X b * q) = 0 := by
  rw [map_mul, aeval_X]
  by_cases hyb : y b = 0
  · rw [hyb, zero_mul]
  · have h := mem_chartVanishingIdeal_iff.1 hq2 _ (constrained_zero_smul hρ hS hy (inv_ne_zero hyb)) (by simp [hyb])
    rw [aeval_smul_of_isHomogeneous19 hq] at h
    rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (inv_ne_zero hyb)), mul_zero]

private theorem chart_vanishing_ideal_isPrime (hρ : Homogeneous2 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : IsIrreducibleZeroLocus ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y ∧ y b = 1) : (chartVanishingIdeal3 ρ S E b).IsPrime := by
  have hBAux2 : ¬ ∀ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y → aeval y (X b : MvPolynomial (Fin (r + 1)) k) = 0 := by
    obtain ⟨y, hy, hyb⟩ := hb
    exact fun h => by simpa [hyb] using h y hy
  refine ⟨fun h => ?_, fun {a c} hac => ?_⟩
  · obtain ⟨y, hy, hyb⟩ := hb
    have := mem_chartVanishingIdeal_iff.1 ((Ideal.eq_top_iff_one _).1 h) y hy hyb
    simp at this
  · obtain ⟨A, hA, hAa⟩ := exists_homogeneous_chart_extension a b a.totalDegree le_rfl
    obtain ⟨C, hC, hCAux⟩ := exists_homogeneous_chart_extension c b c.totalDegree le_rfl
    have hAC : A * C ∈ chartVanishingIdeal3 ρ S E b := mem_chartVanishingIdeal_iff.2 fun y hy hyb => by
      rw [map_mul, hAa E y hyb, hCAux E y hyb, ← map_mul]
      exact mem_chartVanishingIdeal_iff.1 hac y hy hyb
    have h1 := hirr.2 (X b) (A * C) 1 _ (isHomogeneous_X k b) (hA.mul hC)
      fun y hy => coordinate_mul_vanishes_of_chart_mem hρ hS (hA.mul hC) hAC hy
    refine (hirr.2 A C _ _ hA hC (h1.resolve_left hBAux2)).imp (fun h => ?_) (fun h => ?_)
    · exact mem_chartVanishingIdeal_iff.2 fun y hy hyb => by rw [← hAa E y hyb]; exact h y hy
    · exact mem_chartVanishingIdeal_iff.2 fun y hy hyb => by rw [← hCAux E y hyb]; exact h y hy

private theorem not_mem_chart_ideal_of_nonvanishing (hρ : Homogeneous2 ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : IsIrreducibleZeroLocus ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y ∧ y b = 1) {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (hq2 : ¬ ∀ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y → aeval y q = 0) :
    q ∉ chartVanishingIdeal3 ρ S E b := fun h => by
  rcases hirr.2 (X b) q 1 m (isHomogeneous_X k b) hq fun y hy => coordinate_mul_vanishes_of_chart_mem hρ hS hq h hy with h' | h'
  · obtain ⟨y, hy, hyb⟩ := hb
    simpa [hyb] using h' y hy
  · exact hq2 h'

private theorem eval_eq_zero_of_chart_ideal_mem [IsAlgClosed E] {S : Set (MvPolynomial (Fin (r + 1)) k)}
    {L : Type} [Field L] [Algebra k L] {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hxb : x b = 1)
    (hRhoEvalZero : ∀ i, aeval x (ρ i) = 0) (hxS : ∀ p ∈ S, aeval x p = 0) {a : MvPolynomial (Fin (r + 1)) k}
    (ha : a ∈ chartVanishingIdeal3 ρ S E b) : aeval x a = 0 := by
  refine aeval_eq_zero_of_vanishes_on_algClosed_zeros (E := E) (S ∪ Set.range ρ ∪ {X b - 1}) x ?_ a fun y hy => ?_
  · rintro s ((hs | ⟨i, rfl⟩) | hs)
    · exact hxS s hs
    · exact hRhoEvalZero i
    · rw [Set.mem_singleton_iff.1 hs]
      simp [hxb]
  · have hyb : y b = 1 := by
      have h := hy (X b - 1) (by simp)
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    refine mem_chartVanishingIdeal_iff.1 ha y ⟨⟨fun h => ?_, fun i => hy _ (by simp)⟩, fun p hp => hy p (by simp [hp])⟩ hyb
    have := congrFun h b
    simp [hyb] at this

private theorem trdeg_quotient_lt_of_prime_lt {N : ℕ} {P₀ P : Ideal (MvPolynomial (Fin N) k)} [P₀.IsPrime] [P.IsPrime]
    (h : P₀ < P) :
    Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P) < Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P₀) := by
  by_contra hle
  push_neg at hle
  haveI : Algebra.FiniteType k (MvPolynomial (Fin N) k ⧸ P₀) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P₀) (Ideal.Quotient.mkₐ_surjective k P₀)
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := k) (S := MvPolynomial (Fin N) k ⧸ P₀))
  exact h.ne (nonzeroAnnihilatorOfDegreeBound.ReductionPreservesDimension.eq_of_le_of_trdeg_le h.le (by rw [← hd]; exact hle) hd.le)

open IntermediateField.algebraAdjoinAdjoin in
private theorem trdeg_field_adjoin_eq_algebra_adjoin {L : Type} [Field L] [Algebra k L] (s : Set L) :
    Algebra.trdeg k (IntermediateField.adjoin k s) = Algebra.trdeg k (Algebra.adjoin k s) := by
  haveI : FaithfulSMul k (Algebra.adjoin k s) :=
    (faithfulSMul_iff_algebraMap_injective k _).2 (algebraMap k _).injective
  rw [← trdeg_add_eq k (Algebra.adjoin k s) (A := IntermediateField.adjoin k s),
    trdeg_eq_zero (R := Algebra.adjoin k s) (A := IntermediateField.adjoin k s), add_zero]

private theorem cardinal_add_one_le_of_lt {a b : Cardinal} (h : a < b) : a + 1 ≤ b :=
  (Cardinal.add_one_le_succ a).trans (Order.succ_le_of_lt h)

end GaussianRayAgreement

variable {k E : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] {r n n' : ℕ}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

theorem trdeg_adjoin_add_two_le_trdeg (hρ : Homogeneous2 ρ) (hirr : IsIrreducibleZeroLocus ρ ∅ E) {K : Type} [Field K] [Algebra k K]
    {ξ : Fin (r + 1) → K}
    (hXiSpan : ∀ i, aeval ξ (ρ i) = 0)
    (hξ : ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, IsNonzeroCommonZero ρ y → y b = 1 → aeval y a = 0))
    (hAeval2 : ∀ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → E, IsNonzeroCommonZero ρ y → aeval y q = 0))
    (σ : Fin n' → MvPolynomial (Fin (r + 1)) k) (hσ : Homogeneous2 σ)
    (hW : ∀ S : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S, ∃ m, p.IsHomogeneous m) → IsIrreducibleZeroLocus ρ S E →
      (∀ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y → ∀ i, aeval y (σ i) = 0) →
      ∃ S' : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ IsIrreducibleZeroLocus ρ S' E ∧
        (∀ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S y → IsConstrainedCommonZero ρ S' y) ∧
        (∃ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S' y ∧ ¬ IsConstrainedCommonZero ρ S y) ∧
        ∃ y : Fin (r + 1) → E, IsNonzeroCommonZero ρ y ∧ ¬ IsConstrainedCommonZero ρ S' y)
    (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L) (hxb : x b = 1)
    (hRhoEvalZero : ∀ i, aeval x (ρ i) = 0) (hSigmaX : ∀ i, aeval x (σ i) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K := by
  classical
  set xLeft : Set (MvPolynomial (Fin (r + 1)) k) := {p | (∃ m, p.IsHomogeneous m) ∧ aeval x p = 0}
  have hHomogeneous9 : ∀ p ∈ xLeft, ∃ m, p.IsHomogeneous m := fun p hp => hp.1
  have hVanishAtX : ∀ p ∈ xLeft, aeval x p = 0 := fun p hp => hp.2
  have hEvalZero : ∀ q : MvPolynomial (Fin (r + 1)) k, (∀ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ xLeft y → aeval y q = 0) →
      aeval x q = 0 := fun q hq =>
    eval_eq_zero_of_chart_ideal_mem (E := E) (b := b) hxb hRhoEvalZero hVanishAtX (mem_chartVanishingIdeal_iff.2 fun y hy _ => hq y hy)
  have hy0 : ∃ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ xLeft y ∧ y b = 1 := by
    by_contra h
    push_neg at h
    have := eval_eq_zero_of_chart_ideal_mem (E := E) (ρ := ρ) (S := xLeft) (a := 1) hxb hRhoEvalZero hVanishAtX
      (mem_chartVanishingIdeal_iff.2 fun y hy hyb => absurd hyb (h y hy))
    simp at this
  have hSystem3 : IsIrreducibleZeroLocus ρ xLeft E := by
    obtain ⟨y, hy, -⟩ := hy0
    refine ⟨⟨y, hy⟩, fun p q a c hp hq hpq => ?_⟩
    have hx := hEvalZero _ hpq
    rw [map_mul] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact Or.inl fun y hy => hy.2 p ⟨⟨a, hp⟩, h⟩
    · exact Or.inr fun y hy => hy.2 q ⟨⟨c, hq⟩, h⟩
  obtain ⟨S', hSPrimeFinite2, hSPrimeSpec3, hsub, ⟨one_le_y, hy1, hyOneMap⟩, ⟨y2, hy2, hyMap⟩⟩ :=
    hW xLeft hHomogeneous9 hSystem3 fun y hy i => hy.2 _ ⟨hσ i, hSigmaX i⟩
  obtain ⟨hyPos, hNotMem23, hy0Mem3⟩ := hy0
  have hb' : ∃ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ S' y ∧ y b = 1 := ⟨hyPos, hsub hyPos hNotMem23, hy0Mem3⟩
  have hNonneg6 : ∃ y : Fin (r + 1) → E, IsConstrainedCommonZero ρ ∅ y ∧ y b = 1 := ⟨hyPos, ⟨hNotMem23.1, by simp⟩, hy0Mem3⟩
  have hxVanish2 : ∀ p ∈ S', aeval x p = 0 := fun p hp => hEvalZero p fun y hy => (hsub y hy).2 p hp
  haveI := chart_vanishing_ideal_isPrime hρ (S := ∅) (by simp) hirr hNonneg6
  haveI := chart_vanishing_ideal_isPrime hρ hSPrimeFinite2 hSPrimeSpec3 hb'
  let f : MvPolynomial (Fin (r + 1)) k →ₐ[k] Algebra.adjoin k (Set.range x) :=
    (aeval x).codRestrict _ fun p => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hs
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, rfl⟩
  have hCoordMem10 : ∀ a, a ∈ RingHom.ker f ↔ aeval x a = 0 := fun a => by
    rw [RingHom.mem_ker, ← Subalgebra.coe_eq_zero]
    rfl
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have h0 : chartVanishingIdeal3 ρ ∅ E b < chartVanishingIdeal3 ρ S' E b := by
    refine lt_of_le_of_ne (fun a ha => mem_chartVanishingIdeal_iff.2 fun y hy hyb => mem_chartVanishingIdeal_iff.1 ha y ⟨hy.1, by simp⟩ hyb)
      fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ S', aeval y2 p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hyMap ⟨hy2, hc⟩
    obtain ⟨m, hm⟩ := hSPrimeFinite2 p hp
    refine not_mem_chart_ideal_of_nonvanishing hρ (S := ∅) (by simp) hirr hNonneg6 hm (fun hWitness => hpy (hWitness y2 ⟨hy2, by simp⟩)) ?_
    rw [h]
    exact mem_chartVanishingIdeal_iff.2 fun y hy _ => hy.2 p hp
  have h1 : chartVanishingIdeal3 ρ S' E b < RingHom.ker f := by
    refine lt_of_le_of_ne (fun a ha => (hCoordMem10 a).2 (eval_eq_zero_of_chart_ideal_mem hxb hRhoEvalZero hxVanish2 ha)) fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ xLeft, aeval one_le_y p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hyOneMap ⟨hy1.1, hc⟩
    obtain ⟨m, hm⟩ := hp.1
    refine not_mem_chart_ideal_of_nonvanishing hρ hSPrimeFinite2 hSPrimeSpec3 hb' hm (fun hWitness => hpy (hWitness one_le_y hy1)) ?_
    rw [h, hCoordMem10]
    exact hp.2
  have hXiAux2 : ξ b ≠ 0 := by
    intro h
    have := (hAeval2 (X b) 1 (isHomogeneous_X k b)).1 (by simp [h]) hyPos hNotMem23.1
    simp [hy0Mem3] at this
  have hKer : ∀ a, a ∈ chartVanishingIdeal3 ρ ∅ E b ↔ aeval (fun l => ξ l / ξ b) a = 0 := fun a => by
    rw [mem_chartVanishingIdeal_iff, hξ b hXiAux2]
    exact ⟨fun h y hy hyb => h y ⟨hy, by simp⟩ hyb, fun h y hy hyb => h y hy.1 hyb⟩
  have hK : Algebra.trdeg k (MvPolynomial (Fin (r + 1)) k ⧸ chartVanishingIdeal3 ρ ∅ E b) ≤ Algebra.trdeg k K := by
    refine trdeg_le_of_injective (Ideal.Quotient.liftₐ _ (aeval fun l => ξ l / ξ b)
      fun a ha => (hKer a).1 ha) ?_
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, hKer]
    exact hq
  rw [trdeg_field_adjoin_eq_algebra_adjoin, ← (Ideal.quotientKerAlgEquivOfSurjective hf).trdeg_eq, ← one_add_one_eq_two, ← add_assoc]
  exact (add_le_add (cardinal_add_one_le_of_lt (trdeg_quotient_lt_of_prime_lt h1)) le_rfl).trans
    ((cardinal_add_one_le_of_lt (trdeg_quotient_lt_of_prime_lt h0)).trans hK)

end CodimensionTwoHeightTransfer

end AbelianSetting2
