/- Reading edition
Constructs polynomial models for derivations on enlarged coordinate families and bounds
the degrees and absolute coefficient sums of iterated derivatives.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.P.PolynomialModelsForIteratedDerivatives

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.Main7.stages2
open ArithmeticCore.V.AbcCriteria.Main9 (generated_app power2)
open Fintype (card)

private def coeffMass {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_mass_eq_sum_of_support_subset {σ : Type} {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : coeffMass P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.1 ha]; rfl

private theorem coeff_mass_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffMass (P + Q) ≤ coeffMass P + coeffMass Q := by
  classical
  rw [coeff_mass_eq_sum_of_support_subset support_add, coeff_mass_eq_sum_of_support_subset (P := P) Finset.subset_union_left,
    coeff_mass_eq_sum_of_support_subset (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    have hc : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
    rw [hc]; exact Int.natAbs_add_le _ _

private theorem coeff_mass_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffMass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffMass]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_mass_add_le _ _).trans (by omega)

private theorem coeff_mass_monomial_le {σ : Type} (a : σ →₀ ℕ) (c : ℤ) :
    coeffMass (monomial a c) ≤ c.natAbs := by
  classical
  rw [coeff_mass_eq_sum_of_support_subset support_monomial_subset, Finset.sum_singleton]; simp

private theorem coeff_mass_mul_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffMass (P * Q) ≤ coeffMass P * coeffMass Q := by
  calc coeffMass (P * Q)
      = coeffMass (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial a (P.coeff a) * monomial b (Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support,
          coeffMass (monomial a (P.coeff a) * monomial b (Q.coeff b)) :=
        (coeff_mass_sum_le _ _).trans (Finset.sum_le_sum fun a _ => coeff_mass_sum_le _ _)
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [monomial_mul_monomial, ← Int.natAbs_mul]; exact coeff_mass_monomial_le _ _
    _ = coeffMass P * coeffMass Q := by rw [coeffMass, coeffMass, Finset.sum_mul_sum]

private theorem coeff_mass_prod_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffMass (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [C_1] using coeff_mass_monomial_le (σ := σ) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeff_mass_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem coeff_abs_sum_X_pow_le_one {σ : Type} (i : σ) (e : ℕ) :
    coeffMass (X i ^ e : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]; exact coeff_mass_monomial_le _ _

private theorem size_X_le_one {σ : Type} (i : σ) : coeffMass (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using coeff_abs_sum_X_pow_le_one i 1

private theorem coeff_abs_sum_neg_le {σ : Type} (P : MvPolynomial σ ℤ) :
    coeffMass (-P) ≤ coeffMass P := by
  have h : -P = monomial 0 (-1) * P := by rw [← C_apply, C_neg, C_1, neg_one_mul]
  rw [h]
  exact (coeff_mass_mul_le _ _).trans
    (by simpa using Nat.mul_le_mul_right _ (coeff_mass_monomial_le (σ := σ) 0 (-1)))

private theorem coeffAbsSum_rename_le {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    coeffMass (rename f P) ≤ coeffMass P := by
  calc coeffMass (rename f P) = coeffMass (∑ a ∈ P.support, rename f (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, coeffMass (rename f (monomial a (P.coeff a))) := coeff_mass_sum_le _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a _ => by rw [rename_monomial]; exact coeff_mass_monomial_le _ _
    _ = coeffMass P := rfl

private theorem coeff_mass_pderiv_le {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    coeffMass (pderiv i P) ≤ P.totalDegree * coeffMass P := by
  calc coeffMass (pderiv i P) = coeffMass (∑ a ∈ P.support, pderiv i (monomial a (P.coeff a))) := by
        conv_lhs => rw [P.as_sum, map_sum]
    _ ≤ ∑ a ∈ P.support, coeffMass (pderiv i (monomial a (P.coeff a))) := coeff_mass_sum_le _ _
    _ ≤ ∑ a ∈ P.support, P.totalDegree * (P.coeff a).natAbs := Finset.sum_le_sum fun a ha => by
        rw [pderiv_monomial]
        refine (coeff_mass_monomial_le _ _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul_right _
          ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree _ _))
    _ = P.totalDegree * coeffMass P := by rw [coeffMass, Finset.mul_sum]

private theorem total_degree_pderiv_le {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun a ha => ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  have := Finsupp.degree_mono (tsub_le_self : a - Finsupp.single i 1 ≤ a)
  simpa [Finsupp.degree_apply, Finsupp.sum] using this

private theorem derivation_aeval_eq_sum_pderiv15 {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (D : Derivation ℚ K K) (u : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval u P) = ∑ i, aeval u (pderiv i P) * D (u i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : aeval u (C c : MvPolynomial σ ℤ) = algebraMap ℚ K (c : ℚ) := by simp
    rw [h, D.map_algebraMap]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have h : ∀ i, aeval u (pderiv i (p * X j)) * D (u i) =
        aeval u (pderiv i p) * D (u i) * u j + if i = j then aeval u p * D (u j) else 0 := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        aeval_X]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp,
      ← Finset.sum_mul]
    ring

private theorem exists_bounded_iterated_deriv_poly {K σ : Type} [Field K] [CharZero K] [Fintype σ] (u : σ → K) {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (Q : Fin r → σ → MvPolynomial σ ℤ)
    (hQ : ∀ a l, aeval u (Q a l) = v a (u l)) (q R : ℕ) (hq : ∀ a l, (Q a l).totalDegree ≤ q)
    (hR : ∀ a l, coeffMass (Q a l) ≤ R) (P : MvPolynomial σ ℤ) :
    ∀ (m : ℕ) (a : Fin m → Fin r), ∃ P' : MvPolynomial σ ℤ, P'.totalDegree ≤ P.totalDegree + m * q ∧
      coeffMass P' ≤ coeffMass P * (card σ * (P.totalDegree + m * q) * R) ^ m ∧
      aeval u P' = generated_app (v ∘ a) (aeval u P) := by
  intro m
  induction m with
  | zero => intro a; exact ⟨P, by simp, by simp, by simp [generated_app]⟩
  | succ m ih =>
    intro a
    obtain ⟨P', hIndexWeightEq, hnorm, heq⟩ := ih (a ∘ Fin.succ)
    refine ⟨∑ i, pderiv i P' * Q (a 0) i, ?_, ?_, ?_⟩
    · refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
      have := total_degree_pderiv_le i P'
      have := hq (a 0) i
      rw [add_mul, one_mul]
      omega
    · have hW : card σ * (P.totalDegree + m * q) * R ≤
          card σ * (P.totalDegree + (m + 1) * q) * R := by
        gcongr; omega
      have hDegBound : P'.totalDegree ≤ P.totalDegree + (m + 1) * q := by rw [add_mul]; omega
      calc coeffMass (∑ i, pderiv i P' * Q (a 0) i)
          ≤ ∑ i : σ, P'.totalDegree * coeffMass P' * R :=
            (coeff_mass_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (coeff_mass_mul_le _ _).trans
              (Nat.mul_le_mul (coeff_mass_pderiv_le i P') (hR (a 0) i)))
        _ = card σ * (P'.totalDegree * coeffMass P' * R) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ card σ * ((P.totalDegree + (m + 1) * q) *
              (coeffMass P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ m) * R) := by
            gcongr
            exact hnorm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW m))
        _ = coeffMass P * (card σ * (P.totalDegree + (m + 1) * q) * R) ^ (m + 1) := by ring
    · rw [map_sum]
      simp only [map_mul, hQ]
      rw [← derivation_aeval_eq_sum_pderiv15, heq, ArithmeticCore.V.AbcCriteria.Main9.DegreeTheory.generated_app_succ_apply]
      rfl

private theorem coeff_abs_sum_one_le {σ : Type} : coeffMass (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [← C_1, C_apply]; exact coeff_mass_monomial_le _ _

private theorem coeff_abs_sum_prod_le_one {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, coeffMass (f i) ≤ 1) : coeffMass (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_abs_sum_one_le (σ := σ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    refine (coeff_mass_mul_le _ _).trans ?_
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
    calc coeffMass (f i) * coeffMass (∏ l ∈ s, f l) ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hn⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hn.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem exists_bounded_derivation_polynomials (G : ℕ → ℕ) (hG : Good G) (hS : Size2.BoxEstimates G)
    (hD : BoundedDerivationFacts G) (LocalAlgebraicChart : GaussianRayAgreement) (r g : ℕ) (v : Fin r → Derivation ℚ LocalAlgebraicChart.K LocalAlgebraicChart.K)
    (hX : LocalAlgebraicChart.Size2 g) (hWitness : LocalAlgebraicChart.IndependentVerticalDerivations g v) :
    ∃ (σ : Type) (_ : Fintype σ) (u : σ → LocalAlgebraicChart.K) (j : Fin LocalAlgebraicChart.s → σ)
      (Q : Fin r → σ → MvPolynomial σ ℤ),
      card σ ≤ g + g * g ∧ (∀ l, AlgOfSize2 (G (G (G g))) LocalAlgebraicChart.y (u l)) ∧ (∀ i, u (j i) = LocalAlgebraicChart.T i) ∧
      (∀ a l, aeval u (Q a l) = v a (u l)) ∧ (∀ a l, (Q a l).totalDegree ≤ 2 * G (G g) + 3) ∧
      ∀ a l, coeffMass (Q a l) ≤ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) := by
  classical
  have hX' : Sized2 g LocalAlgebraicChart.toDerivationFrame LocalAlgebraicChart.y LocalAlgebraicChart.c LocalAlgebraicChart.w := hX
  obtain ⟨hind, -, htop, hcard, hc, hw, hT⟩ := hX'
  let ξ := LocalAlgebraicChart.γ ⊕ LocalAlgebraicChart.ι ⊕ Fin LocalAlgebraicChart.s
  let x : ξ → LocalAlgebraicChart.K := Sum.elim LocalAlgebraicChart.c (Sum.elim LocalAlgebraicChart.w LocalAlgebraicChart.T)
  have hCardLeBound2 : card ξ ≤ g := by
    simp only [ξ, Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hx : ∀ l, AlgOfSize2 g LocalAlgebraicChart.y (x l) := by
    rintro (k | l | i)
    · exact hc k
    · exact hw l
    · exact hT i
  have hgen : ∀ f : LocalAlgebraicChart.K, f ∈ gen x := by
    intro f
    have hle : gen (Sum.elim LocalAlgebraicChart.c LocalAlgebraicChart.w) ≤ gen x := by
      refine IntermediateField.adjoin.mono ℚ _ _ ?_
      rintro _ ⟨k | l, rfl⟩
      · exact ⟨Sum.inl k, rfl⟩
      · exact ⟨Sum.inr (Sum.inl l), rfl⟩
    exact hle (htop ▸ IntermediateField.mem_top)
  let E : IndependentParameterField := { K := LocalAlgebraicChart.K, τ := Fin LocalAlgebraicChart.m ⊕ Fin LocalAlgebraicChart.s, y := LocalAlgebraicChart.y, indep := hind }
  obtain ⟨hr, hvf, -, -⟩ := hD LocalAlgebraicChart g (Fin r) v hX hWitness
  rw [Fintype.card_fin] at hr
  have hgLe : g ≤ G g := (hG.lowerTail g).le
  have hgd : g ≤ G (G g) := hgLe.trans (hG.lowerTail _).le
  have hFrameCond : E.StructuralData (G g) x := by
    refine ⟨?_, hCardLeBound2.trans hgLe, fun l => alg_of_size_mono2 hgLe (hx l)⟩
    show card (Fin LocalAlgebraicChart.m ⊕ Fin LocalAlgebraicChart.s) ≤ G g
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard ⊢; omega
  have hquot : ∀ a l, QuotOfSize2 (G (G g)) x (v a (x l)) := fun a l =>
    hS.2.2.2.2.1 E (G g) ξ x (v a (x l)) hFrameCond (hvf a _ (hx l)) (hgen _)
  choose A B hA hB hB0 hAB using hquot
  obtain ⟨d, hd⟩ : ∃ d, d = G (G g) := ⟨_, rfl⟩
  rw [← hd] at hA hB hgd ⊢
  let σ := ξ ⊕ (Fin r × ξ)
  obtain ⟨u, hul, hUnitPow⟩ : ∃ u : σ → LocalAlgebraicChart.K, (∀ l, u (Sum.inl l) = x l) ∧
      ∀ p : Fin r × ξ, u (Sum.inr p) = (aeval x (B p.1 p.2))⁻¹ :=
    ⟨Sum.elim x _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨QL, hQEq⟩ : ∃ QL : Fin r → ξ → MvPolynomial σ ℤ,
      ∀ a l, QL a l = rename Sum.inl (A a l) * X (Sum.inr (a, l)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨modulusBound, hQR⟩ : ∃ modulusBound : Fin r → Fin r × ξ → MvPolynomial σ ℤ, ∀ a p, modulusBound a p =
      -(X (Sum.inr p) ^ 2 * ∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxu : ∀ P : MvPolynomial ξ ℤ, aeval u (rename Sum.inl P) = aeval x P := fun P => by
    rw [aeval_rename, show u ∘ Sum.inl = x from funext hul]
  have hvx : ∀ a l, aeval u (QL a l) = v a (x l) := fun a l => by
    rw [hQEq, map_mul, hxu, aeval_X, hUnitPow, ← hAB, mul_right_comm, mul_inv_cancel₀ (hB0 a l), one_mul]
  have hvAux2 : ∀ a p, aeval u (modulusBound a p) = v a (u (Sum.inr p)) := fun a p => by
    rw [hQR, hUnitPow, Derivation.leibniz_inv, derivation_aeval_eq_sum_pderiv15]
    simp only [map_neg, map_mul, map_pow, map_sum, hxu, aeval_X, hUnitPow, hvx, smul_eq_mul, neg_mul]
  have hMonic : ∀ p : Fin r × ξ, ∀ l,
      (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ).totalDegree ≤ d ∧
      coeffMass (rename Sum.inl (pderiv l (B p.1 p.2)) : MvPolynomial σ ℤ) ≤ d * 2 ^ d := fun p l =>
    ⟨(totalDegree_rename_le _ _).trans ((total_degree_pderiv_le _ _).trans (hB p.1 p.2).1),
      (coeffAbsSum_rename_le _ _).trans ((coeff_mass_pderiv_le _ _).trans
        (Nat.mul_le_mul (hB p.1 p.2).1 (hB p.1 p.2).2))⟩
  have hLUpper : ∀ a l, (QL a l).totalDegree ≤ d + 1 ∧ coeffMass (QL a l) ≤ 2 ^ d := fun a l => by
    rw [hQEq]
    refine ⟨(totalDegree_mul _ _).trans ?_, (coeff_mass_mul_le _ _).trans ?_⟩
    · rw [totalDegree_X]
      have := (totalDegree_rename_le (Sum.inl : ξ → σ) (A a l)).trans (hA a l).1
      omega
    · have := (coeffAbsSum_rename_le (Sum.inl : ξ → σ) (A a l)).trans (hA a l).2
      have := size_X_le_one (Sum.inr (a, l) : σ)
      calc _ ≤ 2 ^ d * 1 := Nat.mul_le_mul ‹_› ‹_›
        _ = 2 ^ d := mul_one _
  have h4 : (2 : ℕ) ^ d * 2 ^ d = 4 ^ d := by rw [← mul_pow]; norm_num
  have hRb : ∀ a p, (modulusBound a p).totalDegree ≤ 2 * d + 3 ∧
      coeffMass (modulusBound a p) ≤ g * (d * 4 ^ d) := fun a p => by
    rw [hQR]
    refine ⟨?_, (coeff_abs_sum_neg_le _).trans ((coeff_mass_mul_le _ _).trans ?_)⟩
    · rw [totalDegree_neg]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X_pow]
      have : (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l).totalDegree ≤ 2 * d + 1 :=
        totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans (by
          have := (hMonic p l).1; have := (hLUpper a l).1; omega)
      omega
    · calc coeffMass (X (Sum.inr p) ^ 2 : MvPolynomial σ ℤ) *
            coeffMass (∑ l, rename Sum.inl (pderiv l (B p.1 p.2)) * QL a l)
          ≤ 1 * ∑ l : ξ, d * 2 ^ d * 2 ^ d :=
            Nat.mul_le_mul (coeff_abs_sum_X_pow_le_one _ _) ((coeff_mass_sum_le _ _).trans
              (Finset.sum_le_sum fun l _ => (coeff_mass_mul_le _ _).trans
                (Nat.mul_le_mul (hMonic p l).2 (hLUpper a l).2)))
        _ = card ξ * (d * 4 ^ d) := by
            rw [one_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc, h4]
        _ ≤ g * (d * 4 ^ d) := Nat.mul_le_mul_right _ hCardLeBound2
  refine ⟨σ, inferInstance, u, fun i => Sum.inl (Sum.inr (Sum.inr i)),
    fun a => Sum.elim (QL a) (modulusBound a), ?_, ?_, fun i => hul _, ?_, ?_, ?_⟩
  · simp only [σ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add hCardLeBound2 (Nat.mul_le_mul (hr.trans
      (by simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega)) hCardLeBound2)
  · rintro (l | p)
    · rw [hul]; exact alg_of_size_mono2 (hgd.trans (hG.lowerTail _).le) (hx l)
    · rw [hUnitPow]
      have hxd : ∀ l, AlgOfSize2 d E.y (x l) := fun l => alg_of_size_mono2 hgd (hx l)
      have := (hS.2.1 E d ξ).1 x _ hxd ⟨1, B p.1 p.2,
        ⟨by simp, coeff_abs_sum_one_le.trans Nat.one_le_two_pow⟩,
        hB p.1 p.2, hB0 p.1 p.2, by rw [map_one, mul_inv_cancel₀ (hB0 p.1 p.2)]⟩
      exact this
  · rintro a (l | p)
    · rw [hul]; exact hvx a l
    · exact hvAux2 a p
  · rintro a (l | p)
    · exact (hLUpper a l).1.trans (by omega)
    · exact (hRb a p).1
  · have hR : 2 ^ d ≤ (g + 1) * (d + 1) * 4 ^ d := by
      calc 2 ^ d ≤ 1 * 1 * 4 ^ d := by
            rw [one_mul, one_mul, ← h4]; exact Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ _ := by gcongr <;> omega
    rintro a (l | p)
    · exact (hLUpper a l).2.trans hR
    · refine (hRb a p).2.trans ?_
      calc g * (d * 4 ^ d) ≤ (g + 1) * ((d + 1) * 4 ^ d) := by gcongr <;> omega
        _ = _ := by ring

private theorem derivation_polynomial_growth_bounds {G : ℕ → ℕ} (hG : Good G) {g b : ℕ} (hgb : g ≤ b) :
    2 * G (G g) + 3 ≤ G^[4] b ∧ (g + 1) * (G (G g) + 1) * 4 ^ G (G g) ≤ G^[5] b ∧
      g + g * g ≤ G^[2] b := by
  have hd : G (G g) ≤ G^[2] b := hG.iterate_growth_le_tower (i := 2) le_rfl hgb
  have hThousand : 1000 ≤ G^[2] b := hG.thousand_le_iterate b
  have hg0 : g ≤ G^[0] b := hgb
  have hg2 : g ≤ G^[2] b := hG.up hg0 (by norm_num)
  have h2 : 2 ≤ G^[2] b := le_trans (by norm_num) hThousand
  have h1 : 1 ≤ G^[2] b := le_trans (by norm_num) hThousand
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) hThousand
  refine ⟨hG.val_add_le (hG.val_prod_le_add h2 hd) (hG.up (le_trans (by norm_num) hThousand) (by norm_num)), ?_,
    hG.val_add_le (hG.up hg0 (by norm_num)) (hG.val_prod_le_add hg0 hg0)⟩
  exact hG.val_prod_le_add (hG.val_prod_le_add (hG.val_add_le hg2 h1) (hG.val_add_le hd h1))
    (hG.up (hG.twice_pow_le h4 hd) (by norm_num))

theorem iterated_degree_bound_of_box_estimates : MonomialModelStep := by
  intro G G' hL hS hD LocalAlgebraicChart r g v hX hWitness
  classical
  have hG : Good G := hL.1
  obtain ⟨σ, _, u, j, Q, hN, hsize, hj, hQ, hq, hR⟩ := exists_bounded_derivation_polynomials G hG hS hD LocalAlgebraicChart r g v hX hWitness
  obtain ⟨hqAux14, -, hNLe3⟩ := derivation_polynomial_growth_bounds hG (le_refl g)
  let e := Fintype.equivFin σ
  refine ⟨card σ, u ∘ e.symm, hL.le (hN.trans hNLe3) (by norm_num),
    fun l => alg_of_size_mono2 ?_ (hsize _), fun n k m i a b => ?_⟩
  · exact hL.le (i := 3) (b := g) le_rfl (by norm_num)
  let P₀ : MvPolynomial σ ℤ := ∏ l, X (j (i l)) ^ (b l : ℕ)
  have hP₀ : aeval u P₀ = power2 (LocalAlgebraicChart.T ∘ i) b := by
    simp only [P₀, power2, map_prod, map_pow, aeval_X, hj, Function.comp_apply]
  have hDegreeBound5 : P₀.totalDegree ≤ n * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ l, (X (j (i l)) ^ (b l : ℕ) : MvPolynomial σ ℤ).totalDegree
        ≤ ∑ _l : Fin n, k := Finset.sum_le_sum fun l _ => by
          rw [totalDegree_X_pow]; exact (b l).2.le
      _ = n * k := by simp
  have hSizeBound35 : coeffMass P₀ ≤ 1 := coeff_abs_sum_prod_le_one _ _ fun l _ => coeff_abs_sum_X_pow_le_one _ _
  obtain ⟨P', hIndexWeightEq, hnorm, heq⟩ := exists_bounded_iterated_deriv_poly u v Q hQ _ _ hq hR P₀ m a
  set q := 2 * G (G g) + 3
  set R := (g + 1) * (G (G g) + 1) * 4 ^ G (G g)
  set scaleK := g + n + k + m
  obtain ⟨hqb, hRb, hNAux⟩ := derivation_polynomial_growth_bounds hG (show g ≤ scaleK by omega)
  have hn : n ≤ G^[0] scaleK := show n ≤ scaleK by omega
  have hk : k ≤ G^[0] scaleK := show k ≤ scaleK by omega
  have hm : m ≤ G^[0] scaleK := show m ≤ scaleK by omega
  have hnk : n * k ≤ G^[1] scaleK := hG.val_prod_le_add hn hk
  have hRatioBound5 : m * q ≤ G^[5] scaleK := hG.val_prod_le_add (hG.up hm (by norm_num)) hqb
  have hDegreeBound17 : n * k + m * q ≤ G^[6] scaleK := hG.val_add_le (hG.up hnk (by norm_num)) hRatioBound5
  have hW : card σ * (n * k + m * q) * R ≤ G^[8] scaleK :=
    hG.val_prod_le_add (hG.val_prod_le_add (hG.up (hN.trans hNAux) (by norm_num)) hDegreeBound17) (hG.up hRb (by norm_num))
  have hWAux : (card σ * (n * k + m * q) * R) ^ m ≤ G^[9] scaleK := hG.twice_pow_le hW (hG.up hm (by norm_num))
  refine ⟨rename e P', ?_, ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hIndexWeightEq.trans ?_)
    have := hL.le hqAux14 (by norm_num)
    have : m * q ≤ G' g * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ this
    omega
  · refine (totalDegree_rename_le _ _).trans (hIndexWeightEq.trans ?_)
    exact (Nat.add_le_add_right hDegreeBound5 _).trans (hL.le hDegreeBound17 (by norm_num))
  · show coeffMass (rename e P') ≤ 2 ^ G' scaleK
    refine (coeffAbsSum_rename_le _ _).trans (hnorm.trans ?_)
    calc coeffMass P₀ * (card σ * (P₀.totalDegree + m * q) * R) ^ m
        ≤ 1 * (card σ * (n * k + m * q) * R) ^ m := by gcongr
      _ ≤ G' scaleK := by rw [one_mul]; exact hL.le hWAux (by norm_num)
      _ ≤ 2 ^ G' scaleK := (Nat.lt_two_pow_self).le
  · rw [aeval_rename, show (u ∘ e.symm) ∘ e = u from funext fun l => by simp [e], heq, hP₀]

end ArithmeticCore.V.Main7.Main9
