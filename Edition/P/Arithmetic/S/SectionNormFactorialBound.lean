/- Reading edition
Bounds the place norm of a section times a power of a chart function by a factorial bound,
using valuation ring membership and bounded monomials.
-/

module
public import P.Arithmetic.S.SpecializationHomomorphismRules

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.ParameterHeightAssembly
open StatementData MvPolynomial NumberField ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

private theorem algOfSize_mono33 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem pairBounded_n_le {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

private theorem one_le_valuation_of_inv_mem2 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem bounded_monomial_of_degree_le {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (hs : (s.sum fun _ e => e) ≤ g) :
    Bounded2 g (monomial s (1 : ℤ)) := by
  classical
  refine ⟨by rw [totalDegree_monomial s one_ne_zero]; exact hs, ?_⟩
  simp only [support_monomial, one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

private theorem val_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  unfold RationalPoint2.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem bound_le_bound_of_dvd3 {F : Type} [Field F] [NumberField F] (hl : ProductFormulaProperties) (w : IndexSet F) {N N' : ℕ+}
    (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

theorem norm_val_mul_pow_le_bound_factorial {G : ℕ → ℕ} (hl : ProductFormulaProperties) (hG : Good G) (hS : Size2.BoxEstimates G) (hT : ValuationToNormLowerBound G)
    {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {q s m : ℕ} {t : Fin q → Fin s → P.K} {a : Fin q → P.K}
    {σ : Fin (P.n + 1) → P.K} (hP : PairBounded2 g P T) (hs : s ≤ g) (hm : m ≤ g)
    (ht : ∀ i j, AlgOfSize2 g (P.x ∘ T) (t i j)) (ha : ∀ i, AlgOfSize2 g (P.x ∘ T) (a i))
    (hσ : ∀ l, AlgOfSize2 g (P.x ∘ T) (σ l))
    (hSection : ∀ i (O : ValuationSubring P.K), ContainsCoords O (t i) → ∀ l, σ l * a i ^ m ∈ O)
    {F : Type} [Field F] [NumberField F] (z : RationalPoint2 P.K F) (hz : ContainsAlgebraicElementsOfSize (G (G (g + 1))) (P.x ∘ T) z)
    (w : IndexSet F) (i : Fin q) (hw : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (factorialPNat g)) (l : Fin (P.n + 1)) :
    w.norm (z.val (σ l * a i ^ m)) ≤ w.bound (factorialPNat (G (G (g + 1)))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  set e := G (g + 1) with he
  have hControl4 : g + 1 < e := hG.lowerTail (g + 1)
  have heG : e < G e := hG.lowerTail e
  by_cases hb : σ l * a i ^ m = 0
  · rw [hb, val_zero2, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hτ : Fintype.card E.τ ≤ e := by
    change Fintype.card (Fin P.n) ≤ e
    rw [Fintype.card_fin]
    have := pairBounded_n_le hP
    omega
  let v : Fin 2 → P.K := ![σ l, a i]
  have hWitness : ∀ k, AlgOfSize2 (g + 1) E.y (v k) := by
    intro k
    fin_cases k
    · exact algOfSize_mono33 (hσ l) (Nat.le_succ g)
    · exact algOfSize_mono33 (ha i) (Nat.le_succ g)
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) ≤ g + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have hden : aeval v (monomial d (1 : ℤ)) = σ l * a i ^ m := by
    simp [d, v, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have hBase4 : Bounded2 (g + 1) (1 : MvPolynomial (Fin 2) ℤ) := by
    rw [← C_1, C_apply]
    exact bounded_monomial_of_degree_le 0 (by simp)
  have hwAux7 := (hS.2.1 E (g + 1) (Fin 2)).1 v
  have hAlgSize5 : AlgOfSize2 e E.y (σ l * a i ^ m) :=
    hwAux7 _ hWitness ⟨monomial d 1, 1, bounded_monomial_of_degree_le d hd, hBase4, by rw [map_one]; exact one_ne_zero,
      by rw [map_one, one_mul, hden]⟩
  have hInvBMem : AlgOfSize2 e E.y (σ l * a i ^ m)⁻¹ :=
    hwAux7 _ hWitness ⟨1, monomial d 1, hBase4, bounded_monomial_of_degree_le d hd, by rw [hden]; exact hb,
      by rw [hden, mul_inv_cancel₀ hb, map_one]⟩
  have hFa : E.StructuralData e (t i) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun j => algOfSize_mono33 (ht i j) (by omega)⟩
  have hF2 : E.StructuralData e (fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun _ => hInvBMem⟩
  have hVal2 : ∀ O : ValuationSubring E.K, ContainsCoords O (t i) →
      ∃ j : Fin 1, 1 ≤ O.valuation ((fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) j) := fun O hO =>
    ⟨0, one_le_valuation_of_inv_mem2 O (inv_ne_zero hb) (by rw [inv_inv]; exact hSection i O hO l)⟩
  have hMinBound : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (factorialPNat e) := fun j =>
    (hw j).trans (bound_le_bound_of_dvd3 hl w (PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (by omega))))
  obtain ⟨-, hT'⟩ := hT E e (Fin s) (Fin 1) (t i) _ hFa hF2 hVal2 F z w hz hMinBound
  have hmem : σ l * a i ^ m ∈ z.A := mem_ring_of_contains_bounded z hz heG.le hAlgSize5
  have hMem7 : (σ l * a i ^ m)⁻¹ ∈ z.A := mem_ring_of_contains_bounded z hz heG.le hInvBMem
  obtain ⟨hinv, hNonzero⟩ := val_inv_and_val_ne_zero z hmem hMem7 hb
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (z.val (σ l * a i ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => hNonzero (((hN w _ 0).2.2.2.1).1 h.symm)
  rwa [← div_eq_mul_inv, one_le_div hpos] at hT'

end ArithmeticCore.Complete2.ParameterHeightAssembly
