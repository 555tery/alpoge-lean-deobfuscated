/- Reading edition
Proves realizability weakening, smallness of a sum of triple variable products, row
selection as matrix multiplication, and invariance of gap and rank descent conditions
under reindexing.
-/

module
public import P.Vojta.D.DerivativeRowIndependenceTransfer

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.AtlasAssemblyReduction
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open Fintype (card)

private theorem locallyRealizable_zero_of_two {F : Type} [Field F] {𝒢 : Germ F} {a X L : ℕ} (h : 𝒢.Admissible4 a X L 2) : 𝒢.Admissible4 a X L 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun H hH hS => h4 H hH ?_⟩
  obtain ⟨hd, hn⟩ := hS
  have hSizeLe : size (L + endpointCutWeight a 0) ≤ size (L + endpointCutWeight a 2) :=
    CutWeightBasics.size_mono12 (Nat.add_le_add_left (CutWeightBasics.endpoint_cut_weight_mono_right3 a (by norm_num)) L)
  exact ⟨hd.trans hSizeLe, hn.trans (Nat.pow_le_pow_right (by omega) hSizeLe)⟩

open MvPolynomial in
private theorem coeff_l1_norm_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    UniformSelection.PolyNorms.coeffNatAbsSum5 (P + Q) ≤ UniformSelection.PolyNorms.coeffNatAbsSum5 P + UniformSelection.PolyNorms.coeffNatAbsSum5 Q := by
  classical
  have key : ∀ (R : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ)), R.support ⊆ S →
      UniformSelection.PolyNorms.coeffNatAbsSum5 R = ∑ m ∈ S, (R.coeff m).natAbs := fun R S hS =>
    Finset.sum_subset hS fun m _ hm => by rw [mem_support_iff, not_not] at hm; rw [hm, Int.natAbs_zero]
  rw [key _ _ (support_add (p := P) (q := Q)), key P _ Finset.subset_union_left,
    key Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

open MvPolynomial in
private theorem triple_product_sum_small {κ : Type} [Fintype κ] {X L : ℕ} (hX : 2 ≤ X) (hL : 1 ≤ L) (hκ : card κ ≤ 2 ^ L) :
    UniformSelection.PolyNorms.Small2 X (size L) (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
      MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) := by
  classical
  have h4 : 4 ≤ size L := CutWeightBasics.size_mono12 hL
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_
    simp only [totalDegree_X]
    omega
  · have hTripleProd : ∀ i : κ, UniformSelection.PolyNorms.coeffNatAbsSum5 (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) * MvPolynomial.X (Sum.inr (Sum.inr i)) :
        MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ 1 := by
      intro i
      simp only [MvPolynomial.X, monomial_mul_monomial, mul_one]
      unfold UniformSelection.PolyNorms.coeffNatAbsSum5
      rw [support_monomial]
      split_ifs <;> simp [coeff_monomial]
    have hsum : ∀ s : Finset κ, UniformSelection.PolyNorms.coeffNatAbsSum5 (∑ i ∈ s, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
        MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [UniformSelection.PolyNorms.coeffNatAbsSum5]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
        exact (coeff_l1_norm_add_le _ _).trans (by have := hTripleProd j; omega)
    have hLLeSize : L ≤ size L := by
      unfold size
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)
    calc UniformSelection.PolyNorms.coeffNatAbsSum5 _ ≤ (Finset.univ : Finset κ).card := hsum _
      _ = card κ := Finset.card_univ
      _ ≤ 2 ^ L := hκ
      _ ≤ X ^ L := Nat.pow_le_pow_left hX L
      _ ≤ X ^ size L := Nat.pow_le_pow_right (by omega) hLLeSize

theorem weighted_simplex_log_deriv_pairing (hGermBasic : GermBasicProperties) {F : Type} [Field F] [CharZero F] {𝒢 : Germ F} {a X L : ℕ} {κ : Type}
    [Fintype κ] (t g : κ → 𝒢.K) (d : Derivation ℚ 𝒢.K 𝒢.K) (hR : 𝒢.Admissible4 a X L 2) (hκ : 3 * card κ ≤ 2 ^ a)
    (ht : ∀ i, 𝒢.weightedSimplex X L (t i)) (hg : ∀ i, 𝒢.weightedSimplex X L (g i)) (hd : ∀ i, 𝒢.weightedSimplex X L (d (𝒢.T i))) :
    𝒢.weightedSimplex X (L + endpointCutWeight a 3) (logDerivPairing t g d) := by
  classical
  obtain ⟨hsa, hRProp, hX, -⟩ := id hR
  have hStep := hGermBasic F 𝒢 a X L
  have hc1 : 1 ≤ endpointCutWeight a 2 := CutWeightBasics.one_le_endpoint_cut_weight a 2
  set L₁ := L + endpointCutWeight a 2 with hL₁
  let y : κ ⊕ κ ⊕ κ → 𝒢.K := Sum.elim g (Sum.elim (fun i => d (t i)) fun i => (t i)⁻¹)
  have hy : ∀ l, 𝒢.weightedSimplex X L₁ (y l) := by
    rintro (i | i | i)
    · exact CutWeightBasics.weighted_simplex_mono (by omega) le_rfl (by omega) (hg i)
    · exact hStep.2.2.2.2.2.1 (t i) d hR (ht i) hd
    ·
      exact CutWeightBasics.weighted_simplex_mono (by omega) le_rfl (by omega) (hStep.2.2.2.2.1 (t i) (locallyRealizable_zero_of_two hR) (ht i)).2
  have hcard : card (κ ⊕ κ ⊕ κ) ≤ 2 ^ a := by simp only [Fintype.card_sum]; omega
  have hCardLeTwoPow : card κ ≤ 2 ^ L₁ := (by omega : card κ ≤ 2 ^ a).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP := (hGermBasic F 𝒢 a X L₁).2.2.2.1 (κ ⊕ κ ⊕ κ) y _ hsa (by omega) hX hcard hy
    (triple_product_sum_small hX (by omega) hCardLeTwoPow)
  have heq : MvPolynomial.aeval y (∑ i : κ, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr (Sum.inl i)) *
      MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (κ ⊕ κ ⊕ κ) ℤ) = logDerivPairing t g d := by
    simp [logDerivPairing, y, div_eq_mul_inv, mul_assoc]
  rw [heq] at hP
  have hWeightAddLe : endpointCutWeight a 2 + endpointCutWeight a 1 ≤ endpointCutWeight a 3 := CutWeightBasics.cutWeight_add_le_succ_max a 2 1
  exact CutWeightBasics.weighted_simplex_mono (by omega) le_rfl (by omega) hP

theorem submatrix_eq_selection_mul {m m' n : Type} [Fintype m] [DecidableEq m] (M : Matrix m n ℚ) (σ : m' → m) :
    M.submatrix σ id = (Matrix.of fun y i => if i = σ y then (1 : ℚ) else 0) * M := by
  ext y l
  simp [Matrix.mul_apply]

theorem gap_reindex (hRestrictCommute : RelativeTangentHeightTransfer) {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] (e : ι' ≃ ι)
    {x : ι → ℚ} {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : DeterminantDecayBound x V U G) :
    DeterminantDecayBound (x ∘ e) (V.submatrix id e) (U.submatrix id e) G := by
  classical
  have hx : (x ∘ e) ∘ e.symm = x := by funext l; simp
  refine hRestrictCommute.1 ι ι' κ κ β β (x ∘ e) e.symm V U (V.submatrix id e) (U.submatrix id e) 1 0 1 (Equiv.refl β) G G
    le_rfl ?_ ?_ (by simp) (by rw [hx]; exact h)
  · ext k l; simp
  · ext k l; simp

theorem rankDescent_reindex {𝒢 : Germ ℚ} {a X L : ℕ} {J : ℝ} {ι ι' β : Type} [Fintype ι] [Fintype ι'] [Fintype β]
    [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K} {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K}
    (e : ι' ≃ ι) (h : 𝒢.RankDescentHypotheses a X L J f v u) : 𝒢.RankDescentHypotheses a X L J (f ∘ e) v u := by
  obtain ⟨⟨⟨hcard, hreg⟩, hsum⟩, hind, hB, hinv⟩ := h
  refine ⟨⟨⟨(Fintype.card_congr e).le.trans hcard, fun l => hreg (e l)⟩, ?_⟩, ?_, hB, hinv⟩
  · rw [show (∑ l : ι', Height.logHeight₁ (𝒢.z.val ((f ∘ e) l))) = ∑ l : ι, Height.logHeight₁ (𝒢.z.val (f l)) from
      Equiv.sum_comp e fun l => Height.logHeight₁ (𝒢.z.val (f l))]
    exact hsum
  · have hKerFunLeftBot : LinearMap.ker (LinearMap.funLeft ℚ ℚ e) = ⊥ :=
      LinearMap.ker_eq_bot.2 (LinearMap.funLeft_injective_of_surjective ℚ ℚ e e.surjective)
    exact hind.map' (LinearMap.funLeft ℚ ℚ e) hKerFunLeftBot

end ArithmeticCore.V.AtlasAssembly.AtlasAssemblyReduction
