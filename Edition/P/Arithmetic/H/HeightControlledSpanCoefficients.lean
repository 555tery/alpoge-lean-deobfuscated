/- Reading edition
Shows that if a homogeneous polynomial evaluation lies in the span of others for every
member of a family, the coefficients can be chosen in the height-controlled ring
uniformly.
-/

module
public import P.Arithmetic.P.ProductCoordinateHeightBounds
public import P.Arithmetic.H.HeightControlledCoefficientRing

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData MvPolynomial

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

private theorem exists_tuple_prod_eq_finsupp_prod {α : Type} {m : ℕ} (μ : α →₀ ℕ) (hμ : Finsupp.weight 1 μ = m) :
    ∃ τ : Fin m → α, ∀ (L : Type) [CommMonoid L] (f : α → L), ∏ i, f (τ i) = μ.prod fun a n => f a ^ n := by
  classical
  obtain ⟨l, hlEq2⟩ : ∃ l, l = μ.toMultiset.toList := ⟨_, rfl⟩
  have hl : l.length = m := by
    rw [hlEq2, Multiset.length_toList, Finsupp.card_toMultiset, ← hμ, Finsupp.weight_apply]
    exact Finsupp.sum_congr fun _ _ => by simp
  subst hl
  refine ⟨fun i => l[i.1], fun L _ f => ?_⟩
  rw [Fin.prod_univ_fun_getElem, hlEq2, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
  simp [Finsupp.prod, Finsupp.count_toMultiset]

private theorem sum_smul_sum_eq_sum_mul_vec_smul {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m r : Type} [Fintype m]
    [Fintype r] (A : Matrix m r F) (g : r → F) (b : m → V) :
    ∑ l, g l • ∑ j, A j l • b j = ∑ j, (A.mulVec g) j • b j := by
  simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

private theorem coeffs_eq_of_linearIndependent {F V : Type} [Field F] [AddCommGroup V] [Module F V] {m : Type} [Fintype m]
    {b : m → V} (hb : LinearIndependent F b) {u v : m → F} (h : ∑ j, u j • b j = ∑ j, v j • b j) : u = v := by
  have := Fintype.linearIndependent_iff.mp hb (u - v) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem exists_bounded_coords_of_homogeneous_eval {α : Type} [Finite α] {m : ℕ} (e : ∀ o, α → K o) (M : Ω → ℕ)
    (b : ∀ o, Fin (M o) → K o) (T : ∀ o, (Fin m → α) → Fin (M o) → F o) (hT : ∀ o τ j, ht (T o τ j) ≤ H o)
    (hExpand27 : ∀ o τ, ∏ i, e o (τ i) = ∑ j, T o τ j • b o j) (P : MvPolynomial α (heightControlledRing F H))
    (hP : P.IsHomogeneous m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ o, ∃ y : Fin (M o) → F o, (∀ j, ht (y j) ≤ C * max 1 (H o)) ∧
      aeval (e o) (P.map (heightControlledRing.value2 o)) = ∑ j, y j • b o j := by
  classical
  obtain ⟨C, hCNonneg, hC⟩ := heightControlledRing.mv_polynomial_coeff_height_bound P
  choose τ hτ using fun μ : P.support => exists_tuple_prod_eq_finsupp_prod μ.1 (hP (mem_support_iff.mp μ.2))
  set S := P.support.attach
  refine ⟨Real.log S.card + S.card * (C + 1), by positivity, fun o =>
    ⟨fun j => ∑ μ ∈ S, (P.coeff μ.1).1 o * T o (τ μ) j, fun j => ?_, ?_⟩⟩
  · have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    refine (ht_sum_le7 _ _).trans ?_
    have hs : ∑ μ ∈ S, ht ((P.coeff μ.1).1 o * T o (τ μ) j) ≤ ∑ μ ∈ S, (C + 1) * max 1 (H o) :=
      Finset.sum_le_sum fun μ _ => (ht_mul_le _ _).trans <| by
        have h1 : ht ((P.coeff μ.1).1 o) ≤ C * max 1 (H o) := by simpa [MvPolynomial.coeff_map] using hC μ.1 o
        linarith [hT o (τ μ) j, le_max_right 1 (H o)]
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hl := Real.log_natCast_nonneg S.card
    nlinarith
  · conv_lhs => rw [P.as_sum, ← Finset.sum_attach]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, heightControlledRing.value_apply,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← hτ μ, hExpand27, ← Algebra.smul_def, Finset.smul_sum]
    simp only [smul_smul]

theorem heightControlledRing.exists_bounded_height_combination {α ι : Type} [Finite α] [Fintype ι] {m : ℕ} (e : ∀ o, α → K o)
    (he : ∀ o, HasBoundedProductCoordinates (F o) m (e o) (H o)) (Φ : ι → MvPolynomial α (heightControlledRing F H))
    (Ψ : MvPolynomial α (heightControlledRing F H)) (hΦ : ∀ i, (Φ i).IsHomogeneous m) (hΨ : Ψ.IsHomogeneous m)
    (h : ∀ o, aeval (e o) (Ψ.map (heightControlledRing.value2 o)) ∈
      Submodule.span (F o) (Set.range fun i => aeval (e o) ((Φ i).map (heightControlledRing.value2 o)))) :
    ∃ c : ι → heightControlledRing F H, ∀ o, aeval (e o) (Ψ.map (heightControlledRing.value2 o)) =
      ∑ i, (c i).1 o • aeval (e o) ((Φ i).map (heightControlledRing.value2 o)) := by
  classical
  have heBound2 : ∀ o, ∃ (M : ℕ) (b : Fin M → K o), LinearIndependent (F o) b ∧ ∀ τ : Fin m → α,
      ∃ T : Fin M → F o, (∀ j, ht (T j) ≤ H o) ∧ ∏ i, e o (τ i) = ∑ j, T j • b j := he
  choose M b hb hT using heBound2
  choose T hTLe3 hTEq using hT
  obtain ⟨baseBound6, hBaseNonneg2, hψ⟩ := exists_bounded_coords_of_homogeneous_eval e M b T hTLe3 hTEq Ψ hΨ
  choose constantCoords hPsiEq6 hLocalEq4 using hψ
  choose termBound hTermNonneg21 hPhiCont using fun i => exists_bounded_coords_of_homogeneous_eval e M b T hTLe3 hTEq (Φ i) (hΦ i)
  choose coord8 hyΦ hRootEq3 using hPhiCont
  choose CoordStepRel hCSign hCAux2 using fun k : ℕ => uniform_solution_height_bound (Fin k)
  set D := ∑ k ∈ Finset.range (Fintype.card ι + 1), CoordStepRel k
  set Reduction4 := baseBound6 + ∑ i, termBound i
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => hCSign k
  have hReductionPos2 : 0 ≤ Reduction4 := add_nonneg hBaseNonneg2 (Finset.sum_nonneg fun i _ => hTermNonneg21 i)
  have hSolution : ∀ o, ∃ c : ι → F o, (∀ i, ht (c i) ≤ D * (Reduction4 * max 1 (H o) + 1)) ∧
      aeval (e o) (Ψ.map (heightControlledRing.value2 o)) =
        ∑ i, c i • aeval (e o) ((Φ i).map (heightControlledRing.value2 o)) := by
    intro o
    set φ : ι → K o := fun i => aeval (e o) ((Φ i).map (heightControlledRing.value2 o))
    obtain ⟨κ, a, ha, hSpan, hli⟩ : ∃ (κ : Type) (a : κ → ι), Function.Injective a ∧
        Submodule.span (F o) (Set.range (φ ∘ a)) = Submodule.span (F o) (Set.range φ) ∧
        LinearIndependent (F o) (φ ∘ a) := exists_linearIndependent' (F o) φ
    have : Finite κ := Finite.of_injective a ha
    set k := Nat.card κ
    set castEquiv := Finite.equivFin κ
    set a' : Fin k → ι := a ∘ castEquiv.symm
    have ha' : Function.Injective a' := ha.comp castEquiv.symm.injective
    have hLinIndep : LinearIndependent (F o) (φ ∘ a') := hli.comp _ castEquiv.symm.injective
    have hSpanEq : Submodule.span (F o) (Set.range (φ ∘ a')) = Submodule.span (F o) (Set.range φ) := by
      rw [← hSpan]
      exact congrArg _ (castEquiv.symm.surjective.range_comp (φ ∘ a))
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (F o)).mp (by rw [hSpanEq]; exact h o)
    set A : Matrix (Fin (M o)) (Fin k) (F o) := Matrix.of fun j l => coord8 (a' l) o j
    have hφA : ∀ l, φ (a' l) = ∑ j, A j l • b o j := fun l => hRootEq3 (a' l) o
    have hA : LinearIndependent (F o) A.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hAg : A.mulVec g = 0 := by
        funext j
        have := congrFun hg j
        simpa [Matrix.mulVec, dotProduct, Matrix.col, Finset.sum_apply, mul_comm] using this
      refine Fintype.linearIndependent_iff.mp hLinIndep g ?_
      simp only [Function.comp_apply, hφA]
      rw [sum_smul_sum_eq_sum_mul_vec_smul A g (b o), hAg]
      simp
    have hAConditions : A.mulVec d = constantCoords o := coeffs_eq_of_linearIndependent (hb o) (by
      rw [← sum_smul_sum_eq_sum_mul_vec_smul, ← hLocalEq4 o, ← hd]
      simp only [Function.comp_apply, hφA])
    have hX : 1 ≤ max 1 (H o) := le_max_left _ _
    have hB0 : 0 ≤ Reduction4 * max 1 (H o) := mul_nonneg hReductionPos2 (by linarith)
    have hUpper3 : ∀ j l, ht (A j l) ≤ Reduction4 * max 1 (H o) := fun j l => (hyΦ (a' l) o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le hBaseNonneg2
        (Finset.single_le_sum (fun i _ => hTermNonneg21 i) (Finset.mem_univ _))) (by linarith))
    have hValLe : ∀ j, ht (constantCoords o j) ≤ Reduction4 * max 1 (H o) := fun j => (hPsiEq6 o j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hTermNonneg21 i)) (by linarith))
    have hdBound2 := hCAux2 k (F o) (Fin (M o)) A (constantCoords o) d _ hB0 hA hUpper3 hValLe hAConditions
    have hk : k ≤ Fintype.card ι := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective a ha
    have hFactorD : CoordStepRel k ≤ D :=
      Finset.single_le_sum (fun k _ => hCSign k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    refine ⟨Function.extend a' d 0, fun i => ?_, ?_⟩
    · by_cases hi : ∃ l, a' l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [ha'.extend_apply]
        exact (hdBound2 l).trans (mul_le_mul_of_nonneg_right hFactorD (by linarith))
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, ht_zero]
        exact mul_nonneg hD0 (by linarith)
    · rw [← hd]
      refine Fintype.sum_of_injective a' ha' _ _ (fun i hi => ?_) fun l => ?_
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_smul]
      · rw [ha'.extend_apply]
        rfl
  choose c hc hcEq5 using hSolution
  refine ⟨fun i => ⟨fun o => c o i, heightControlledRing.mem_subsystem_iff.mpr ⟨D * (Reduction4 + 1), fun o => (hc o i).trans ?_⟩⟩, hcEq5⟩
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left 1 (H o)) hD0, mul_nonneg hD0 hReductionPos2]

end ArithmeticCore.FrobeniusProjectiveFiltration
