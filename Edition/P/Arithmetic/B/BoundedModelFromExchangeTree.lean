/- Reading edition
Constructs a bounded model without parameters from an exchange tree and a presentation,
using polynomial renaming and transfer of frame identities through a subring.
-/

module
public import P.Arithmetic.S.SpecializationViaFunctionalGraphs

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core MvPolynomial FunctionalGraphs

private theorem small_rename_inr_of_le {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n) {P : MvPolynomial ι ℤ}
    (h : Small2 X b P) : Small2 X n (rename (Sum.inr : ι → Empty ⊕ ι) P) := by
  classical
  refine ⟨(totalDegree_rename_le _ _).trans (h.1.trans hb), le_trans (le_of_eq ?_)
    (h.2.trans (Nat.pow_le_pow_right (by omega) hb))⟩
  rw [coeffNatAbsSum5, coeffNatAbsSum5, support_rename_of_injective Sum.inr_injective,
    Finset.sum_image fun _ _ _ _ e => Finsupp.mapDomain_injective Sum.inr_injective e]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain _ Sum.inr_injective]

private theorem small_univariate_rename_inr_of_le {ι : Type} {X b n : ℕ} (hX : 2 ≤ X) (hb : b ≤ n)
    {q : Polynomial (MvPolynomial ι ℤ)} (h : SmallUnivariate X b q) :
    SmallUnivariate X n (q.map (rename (Sum.inr : ι → Empty ⊕ ι)).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (h.1.trans hb), fun k => by
    rw [Polynomial.coeff_map]
    exact small_rename_inr_of_le hX hb (h.2 k)⟩

private theorem transfer_frame_slot_identities {s d X b : ℕ} {K : IntermediateFunctionField s} {𝒟 : CoordinateDerivations K} {ζ : K} {x : Fin d → K}
    {S : Finset (Frame d s)} (𝒯 : EliminationTree 𝒟 (frameValue ζ x) X b S) (h0 : ∀ φ, 𝒯.frameLabelValue φ ≠ 0) {A : Type}
    [CommRing A] {Γ : Subring (K × A)} (hΓ : IsFunctionalGraph Γ) {T : Fin s → A} {v : FrameLabel d s S → A}
    (hT : ∀ i, (coordinateVariable2 K i, T i) ∈ Γ) (hWitness : ∀ φ, (𝒯.frameLabelValue φ, v φ) ∈ Γ) :
    (∀ φ, v φ * v (!φ.1, φ.2) = 1) ∧ (∀ i, v (frameCoordinateIndex 𝒯.root i) = T i) ∧ v (treeAuxIndex 𝒯.root 2) = ∏ i, T i ∧
    ∀ β ≠ 𝒯.root, ∀ y : Option (Fin s) → A, y none = v (frameCoordinateIndex (𝒯.par β) (𝒯.pos β)) →
      (∀ i, y (some i) = v (frameCoordinateIndex β i)) → aeval y (𝒯.P β) = 0 ∧
      v (treeAuxIndex β 0) * aeval y (pderiv none (𝒯.P β)) = 1 ∧
      v (treeAuxIndex β 1) * aeval y (pderiv (some (𝒯.pos β)) (𝒯.P β)) = 1 ∧
      v (treeAuxIndex β 2) * v (frameCoordinateIndex (𝒯.par β) (𝒯.pos β)) * v (treeAuxIndex β 1) =
        -(v (treeAuxIndex (𝒯.par β) 2) * v (frameCoordinateIndex β (𝒯.pos β)) * v (treeAuxIndex β 0)) := by
  have eq : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → a = a' → c = c' :=
    fun h h' e => functional_graph_snd_unique hΓ h (e ▸ h')
  have mul : ∀ {a a' : K} {c c' : A}, (a, c) ∈ Γ → (a', c') ∈ Γ → (a * a', c * c') ∈ Γ := fun h h' => Γ.mul_mem h h'
  have one : ((1 : K), (1 : A)) ∈ Γ := Γ.one_mem
  have fr : ∀ (β : S) i, (cellEvaluation (frameValue ζ x) β.1 i, v (frameCoordinateIndex β i)) ∈ Γ := fun β i => by
    have e : 𝒯.frameLabelValue (frameCoordinateIndex β i) = cellEvaluation (frameValue ζ x) β.1 i := by
      unfold frameCoordinateIndex cellEvaluation
      cases β.1 i <;> rfl
    exact e ▸ hWitness _
  have twistedBlock : ∀ β : S, ((∏ i, cellEvaluation (frameValue ζ x) β.1 i) / 𝒟.det (cellEvaluation (frameValue ζ x) β.1),
    v (treeAuxIndex β 2)) ∈ Γ := fun β => hWitness (treeAuxIndex β 2)
  have mem_roots_map_of_eval_eq_zero : cellEvaluation (frameValue ζ x) 𝒯.root.1 = coordinateVariable2 K := by
    rw [𝒯.eval_specialized_root_eq_zero]
    rfl
  refine ⟨?_, fun i => eq (fr _ i) (hT i) (congrFun mem_roots_map_of_eval_eq_zero i), ?_, fun β hβ y hyPos one_le_y => ?_⟩
  · rintro ⟨_ | _, φ⟩
    · exact eq (mul (hWitness _) (hWitness _)) one (mul_inv_cancel₀ (h0 (false, φ)))
    · exact eq (mul (hWitness _) (hWitness _)) one (inv_mul_cancel₀ (h0 (false, φ)))
  · have h1 := aeval_pair_mem2 hT (∏ i, MvPolynomial.X i)
    simp only [map_prod, aeval_X] at h1
    have h2 : (Matrix.of fun a i => 𝒟.D i (coordinateVariable2 K a)) = 1 := Matrix.ext fun a i => by
      rw [Matrix.of_apply, 𝒟.coord, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    exact eq (twistedBlock _) h1 (by rw [mem_roots_map_of_eval_eq_zero, CoordinateDerivations.det, h2, Matrix.det_one, div_one])
  obtain ⟨-, e1, e2, e3, hEstimate12, hRelBound⟩ := 𝒯.edge β hβ
  have p1 : cellEvaluation (frameValue ζ x) (𝒯.par β).1 (𝒯.pos β) = coordinateVariable2 K (𝒯.pos β) := by
    rw [cellEvaluation, e1, Function.update_self]
    rfl
  have p2 : ∏ i ∈ Finset.univ.erase (𝒯.pos β), cellEvaluation (frameValue ζ x) (𝒯.par β).1 i =
      ∏ i ∈ Finset.univ.erase (𝒯.pos β), cellEvaluation (frameValue ζ x) β.1 i := Finset.prod_congr rfl fun i hi => by
    rw [cellEvaluation, cellEvaluation, e1, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have arg : ∀ o, (extendedCellEval (frameValue ζ x) β.1 (𝒯.pos β) o, y o) ∈ Γ := by
    rintro (_ | i)
    · have := fr (𝒯.par β) (𝒯.pos β)
      rwa [p1, ← hyPos] at this
    · exact one_le_y i ▸ fr β i
  have u0 : (nonzeroOrOne (aeval (extendedCellEval (frameValue ζ x) β.1 (𝒯.pos β)) (pderiv none (𝒯.P β)))⁻¹, v (treeAuxIndex β 0)) ∈ Γ :=
    hWitness (treeAuxIndex β 0)
  have u1 : (nonzeroOrOne (aeval (extendedCellEval (frameValue ζ x) β.1 (𝒯.pos β)) (pderiv (some (𝒯.pos β)) (𝒯.P β)))⁻¹,
    v (treeAuxIndex β 1)) ∈ Γ := hWitness (treeAuxIndex β 1)
  rw [nonzeroOrOne, if_neg (inv_ne_zero e3)] at u0
  rw [nonzeroOrOne, if_neg (inv_ne_zero hEstimate12)] at u1
  refine ⟨hΓ _ (e2 ▸ aeval_pair_mem2 arg _), eq (mul u0 (aeval_pair_mem2 arg _)) one (inv_mul_cancel₀ e3),
    eq (mul u1 (aeval_pair_mem2 arg _)) one (inv_mul_cancel₀ hEstimate12),
    eq (mul (mul (twistedBlock β) (fr _ _)) u1) (Γ.neg_mem (mul (mul (twistedBlock _) (fr β _)) u0)) ?_⟩
  have d1 := (𝒯.det_ne_zero2 β).1
  show _ = -(_ : K)
  rw [eq_div_of_mul_eq e3 hRelBound, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (𝒯.pos β)),
    ← Finset.mul_prod_erase _ (cellEvaluation (frameValue ζ x) (𝒯.par β).1) (Finset.mem_univ (𝒯.pos β)), p2]
  field_simp

theorem bounded_model_of_tree_presentation : ModelConstructionExists := by
  intro X b₁ b₂ n s d Θ 𝒟 ζ x S 𝒯 R hX h₁ h₂ h0
  refine ⟨{
    dl := rename .inr R.dl
    W := (minpoly (IntegerPolynomialRing s) Θ).map (rename .inr).toRingHom
    el := fun φ => (R.el φ).map (rename .inr).toRingHom
    mp := fun φ => (minpoly (IntegerPolynomialRing s) (Polynomial.aeval Θ (R.el φ))).map (rename .inr).toRingHom
    inv := fun φ => (!φ.1, φ.2)
    fr := frameCoordinateIndex
    root := 𝒯.root
    par := 𝒯.par
    rk := fun β => (Finset.univ.filter fun i => β.1 i ≠ none).card
    pos := 𝒯.pos
    P := fun β => rename .inr (𝒯.P β)
    u := fun β => treeAuxIndex β 0
    u' := fun β => treeAuxIndex β 1
    twistedBlock := fun β => treeAuxIndex β 2
    monic := ⟨(minpoly.monic (integralClosure.isIntegral _)).map _,
      fun _ => (minpoly.monic (integralClosure.isIntegral _)).map _⟩
    rank_le_s := fun β => (Finset.card_le_univ _).trans (Fintype.card_fin s).le
    base_eq := by simp [𝒯.eval_specialized_root_eq_zero]
    step := fun β hβ => ?_ }, ⟨small_rename_inr_of_le hX h₂ R.small.1, small_univariate_rename_inr_of_le hX h₂ R.small.2.2.1,
      fun φ => ⟨small_univariate_rename_inr_of_le hX h₂ (R.small.2.2.2 φ).1, small_univariate_rename_inr_of_le hX h₂ (R.small.2.2.2 φ).2⟩,
      fun β => small_rename_inr_of_le hX h₁ (𝒯.det_ne_zero2 β).2⟩, ?_, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩
  · obtain ⟨e0, e1, -⟩ := 𝒯.edge β hβ
    refine ⟨Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨𝒯.pos β, by simpa using e0, by simp [e1]⟩),
      fun i hi => by rw [frameCoordinateIndex, frameCoordinateIndex, e1, Function.update_of_ne hi]⟩
    rcases eq_or_ne i (𝒯.pos β) with rfl | h
    · simpa using e0
    · simpa [e1, h] using hi
  · intro A _ T ϑ v a1 a2 a3
    simp only [evalSum_rename_inr, evalConstraint_map_rename_inr, Polynomial.derivative_map, pderiv_rename Sum.inr_injective] at a1 a2 a3 ⊢
    obtain ⟨c1, c2, -⟩ := R.spec A T ϑ v a1 a2 a3
    obtain ⟨Γ, hΓ, hT, hWitness⟩ := exists_functional_graph_of_presentation R a1 a2 a3
    obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux⟩ := transfer_frame_slot_identities 𝒯 h0 hΓ hT hWitness
    exact ⟨c1, fun φ => ⟨one_le_I_two φ, c2 φ⟩, alpha_add_three_le_two_pow_I_two, one_le_second_constant, fun β hβ => scaled_second_constant_le_aux β hβ _ rfl fun _ => rfl⟩

end ArithmeticCore.UniformSelection.PolyNorms
