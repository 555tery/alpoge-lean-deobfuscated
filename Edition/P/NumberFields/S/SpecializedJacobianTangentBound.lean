/- Reading edition
Proves the specialized Jacobian bound from tangent bounds, after showing that the height
recursion at four iterates of the base function, plus one, stays below its value at the
lifted function.
-/

import P.NumberFields.E.ExplicitHeightReductionStatements
import P.Vojta.S.SpecializedLogJacobianBounds

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open NumberField Height MvPolynomial Module StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field
open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound
open Fintype (card)

namespace SpecializedJacobianOfTangentBound

theorem one_add_height_recursion_four_le_lift (hT : heightRecursionProperties) {G G' : ℕ → ℕ} (hGLePow : Lift G G') (F : Type) [Field F]
    [NumberField F] (g : ℕ) : 1 + parameterBound4 (G (G (G (G g)))) F ≤ parameterBound4 (G' g) F := by
  obtain ⟨-, hmono, hControl4, -, hmul⟩ := hT F
  have hG : Good G := hGLePow.1
  have hb : 1 ≤ G (G (G (G g))) := le_trans (by omega) (add_two_le_growth2 hG (G (G (G g))))
  have h1 : (1 : ℝ) ≤ parameterBound4 (G (G (G (G g)))) F :=
    le_trans (by exact_mod_cast hb) (hControl4 _)
  have h2 : ((2 : ℕ) : ℝ) * parameterBound4 (G (G (G (G g)))) F ≤ parameterBound4 (2 * G (G (G (G g)))) F := hmul _ 2
  have h3 : 2 * G (G (G (G g))) ≤ G' g :=
    (two_mul_le_growth hG _).trans (iterate_le_of_lift hGLePow (by norm_num : 5 ≤ 99) g)
  have h4 := hmono _ _ h3
  push_cast at h2
  linarith

end SpecializedJacobianOfTangentBound

open SpecializedJacobianOfTangentBound in
theorem specialised_frame_bound_of_estimates : SpecializedJacobianOfTangentBound := by
  intro hBoundCast G G' hGLePow hL hR hF g P T B _ u hBControl hDual3 hB hu hIndexJ
  classical
  obtain ⟨hAlgSizeOf, hGrowthProp, -, -, -, -, hFiniteDegreeSteps, hSizeG, -⟩ := hL
  have hG : Good G := hGLePow.1
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hBControl.2.1 }
  have hx : ∀ b, AlgOfSize2 g E.y (P.x b) := hBControl.2.2.1
  have hT : Function.Injective T := hBControl.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := hBControl.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := hBControl.1; omega
  have hg2 : g + 2 ≤ G g := add_two_le_growth2 hG g
  have hIterBound2 : G g + 2 ≤ G (G g) := add_two_le_growth2 hG (G g)
  have hGSmall : G (G g) + 2 ≤ G (G (G g)) := add_two_le_growth2 hG (G (G g))
  have hgBound6 : G (G (G g)) + 2 ≤ G (G (G (G g))) := add_two_le_growth2 hG (G (G (G g)))
  have hScaleBound7 : ∀ β i, AlgOfSize2 (G g) E.y (u β i) := fun β i =>
    (hGrowthProp E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    hIndexJ β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb hQNonneg hQLower using fun p : B × Fin P.n => hFiniteDegreeSteps E (G g) (u p.1 p.2) (hScaleBound7 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have hXi11 : ∀ p, ξ ∘ includeRelationVariables p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (includeRelationVariables p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, hXi11]
    exact hQNonneg p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := mul_le_growth_of_le_add_two hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have hXi9 : ∀ l, AlgOfSize2 (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact alg_of_size_mono2 (le_growth18 hG g) (hx (T t))
    · exact hScaleBound7 p.1 p.2
  obtain ⟨generators3, hGenerators2, hHeight⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => alg_of_size_mono2 (le_growth18 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact hXi9 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.auxProof]
      exact IntermediateField.mem_top)

  have hCubeLower : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → AlgOfSize2 (G^[k] g) E.y f → AlgOfSize2 (G' g) E.y f :=
    fun hk hf => alg_of_size_mono2 (iterate_le_of_lift hGLePow hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, AlgOfSize2 k E.y f → AlgOfSize2 (G k) E.y f⁻¹ :=
    fun hf => (hAlgSizeOf E _ _ _ hf hf).2.2.2.1
  have hDerivationAux : ∀ s (p : B × Fin P.n), AlgOfSize2 (G (G (G g))) E.y (P.shiftDerivation s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → AlgOfSize2 (G (G g)) E.y (m : P.K) := fun m hm =>
      (hAlgSizeOf E _ _ _ (hScaleBound7 p.1 p.2) (hScaleBound7 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine hSizeG E (G (G g)) (P.shiftDerivation s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (alg_of_size_mono2 (le_growth18 hG _) (hScaleBound7 p.1 p.2))
    show AlgOfSize2 (G (G g)) E.y (P.shiftDerivation s (P.x (T l)))
    rw [hDual3 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have hInvSize : ∀ β, AlgOfSize2 (G^[6] g) E.y (P.logJacobian2 (u β))⁻¹ := by
    intro β
    have hEntryBound : ∀ i j, AlgOfSize2 (G (G (G (G g)))) E.y (P.shiftDerivation j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (hAlgSizeOf E _ _ _ (hDerivationAux j (β, i))
        (alg_of_size_mono2 (le_growth18 hG _) (hInv (hScaleBound7 β i)))).2.1
    have hDetAux4 := (hGrowthProp E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.shiftDerivation j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) hEntryBound
    exact hInv hDetAux4
  have hQProp : ∀ p : B × Fin P.n, AlgOfSize2 (G^[5] g) E.y (aeval (ξ ∘ includeRelationVariables p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((hGrowthProp E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ includeRelationVariables p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, bounded_mono119 (two_mul_le_growth hG _) (bounded_pderiv (hQb p) none),
        bounded_one _, by simp, by simp⟩)
    rw [hXi11]
    cases o with
    | none => exact alg_of_size_mono2 ((le_growth18 hG _).trans (le_growth18 hG _)) (hScaleBound7 p.1 p.2)
    | some t => exact alg_of_size_mono2 (growth_iterate_mono14 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let GeometricPointStabilizers := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let hEAux7 := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.shiftDerivation q.1 (u q.2.1 q.2.2)
  let hFamilyEq := Finset.univ.image fun β => (P.logJacobian2 (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ includeRelationVariables p) (pderiv none (Q p)))⁻¹
  refine ⟨generators3 ∪ Finset.univ.image ξ ∪ GeometricPointStabilizers ∪ hEAux7 ∪ hFamilyEq ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := hGenerators2.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have finiteness_branch_of_auxiliary_results : GeometricPointStabilizers.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have slotLabels : hEAux7.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact mul_le_growth_of_le_add_two hG (by omega) (by omega))
    have widthFactor : hFamilyEq.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have hPowerLower2 : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (generators3 ∪ Finset.univ.image ξ ∪ GeometricPointStabilizers ∪ hEAux7 ∪ hFamilyEq ∪ E6).card ≤
        generators3.card + (Finset.univ.image ξ).card + GeometricPointStabilizers.card + hEAux7.card + hFamilyEq.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have h6 : 6 * G (G g) ≤ G (G (G g)) := mul_le_growth_of_le_add_two hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := iterate_le_of_lift hGLePow (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, GeometricPointStabilizers, hEAux7, hFamilyEq, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact hCubeLower (k := 2) (by norm_num) (hGenerators2.2 f hf)
    · exact hCubeLower (k := 1) (by norm_num) (hXi9 l)
    · exact hCubeLower (k := 2) (by norm_num) (hInv (hScaleBound7 p.1 p.2))
    · exact hCubeLower (k := 3) (by norm_num) (hDerivationAux q.1 q.2)
    · exact hCubeLower (by norm_num) (hInvSize β)
    · exact hCubeLower (by norm_num) (hQProp p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ generators3 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ GeometricPointStabilizers ∨ f ∈ hEAux7 ∨ f ∈ hFamilyEq ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have hXiMem : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hInvMem18 : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have hDerivMem7 : ∀ s l, P.shiftDerivation s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.shiftDerivation s (P.x (T t)) ∈ z.A
      rw [hDual3 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have hValMem2 : ∀ β, (P.logJacobian2 (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have hQLeAux : ∀ p, (aeval (ξ ∘ includeRelationVariables p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have hQAux2 : ∀ p, z.val (aeval (ξ ∘ includeRelationVariables p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (val_inv_properties z (aeval_mem_and_val_aeval26 z (ξ ∘ includeRelationVariables p) (fun o => hXiMem _) _).1 (hQLeAux p) (by rw [hXi11]; exact hQLower p)).1
  have htan := tangent_of_specialised_derivations (fun s => P.shiftDerivation s) ξ ρ hρ (fun s t => hDual3 t s) z hXiMem hDerivMem7
    (det_specialised_jacobian_ne_zero ξ Q z hXiMem hQAux2)
  have hBounded3 : ∀ p, Bounded2 (G (G (G g))) (ρ p) := fun p =>
    bounded_rename25 (index_map_injective p) (bounded_mono119 (le_growth18 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) hBounded3 F _ _ htan with hex | hineq
  · exact Or.inl (exceptional_mono (iterate_le_of_lift hGLePow (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.logJacobian2 (u β)) ∈ z.A ∧ tangentLogMinor (fun l => z.val (ξ l))
      (fun s l => z.val (P.shiftDerivation s (ξ l))) (I β) = z.val (P.logJacobian2 (u β)) := fun β =>
    det_mem_and_tangent_log_minor_eq_val_det (fun s => P.shiftDerivation s) ξ z (I β) (fun t => hu0 β t) (fun t => hXiMem _) (fun t => hInvMem18 (β, t))
      (fun s t => hDerivMem7 s _)
  have hNonzero : ∀ β, tangentLogMinor (fun l => z.val (ξ l)) (fun s l => z.val (P.shiftDerivation s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (val_inv_properties z (hfr β).1 (hValMem2 β) (hIndexJ β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => hNonzero (a w)) (fun w => hNonzero (b w))
  have heq : placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i)) a b =
      placeLogSum (tangentLogMinor (fun l => z.val (ξ l)) (fun s l => z.val (P.shiftDerivation s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.logJacobian2 (u β))) =
        fun β => tangentLogMinor (fun l => z.val (ξ l)) (fun s l => z.val (P.shiftDerivation s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (four_factor_product_le_growth hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := weighted_height_sum_le_projective (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, val_one2]) (G (G g)) g (G (G (G g)))
    (fun l => hHeight F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  have hProd := one_add_height_recursion_four_le_lift hBoundCast hGLePow F g
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hdt := mul_le_mul_of_nonneg_left hProd hFinrankNonneg
  rw [mul_add, mul_one] at hdt
  linarith

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
