/- Reading edition
Shows that specialization commutes with polynomial evaluation and that permuting
coordinates multiplies the logarithmic derivative determinant by the permutation sign.
-/

module
public import P.Vojta.D.DifferentialModelAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Derivations2
open MvPolynomial NumberField

section Values
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

theorem val_eq_map_of_mem {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem mem_and_val_mul {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [val_eq_map_of_mem z (mul_mem h h'), val_eq_map_of_mem z h, val_eq_map_of_mem z h', ← map_mul]
  rfl

theorem val_neg2 {y : K} (h : y ∈ z.A) : z.val (-y) = -z.val y := by
  rw [val_eq_map_of_mem z (neg_mem h), val_eq_map_of_mem z h, ← map_neg]
  rfl

theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_map_of_mem z z.A.one_mem]
  exact map_one z.φ

theorem val_subtype_eq_map (y : z.A) : z.val (z.A.subtype y) = z.φ y := dif_pos y.2

theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_map_of_mem z z.A.zero_mem]
  exact map_zero z.φ

end Values

section Auxiliary18
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem map_eval_pair (k : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    k (evaluationHom2 c x f) = evaluationHom2 (k ∘ c) (k ∘ x) f := by
  simp only [evaluationHom2, coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim, RingHom.ext_int (k.comp (Int.castRingHom S)) (Int.castRingHom S')]

theorem map_eval_coeff_poly3 (k : S →+* S') (c : γ → S) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    k (evalCoeffPoly c x Θ a) = evalCoeffPoly (k ∘ c) (k ∘ x) (k Θ) a := by
  unfold evalCoeffPoly
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun f => map_eval_pair k c x f

theorem map_aeval_int (k : S →+* S') (c : γ → S) (g : MvPolynomial γ ℤ) : k (aeval c g) = aeval (k ∘ c) g := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (k.comp (algebraMap ℤ S)) (algebraMap ℤ S')]

end Auxiliary18

section ValuedEvaluation
variable {K F γ ι : Type} [Field K] [Field F] (z : RationalPoint2 K F) (c : γ → K) (x : ι → K)
  (hc : ∀ g, c g ∈ z.A) (hx : ∀ i, x i ∈ z.A)
include hc hx

theorem mem_and_val_eval_params_and_vars (f : MvPolynomial (γ ⊕ ι) ℤ) :
    evaluationHom2 c x f ∈ z.A ∧ z.val (evaluationHom2 c x f) = evaluationHom2 (z.val ∘ c) (z.val ∘ x) f := by
  have e := map_eval_pair z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) f
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [val_subtype_eq_map, map_eval_pair, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (val_eq_map_of_mem z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (val_eq_map_of_mem z (hx i)).symm]

theorem eval_coeff_poly_mem_and_val (Θ : K) (hΘ : Θ ∈ z.A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalCoeffPoly c x Θ a ∈ z.A ∧ z.val (evalCoeffPoly c x Θ a) = evalCoeffPoly (z.val ∘ c) (z.val ∘ x) (z.val Θ) a := by
  have e := map_eval_coeff_poly3 z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) ⟨Θ, hΘ⟩ a
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl,
    show z.A.subtype ⟨Θ, hΘ⟩ = Θ from rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [val_subtype_eq_map, map_eval_coeff_poly3, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (val_eq_map_of_mem z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (val_eq_map_of_mem z (hx i)).symm,
    ← val_eq_map_of_mem z hΘ]

end ValuedEvaluation

theorem aeval_mem_and_val_aeval28 {K F γ : Type} [Field K] [Field F] (z : RationalPoint2 K F) (c : γ → K) (hc : ∀ g, c g ∈ z.A)
    (g : MvPolynomial γ ℤ) : aeval c g ∈ z.A ∧ z.val (aeval c g) = aeval (z.val ∘ c) g := by
  have e := map_aeval_int z.A.subtype (fun j => (⟨c j, hc j⟩ : z.A)) g
  rw [show (z.A.subtype ∘ fun j => (⟨c j, hc j⟩ : z.A)) = c from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [val_subtype_eq_map, map_aeval_int, show (z.φ ∘ fun j => (⟨c j, hc j⟩ : z.A)) = z.val ∘ c from funext fun j => (val_eq_map_of_mem z (hc j)).symm]

theorem logDerivDet_comp_perm {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K) (u : Fin s → K)
    (π : Equiv.Perm (Fin s)) : logJacobianDet d (u ∘ π) = ((Equiv.Perm.sign π : ℤ) : K) * logJacobianDet d u := by
  unfold logJacobianDet
  exact Matrix.det_permute' π (Matrix.of fun a i => d a (u i) / u i)

theorem logDerivDet_perm_eq_or_neg {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K)
    (u : Fin s → K) (π : Equiv.Perm (Fin s)) : logJacobianDet d (u ∘ π) = logJacobianDet d u ∨ logJacobianDet d (u ∘ π) = -logJacobianDet d u := by
  rw [logDerivDet_comp_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

theorem frame_specialization_of_bounded_model : ConclusionOfFiltrationModel := by
  intro model 𝒟 gate X hs B _ ξ _ hξ
  classical
  obtain ⟨t, hgen⟩ := X.finiteSet
  let c : {y // y ∈ t} → X.K := Subtype.val
  have hκ : X.κ = IntermediateField.adjoin ℚ (Set.range c) := by
    rw [← hgen]
    congr 1
    ext y
    simp [c]
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, fiberSumTensor, hcomplete, hdl, hW, heAux, hph, hfr⟩ := model X hs _ c hκ B ξ hξ
  choose node perm hπ using hfr
  let G : Finset X.K := t ∪ Finset.univ.image X.T ∪ {ϑ, (evaluationHom2 c X.T 𝓜.dl)⁻¹} ∪ Finset.univ.image v ∪
    Finset.univ.image (fun p : B × Fin X.s => ξ p.1 p.2) ∪ Finset.univ.image (fun β => logJacobianDet X.D (ξ β))
  refine ⟨t, G, fun y hy => ?_, fun y hy => by simp [G, hy], fun i => by simp [G], ?_⟩
  · rw [← hgen]
    exact IntermediateField.subset_adjoin ℚ _ hy
  intro δ hδ C
  obtain ⟨e, he⟩ := gate _ Φ B' X.s 𝓜 (differenceChartEquations c) hs fiberSumTensor hcomplete δ hδ C
  refine ⟨e, fun d hd r hr => ?_⟩
  obtain ⟨ρ, hρ, hF⟩ := he d hd r hr
  refine ⟨ρ, hρ, fun F _ _ hdeg z J hA hdisc hS hC a b hsum => ?_⟩
  have hc : ∀ g, c g ∈ z.A := fun g => hA _ (by simp [G, c])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (by simp [G])
  have hComparisonStep : ϑ ∈ z.A := hA _ (by simp [G])
  have hinv : (evaluationHom2 c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (by simp [G])
  have hWitness : ∀ f, v f ∈ z.A := fun f => hA _ (by simp [G])
  have hL : ∀ β, logJacobianDet X.D (ξ β) ∈ z.A := fun β => hA _ (by simp [G])
  obtain ⟨hLogDerivMem, hComp16⟩ := mem_and_val_eval_params_and_vars z c X.T hc hT 𝓜.dl
  have hlAux3 : evaluationHom2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← hComp16]
    intro h0
    have h1 := mem_and_val_mul z hLogDerivMem hinv
    rw [mul_inv_cancel₀ hdl, val_one2, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hPreserved : VanishesOnIdeal (differenceChartEquations c) (z.val ∘ c) := by
    intro g hg
    rw [← (aeval_mem_and_val_aeval28 z c hc g).2, (RingHom.mem_ker).1 hg, val_zero2]
  have hW' : evalCoeffPoly (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (eval_coeff_poly_mem_and_val z c X.T hc hT ϑ hComparisonStep 𝓜.W).2, hW, val_zero2]
  have hElim3 : ∀ f, evaluationHom2 (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      evalCoeffPoly (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← hComp16, ← (eval_coeff_poly_mem_and_val z c X.T hc hT ϑ hComparisonStep (𝓜.el f)).2, ← heAux f, Function.comp_apply,
      mem_and_val_mul z hLogDerivMem (hWitness f)]
  have hj : ∀ β, (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = z.val (logJacobianDet X.D (ξ β)) ∨
      (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = -z.val (logJacobianDet X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases logDerivDet_perm_eq_or_neg X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← mem_and_val_mul z (hWitness _) (hL β), h1, val_one2]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← val_neg2 z (hL β), ← mem_and_val_mul z (hWitness _) (neg_mem (hL β)), h1, val_one2]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = w (z.val (logJacobianDet X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have hInfPlace : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = p (z.val (logJacobianDet X.D (ξ β))) := fun p β => hw p.1 β
  have hFinPlace : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.twistedBlock (node β))))⁻¹ = p (z.val (logJacobianDet X.D (ξ β))) := fun p β => hw p.1 β
  have hCompare : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : placeLogSum (fun β => (z.val (v (𝓜.twistedBlock β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = placeLogSum (fun β => z.val (logJacobianDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold placeLogSum
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [hInfPlace]
    · refine finsum_congr fun w => ?_
      simp only [Function.comp_apply]
      rw [hFinPlace]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hCompare w (b w)).1 h1) h2
      · exact absurd ((hCompare w (b w)).2 h2) h1
      · rfl
  exact hF F hdeg J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) hdisc hPreserved (fun g => hS _ g.2)
    (hC _ (by simp [G])) (fun f => hC _ (by simp [G])) hlAux3 hW' hElim3 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)

end ArithmeticCore.V.Derivations2
