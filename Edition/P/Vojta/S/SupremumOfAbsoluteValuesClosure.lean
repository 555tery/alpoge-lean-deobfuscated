/- Reading edition
Develops closure properties for real functions expressed as finite suprema of absolute
values on definable families, covering nonnegativity, pullback, products, maxima, finite
suprema and products, and case splits.
-/

import P.Vojta.F.FiniteSupremumIdentities
noncomputable section
namespace ArithmeticCore.Vojta
open scoped Classical

namespace SupRatioClosure
variable {P : Type} [HasSize P]

theorem shiftChain_of_size_le {α β : Type} [HasSize α] [HasSize β] {f : α → β} (h : ∀ a, sz (f a) ≤ sz a) : ShiftChainCondition f :=
  ShiftChainCondition.id'.of_sz_le h

theorem fewOptimal_psigma (p : P → Prop) {A : {π // p π} → Type} (h : IsAdmissible8 A) : IsAdmissible8 fun π => Σ' h : p π, A ⟨π, h⟩ := by
  have := h.1
  obtain ⟨B, c, m, b⟩ := h.2
  refine ⟨fun π => inferInstance, ⟨B, c, m, fun π => ?_⟩⟩
  show Nat.card _ ≤ B (sz π)
  by_cases hp : p π
  · have e : Nat.card (Σ' h : p π, A ⟨π, h⟩) = Nat.card (A ⟨π, hp⟩) :=
      Nat.card_congr ⟨fun x => x.2, fun k => ⟨hp, k⟩, fun _ => rfl, fun _ => rfl⟩
    rw [e]
    exact b ⟨π, hp⟩
  · have : IsEmpty (Σ' h : p π, A ⟨π, h⟩) := ⟨fun x => hp x.1⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

theorem fewOptimal_pi {I : P → Type} {K : (Σ π, I π) → Type} (hI : IsAdmissible8 I) (hK : IsAdmissible8 K) :
    IsAdmissible8 fun π => ∀ i, K ⟨π, i⟩ := by
  have := hI.1
  have := hK.1
  obtain ⟨c, hScaledBound, hc⟩ := hK.2.exists_uniform_sigma_size_bound
  refine ⟨fun π => inferInstance, (hScaledBound.pow hI.2).of_le2 fun π => ?_⟩
  have := Fintype.ofFinite (I π)
  rw [Nat.card_pi]
  calc ∏ i, Nat.card (K ⟨π, i⟩) ≤ ∏ _i : I π, c π := Finset.prod_le_prod' fun i _ => hc π i
    _ = c π ^ Nat.card (I π) := by rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

def IsSupOfAbsoluteValues (V : P → Type) (f : ∀ π, ValuedPoint (V π) → ℝ) : Prop :=
  ∃ (K : P → Type) (S : ∀ π (τ : ValuedPoint (V π)), K π → τ.k), IsAlgebraicFamily V K S ∧ ∀ π τ, f π τ = ⨆ k, τ.v (S π τ k)

variable {V : P → Type}

theorem IsSupOfAbsoluteValues.congr {f g : ∀ π, ValuedPoint (V π) → ℝ} (h : IsSupOfAbsoluteValues V f) (e : ∀ π τ, g π τ = f π τ) : IsSupOfAbsoluteValues V g :=
  let ⟨K, S, hS, e'⟩ := h; ⟨K, S, hS, fun π τ => (e π τ).trans (e' π τ)⟩

theorem IsSupOfAbsoluteValues.nonneg2 {f : ∀ π, ValuedPoint (V π) → ℝ} (h : IsSupOfAbsoluteValues V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨K, S, hS, e⟩ := h
  rw [e]
  exact Real.iSup_nonneg fun k => τ.v.nonneg _

theorem IsSupOfAbsoluteValues.pull (ha : AlgebraicClosureRules) {P' : Type} [HasSize P'] {ρ : P' → P} {f : ∀ π, ValuedPoint (V π) → ℝ} (h : IsSupOfAbsoluteValues V f)
    (t : ShiftChainCondition ρ) : IsSupOfAbsoluteValues (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨K, S, hS, e⟩ := h
  refine ⟨fun π => K (ρ π), fun π => S (ρ π), ⟨hS.1.comp t, ?_⟩, fun π => e (ρ π)⟩
  exact ha.pull hS.2 (ρ := fun q : (Σ π, K (ρ π)) => (⟨ρ q.1, q.2⟩ : Σ π, K π))
    ((t.comp (ShiftChainCondition.sigma2 .id')).of_sz_le fun _ => le_rfl)

theorem IsSupOfAbsoluteValues.of_bounded_annihilating_polynomial (ha : AlgebraicClosureRules) {f : ∀ π (τ : ValuedPoint (V π)), τ.k} (h : IsRegularFamily2 V f) : IsSupOfAbsoluteValues V fun π τ => τ.v (f π τ) :=
  ⟨fun _ => Unit, fun π τ (_ : Unit) => f π τ, ⟨IsAdmissible8.const Unit, ha.pull h (ShiftChainCondition.sigma2 .id')⟩, fun _ _ => ciSup_const.symm⟩

theorem IsSupOfAbsoluteValues.mul (ha : AlgebraicClosureRules) {f g : ∀ π, ValuedPoint (V π) → ℝ} (hf : IsSupOfAbsoluteValues V f) (hg : IsSupOfAbsoluteValues V g) :
    IsSupOfAbsoluteValues V fun π τ => f π τ * g π τ := by
  obtain ⟨K, S, hS, e⟩ := hf
  obtain ⟨L, T, hT, e'⟩ := hg
  refine ⟨fun π => K π × L π, fun π τ q => S π τ q.1 * T π τ q.2, ⟨hS.1.abelianProd hT.1, ?_⟩, fun π τ => ?_⟩
  · exact ha.mul (ha.pull hS.2 (ρ := fun q : (Σ π, K π × L π) => (⟨q.1, q.2.1⟩ : Σ π, K π)) (shiftChain_of_size_le fun _ => le_rfl))
      (ha.pull hT.2 (ρ := fun q : (Σ π, K π × L π) => (⟨q.1, q.2.2⟩ : Σ π, L π)) (shiftChain_of_size_le fun _ => le_rfl))
  · have := hS.1.1 π
    have := hT.1.1 π
    dsimp only
    rw [e, e', ← ciSup_prod_mul _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _]
    simp only [map_mul]

theorem IsSupOfAbsoluteValues.max (ha : AlgebraicClosureRules) {f g : ∀ π, ValuedPoint (V π) → ℝ} (hf : IsSupOfAbsoluteValues V f) (hg : IsSupOfAbsoluteValues V g) :
    IsSupOfAbsoluteValues V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨K, S, hS, e⟩ := hf
  obtain ⟨L, T, hT, e'⟩ := hg
  refine ⟨fun π => K π ⊕ L π, fun π τ => Sum.elim (S π τ) (T π τ), ⟨hS.1.sum2 hT.1, ?_⟩, fun π τ => ?_⟩
  · refine ha.elim (V := fun q : (Σ π, K π ⊕ L π) => V q.1) (I := fun q => K q.1) (J := fun q => L q.1)
      (f := fun q τ x => Sum.elim (S q.1 τ) (T q.1 τ) x) (fun q => q.2) ?_ ?_
    · intro P' _ ρ t i
      exact ha.pull hS.2 (ρ := fun π => (⟨(ρ π).1, i π⟩ : Σ π, K π)) (t.of_sz_le fun _ => le_rfl)
    · intro P' _ ρ t i
      exact ha.pull hT.2 (ρ := fun π => (⟨(ρ π).1, i π⟩ : Σ π, L π)) (t.of_sz_le fun _ => le_rfl)
  · have := hS.1.1 π
    have := hT.1.1 π
    have h : ∀ x, τ.v (Sum.elim (S π τ) (T π τ) x) =
        Sum.elim (fun k => τ.v (S π τ k)) (fun l => τ.v (T π τ l)) x := fun x => by cases x <;> rfl
    dsimp only
    rw [iSup_congr h, ciSup_sum_elim _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _, e, e']

theorem IsSupOfAbsoluteValues.iSup_of_few_optimal (ha : AlgebraicClosureRules) {I : P → Type} {F : ∀ π, ValuedPoint (V π) → I π → ℝ} (hI : IsAdmissible8 I)
    (h : IsSupOfAbsoluteValues (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) : IsSupOfAbsoluteValues V fun π τ => ⨆ i, F π τ i := by
  obtain ⟨K, S, hS, e⟩ := h
  refine ⟨fun π => Σ i, K ⟨π, i⟩, fun π τ q => S ⟨π, q.1⟩ τ q.2,
    ⟨hI.sigma2 (I := fun a j => K ⟨a, j⟩) hS.1, ?_⟩, fun π τ => ?_⟩
  · exact ha.pull hS.2 (ρ := fun q : (Σ π, Σ i, K ⟨π, i⟩) => (⟨⟨q.1, q.2.1⟩, q.2.2⟩ : Σ p, K p))
      (shiftChain_of_size_le fun _ => le_rfl)
  · have := hI.1 π
    have := fun i => hS.1.1 ⟨π, i⟩
    dsimp only
    rw [ciSup_sigma (fun i k => τ.v (S ⟨π, i⟩ τ k)) fun _ _ => τ.v.nonneg _]
    exact iSup_congr fun i => e ⟨π, i⟩ τ

theorem IsSupOfAbsoluteValues.abelianProd (ha : AlgebraicClosureRules) {I : P → Type} {F : ∀ π, ValuedPoint (V π) → I π → ℝ} (hI : IsAdmissible8 I)
    (h : IsSupOfAbsoluteValues (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    IsSupOfAbsoluteValues V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨K, S, hS, e⟩ := h
  have hI' : IsAdmissible8 fun π => {i // i ∈ s π} := hI.subtype2 fun π i => i ∈ s π
  have hK' : IsAdmissible8 fun p : (Σ π, {i // i ∈ s π}) => K ⟨p.1, p.2.1⟩ :=
    hS.1.comp ((ShiftChainCondition.sigma2 .id').sigma_mk fun p => p.2.1)
  refine ⟨fun π => ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩, fun π τ g => ∏ i, S ⟨π, i.1⟩ τ (g i),
    ⟨fewOptimal_pi (K := fun p => K ⟨p.1, p.2.1⟩) hI' hK', ?_⟩, fun π τ => ?_⟩
  · refine ha.prod (V := fun q : (Σ π, ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩) => V q.1)
      (I := fun q => {i // i ∈ s q.1}) (S := fun q τ i => S ⟨q.1, i.1⟩ τ (q.2 i)) ⟨hI'.comp (ShiftChainCondition.sigma2 .id'), ?_⟩
    exact ha.pull hS.2 (ρ := fun r : (Σ q : (Σ π, ∀ i : {i // i ∈ s π}, K ⟨π, i.1⟩), {i // i ∈ s q.1}) =>
      (⟨⟨r.1.1, r.2.1⟩, r.1.2 r.2⟩ : Σ p, K p)) (shiftChain_of_size_le fun _ => le_rfl)
  · have := hI.1 π
    have := fun i => hS.1.1 ⟨π, i⟩
    dsimp only
    simp only [map_prod]
    rw [ciSup_pi_prod (fun (i : {i // i ∈ s π}) k => τ.v (S ⟨π, i.1⟩ τ k)) fun _ _ => τ.v.nonneg _]
    exact (Finset.prod_coe_sort (s π) (fun i => F π τ i)).symm.trans
      (Finset.prod_congr rfl fun i _ => e ⟨π, i.1⟩ τ)

theorem IsSupOfAbsoluteValues.cases (ha : AlgebraicClosureRules) {f : ∀ π, ValuedPoint (V π) → ℝ} (p : P → Prop)
    (h₁ : IsSupOfAbsoluteValues (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : IsSupOfAbsoluteValues (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : IsSupOfAbsoluteValues V f := by
  obtain ⟨K₁, S₁, hS₁, e₁⟩ := h₁
  obtain ⟨K₂, S₂, hS₂, e₂⟩ := h₂
  refine ⟨fun π => (Σ' h : p π, K₁ ⟨π, h⟩) ⊕ (Σ' h : ¬p π, K₂ ⟨π, h⟩),
    fun π τ => Sum.elim (fun x => S₁ ⟨π, x.1⟩ τ x.2) (fun x => S₂ ⟨π, x.1⟩ τ x.2),
    ⟨(fewOptimal_psigma p hS₁.1).sum2 (fewOptimal_psigma (fun π => ¬p π) hS₂.1), ?_⟩, fun π τ => ?_⟩
  · refine ha.elim (V := fun q : (Σ π, (Σ' h : p π, K₁ ⟨π, h⟩) ⊕ (Σ' h : ¬p π, K₂ ⟨π, h⟩)) => V q.1)
      (I := fun q => Σ' h : p q.1, K₁ ⟨q.1, h⟩) (J := fun q => Σ' h : ¬p q.1, K₂ ⟨q.1, h⟩)
      (f := fun q τ x => Sum.elim (fun x => S₁ ⟨q.1, x.1⟩ τ x.2) (fun x => S₂ ⟨q.1, x.1⟩ τ x.2) x)
      (fun q => q.2) ?_ ?_
    · intro P' _ ρ t i
      exact ha.pull hS₁.2 (ρ := fun π => (⟨⟨(ρ π).1, (i π).1⟩, (i π).2⟩ : Σ q, K₁ q)) (t.of_sz_le fun _ => le_rfl)
    · intro P' _ ρ t i
      exact ha.pull hS₂.2 (ρ := fun π => (⟨⟨(ρ π).1, (i π).1⟩, (i π).2⟩ : Σ q, K₂ q)) (t.of_sz_le fun _ => le_rfl)
  · have := fun h => hS₁.1.1 ⟨π, h⟩
    have := fun h => hS₂.1.1 ⟨π, h⟩
    have hx : ∀ x, τ.v (Sum.elim (fun x => S₁ ⟨π, x.1⟩ τ x.2) (fun x => S₂ ⟨π, x.1⟩ τ x.2) x) =
        Sum.elim (fun x : (Σ' h : p π, K₁ ⟨π, h⟩) => τ.v (S₁ ⟨π, x.1⟩ τ x.2))
          (fun x : (Σ' h : ¬p π, K₂ ⟨π, h⟩) => τ.v (S₂ ⟨π, x.1⟩ τ x.2)) x := fun x => by cases x <;> rfl
    rw [iSup_congr hx, ciSup_sum_elim _ _ (fun _ => τ.v.nonneg _) fun _ => τ.v.nonneg _]
    by_cases hp : p π
    · rw [ciSup_psigma_pos (fun h k => τ.v (S₁ ⟨π, h⟩ τ k)) (fun _ _ => τ.v.nonneg _) hp,
        ciSup_psigma_neg (fun h k => τ.v (S₂ ⟨π, h⟩ τ k)) (fun h => h hp),
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _)]
      exact e₁ ⟨π, hp⟩ τ
    · rw [ciSup_psigma_neg (fun h k => τ.v (S₁ ⟨π, h⟩ τ k)) hp,
        ciSup_psigma_pos (fun h k => τ.v (S₂ ⟨π, h⟩ τ k)) (fun _ _ => τ.v.nonneg _) hp,
        max_eq_right (Real.iSup_nonneg fun _ => τ.v.nonneg _)]
      exact e₂ ⟨π, hp⟩ τ

end SupRatioClosure
end ArithmeticCore.Vojta
