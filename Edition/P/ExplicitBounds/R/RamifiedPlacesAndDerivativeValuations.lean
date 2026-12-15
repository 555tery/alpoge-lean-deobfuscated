/- Reading edition
Establishes linearity of the iterated differential operator, local derivative valuation
estimates, integrality of the model generator, and a bound of 2δ⁴ on ramified finite
places.
-/

import P.ExplicitBounds.F.FunctionFieldModelReductionStatements
import P.AdditionalResults.F.FunctionFieldPlacesAndResidues

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

section Constants
variable {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

private lemma valuation_algebraMap_le_one (v : FunctionFieldPlace Ω) (a : AlgNumbers) : v.1 (algebraMap AlgNumbers Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (v.2.2 a h).le

private lemma place_nat_cast_eq_one (v : FunctionFieldPlace Ω) {n : ℕ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap AlgNumbers Ω)]
  exact v.2.2 _ (Nat.cast_ne_zero.2 hn)

private lemma place_int_cast_eq_one (v : FunctionFieldPlace Ω) {n : ℤ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_intCast (algebraMap AlgNumbers Ω)]
  exact v.2.2 _ (Int.cast_ne_zero.2 hn)

private lemma valuation_of_scaled_product {v : FunctionFieldPlace Ω} {e : ℕ} {j : ℤ} {s g : Ω} (he : e ≠ 0)
    (hs : v.1 s = exp (-e : ℤ)) (h : v.1 (e * s * g) = exp (-j)) : v.1 g = exp (e - j) := by
  rw [map_mul, map_mul, place_nat_cast_eq_one v he, one_mul, hs] at h
  calc v.1 g = exp (e : ℤ) * (exp (-e : ℤ) * v.1 g) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ = exp (e - j) := by rw [h, ← exp_add, sub_eq_add_neg]

end Constants

private lemma foldl_add_of_add {α β : Type} [Add α] (f : α → β → α)
    (hf : ∀ u u' p, f (u + u') p = f u p + f u' p)
    (l : List β) (w w' : α) : l.foldl f (w + w') = l.foldl f w + l.foldl f w' := by
  induction l generalizing w w' with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

private lemma foldl_smul_of_smul {α β γ : Type} [SMul γ α] (f : α → β → α) (a : γ)
    (hf : ∀ u p, f (a • u) p = a • f u p) (l : List β) (w : α) :
    l.foldl f (a • w) = a • l.foldl f w := by
  induction l generalizing w with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

namespace DifferentialFunctionFieldChart
variable {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω)

def finiteRamifiedPlaces : Set (FunctionFieldPlace Ω) := {v | ∃ b e, C.Over v b e ∧ 2 ≤ e}

theorem iterated_operator_add (ρ : Ω) (N M : ℕ) (w w' : Ω) :
    C.iteratedWeightedDerivative ρ N M (w + w') = C.iteratedWeightedDerivative ρ N M w + C.iteratedWeightedDerivative ρ N M w' := by
  refine foldl_add_of_add _ (fun u u' p => ?_) _ w w'
  rw [map_add]
  ring

theorem iterated_operator_smul (ρ : Ω) (N M : ℕ) (a : AlgNumbers) (w : Ω) :
    C.iteratedWeightedDerivative ρ N M (a • w) = a • C.iteratedWeightedDerivative ρ N M w := by
  refine foldl_smul_of_smul _ a (fun u p => ?_) _ w
  rw [C.d.map_smul]
  simp only [Algebra.smul_def]
  ring

theorem place_le_one_of_integral_over_adjoin {v : FunctionFieldPlace Ω} (hWitness : v.1 C.t ≤ 1) {f : Ω}
    (hf : IsIntegral (Algebra.adjoin AlgNumbers {C.t}) f) : v.1 f ≤ 1 := by
  have hA : ∀ x ∈ Algebra.adjoin AlgNumbers {C.t}, v.1 x ≤ 1 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => rw [Set.mem_singleton_iff.1 h]; exact hWitness
    | algebraMap r => exact valuation_algebraMap_le_one v r
    | add x y _ _ hx hy => exact v.1.map_add_le hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  let φ : Algebra.adjoin AlgNumbers {C.t} →+* v.1.integer :=
    { toFun := fun x => ⟨x, hA x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (Valuation.integer.integers v.1).mem_of_integral (hf.map_of_comp_eq φ (RingHom.id Ω) rfl)

theorem derivative_valuation_le_of_integral (hChar3 : localDerivativeEstimate) {v : FunctionFieldPlace Ω} {b : AlgNumbers} {e : ℕ}
    (hWitness : C.Over v b e) {f : Ω} (hf : v.1 f ≤ 1) : v.1 (C.d f) ≤ exp (e - 1 : ℤ) := by
  have : coordinateData.V.hasGraphSizeBound AlgNumbers Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  obtain ⟨a, ha⟩ := coordinateData.V.exists_residue_representative (k := AlgNumbers) (F := Ω) v hf
  have hDerivSubConst : C.d (f - algebraMap AlgNumbers Ω a) = C.d f := by rw [map_sub, C.d.map_algebraMap, sub_zero]
  rcases eq_or_ne (f - algebraMap AlgNumbers Ω a) 0 with h0 | h0
  · rw [← hDerivSubConst, h0, map_zero, map_zero]
    exact zero_le
  obtain ⟨j, hj⟩ : ∃ j : ℤ, v.1 (f - algebraMap AlgNumbers Ω a) = exp (-j) :=
    ⟨-log (v.1 (f - algebraMap AlgNumbers Ω a)), by rw [neg_neg, exp_log ((_root_.map_ne_zero _).2 h0)]⟩
  have hj1 : 1 ≤ j := by
    have h := ha
    rw [hj, ← exp_zero, exp_lt_exp] at h
    omega
  have hValEq15 : v.1 ((j : Ω) * (f - algebraMap AlgNumbers Ω a)) = v.1 (f - algebraMap AlgNumbers Ω a) := by
    rw [map_mul, place_int_cast_eq_one v (by omega), one_mul]
  have h2 : v.1 (e * (C.t - algebraMap AlgNumbers Ω b) * C.d (f - algebraMap AlgNumbers Ω a)) = exp (-j) := by
    rw [← hj, ← hValEq15]
    apply Valuation.map_eq_of_sub_lt
    rw [hValEq15]
    exact hChar3 Ω C v b e j _ hWitness hj
  rw [hDerivSubConst] at h2
  rw [valuation_of_scaled_product hWitness.1.ne' hWitness.2 h2, exp_le_exp]
  omega

theorem derivative_valuation_of_uniformizer (hChar3 : localDerivativeEstimate) {v : FunctionFieldPlace Ω} {b : AlgNumbers} {e : ℕ}
    (hWitness : C.Over v b e) {f : Ω} (hf : v.1 f = exp (-1 : ℤ)) :
    v.1 (C.d f) = exp (e - 1 : ℤ) := by
  have hValEq15 : v.1 (((1 : ℤ) : Ω) * f) = v.1 f := by rw [Int.cast_one, one_mul]
  have h2 : v.1 (e * (C.t - algebraMap AlgNumbers Ω b) * C.d f) = exp (-1 : ℤ) := by
    rw [← hf, ← hValEq15]
    apply Valuation.map_eq_of_sub_lt
    rw [hValEq15]
    exact hChar3 Ω C v b e 1 f hWitness hf
  exact valuation_of_scaled_product hWitness.1.ne' hWitness.2 h2
end DifferentialFunctionFieldChart

theorem valuation_drop_scalars_subsingleton {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (v : FunctionFieldPlace Ω)
    (x z : Ω) (k : ℤ) (hx : v.1 x = exp k) : {c : AlgNumbers | v.1 (x + c • z) < exp k}.Subsingleton := by
  intro c₁ h₁ c₂ h₂
  have h₁' : v.1 (x + c₁ • z) < exp k := h₁
  have h₂' : v.1 (x + c₂ • z) < exp k := h₂
  by_contra hNonzero
  have hz : v.1 z < exp k := by
    have h := Valuation.map_sub_lt v.1 h₁' h₂'
    rwa [add_sub_add_left_eq_sub, ← sub_smul, Algebra.smul_def, map_mul,
      v.2.2 _ (sub_ne_zero.2 hNonzero), one_mul] at h
  have hc : v.1 (c₁ • z) < exp k := by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (valuation_algebraMap_le_one v c₁)).trans_lt hz
  have h := Valuation.map_sub_lt v.1 h₁' hc
  rw [add_sub_cancel_right, hx] at h
  exact lt_irrefl _ h

section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : BoundedMonicModel K δ Λ) (i : K →+* AlgNumbers)
  {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (C : DifferentialFunctionFieldChart Ω) (y : Ω)

theorem BoundedMonicModel.generator_is_integral (hg : M.PresentsFunctionField i C y) :
    IsIntegral (Algebra.adjoin AlgNumbers {C.t}) y := by
  let φ : 𝓞 K →+* Algebra.adjoin AlgNumbers {C.t} :=
    (algebraMap AlgNumbers (Algebra.adjoin AlgNumbers {C.t})).comp (i.comp (algebraMap (𝓞 K) K))
  let ψ : (𝓞 K)[X] →+* Algebra.adjoin AlgNumbers {C.t} :=
    eval₂RingHom φ ⟨C.t, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hψ : (algebraMap (Algebra.adjoin AlgNumbers {C.t}) Ω).comp ψ =
      eval₂RingHom (((algebraMap AlgNumbers Ω).comp i).comp (algebraMap (𝓞 K) K)) C.t :=
    Polynomial.ringHom_ext (fun a => by simp [ψ, φ]) (by simp [ψ])
  refine ⟨M.g.map ψ, M.monic.map ψ, ?_⟩
  rw [eval₂_map, hψ]
  exact hg.1

theorem BoundedMonicModel.model_extension_degree_bounds (hg : M.PresentsFunctionField i C y) : 1 ≤ C.coveringDegree ∧
    C.coveringDegree ≤ δ := by
  obtain ⟨h0, -, hd⟩ := hg
  refine ⟨?_, hd ▸ M.degree⟩
  rw [hd, Nat.one_le_iff_ne_zero]
  intro h
  rw [eq_one_of_monic_natDegree_zero M.monic h] at h0
  simp [evalBivariate] at h0

theorem BoundedMonicModel.ramified_places_finite_and_card_le (hModel4 : finitePlaceAndIntegralityBounds) (hU :
    ramifiedPlaceUniformizerBound) (hg : M.PresentsFunctionField i C y) :
    C.finiteRamifiedPlaces.Finite ∧ C.finiteRamifiedPlaces.ncard ≤ 2 * δ ^ 4 := by
  classical
  have hφ : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp RingOfIntegers.coe_injective
  have hP : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 M.ne_zero
  set S := (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots.toFinset with hS4
  have hS : S.card ≤ 2 * δ ^ 3 := by
    have hΔ : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (M.sized.2.2.1.2 0).1
    calc S.card ≤ Multiset.card (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).natDegree := card_roots' _
      _ ≤ M.Δ.natDegree := natDegree_map_le
      _ ≤ 2 * δ ^ 3 := hΔ
  have hsub : C.finiteRamifiedPlaces ⊆ ⋃ b ∈ S, {v | ∃ e, C.Over v b e} := by
    rintro v ⟨b, e, hWitness, he⟩
    have hb := (hU K δ Λ M i Ω C y v b e hg hWitness he).1
    refine Set.mem_biUnion (x := b) ?_ ⟨e, hWitness⟩
    rw [hS4, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_map]
    simpa [evalBivariate] using hb
  have hFibreCardLe : ∀ b, {v | ∃ e, C.Over v b e}.encard ≤ δ := fun b =>
    ((hModel4 Ω C).2.2.1 b).trans (by exact_mod_cast (M.model_extension_degree_bounds i C y hg).2)
  have hExceptionalCardLe : C.finiteRamifiedPlaces.encard ≤ (2 * δ ^ 4 : ℕ) :=
    calc C.finiteRamifiedPlaces.encard ≤ (⋃ b ∈ S, {v | ∃ e, C.Over v b e}).encard := Set.encard_le_encard hsub
      _ ≤ ∑ b ∈ S, {v | ∃ e, C.Over v b e}.encard := S.set_encard_biUnion_le _
      _ ≤ ∑ _b ∈ S, (δ : ℕ∞) := Finset.sum_le_sum fun b _ => hFibreCardLe b
      _ = (S.card * δ : ℕ) := by simp
      _ ≤ (2 * δ ^ 4 : ℕ) := by
        have h : S.card * δ ≤ 2 * δ ^ 4 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
        exact_mod_cast h
  have hfin := Set.finite_of_encard_le_coe hExceptionalCardLe
  refine ⟨hfin, ?_⟩
  rw [← hfin.cast_ncard_eq] at hExceptionalCardLe
  exact_mod_cast hExceptionalCardLe
end

end ArithBounds.FunctionFieldReduction
