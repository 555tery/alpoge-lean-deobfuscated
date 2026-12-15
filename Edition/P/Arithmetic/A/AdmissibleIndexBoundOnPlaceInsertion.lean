/- Reading edition
Uses finite place integrality criteria and matrix multiplication estimates to bound the
product of subgroup indices when inserting another finite place.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix

namespace IndexProductBoundOnInsert

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_sum_le_one {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem mulVec_entry_le_one {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine finite_place_sum_le_one v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)

theorem finite_place_le_one_of_is_integral12 (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y

theorem is_integral_of_finite_places_le_one3 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have hWitness := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hWitness
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast hWitness)
  exact RingOfIntegers.isIntegral_coe y

end IndexProductBoundOnInsert

open scoped Classical in
open IndexProductBoundOnInsert in
theorem index_product_bound_on_insert : IndexProductBoundOnInsert := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ restrictedAdmissibleVectors M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ restrictedAdmissibleVectors M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ restrictedAdmissibleVectors M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have hTNeW : ∀ v ∈ T, v ≠ w := fun v hWitness h => hw (h ▸ hWitness)
  have hPhiW := hΦ w (Finset.mem_insert_self w T)
  have hPhiT : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v hWitness =>
    hΦ v (Finset.mem_insert_of_mem hWitness)
  have hint : ∀ a ∈ integralVectorSubgroup F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    finite_place_le_one_of_is_integral12 v (ha k)
  have hA₁ : integralVectorSubgroup F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v hWitness l => mulVec_entry_le_one v _ a (hPhiT v hWitness) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : integralVectorSubgroup F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v hWitness l => by
      rw [Finset.mem_singleton.1 hWitness]
      exact mulVec_entry_le_one w _ a hPhiW (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨hIn2, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v hWitness l => ?_, fun v hWitness k => hout v (fun h => hWitness
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 hWitness with rfl | hWitness
    · exact mulVec_entry_le_one v _ a hPhiW (hout v hw) l
    · exact hIn2 v hWitness l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨hIn2, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v hWitness l => ?_, fun v hWitness k => hout v (fun h => hWitness
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 hWitness with rfl | hWitness
    · exact hIn2 v (Finset.mem_singleton_self v) l
    · exact mulVec_entry_le_one v _ a (hPhiT v hWitness)
        (hout v fun h => hTNeW v hWitness (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = integralVectorSubgroup F n := by
    refine le_antisymm (fun a ha k => is_integral_of_finite_places_le_one3 fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, hMemTwo⟩ := (m₂ a).1 ha.1
    obtain ⟨-, hMemOne⟩ := (m₁ a).1 ha.2
    by_cases hWitness : v ∈ T
    · exact hMemTwo v (fun h => hTNeW v hWitness (Finset.mem_singleton.1 h)) k
    · exact hMemOne v hWitness k
  change (integralVectorSubgroup F n).relIndex G₁ * (integralVectorSubgroup F n).relIndex G₂ ≤
    (integralVectorSubgroup F n).relIndex G₃
  have e₁ : (integralVectorSubgroup F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (integralVectorSubgroup F n).relIndex G₁ * (integralVectorSubgroup F n).relIndex G₂
      = (integralVectorSubgroup F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (integralVectorSubgroup F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin

end ArithmeticCore.FixedDegree2
