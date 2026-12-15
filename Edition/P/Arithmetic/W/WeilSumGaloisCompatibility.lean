/- Reading edition
Establishes that subgroup-filtered sums attached to a finite Weil representation of
SL2(ZMod p) have values compatible with the Galois action, using translation invariance of
sums over a subgroup and primitive roots of unity.
-/

module
public import P.Arithmetic.F.FiniteThetaSumsAndCyclotomicDescent
public import P.Arithmetic.C.CartanNormalizerSumGaloisDescent

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults Matrix
open scoped MatrixGroups Classical

namespace SubgroupSumCyclotomicDescent

variable {p : ℕ} [Fact p.Prime]

theorem sum_normalizer_mul_right {M : Type*} [AddCommMonoid M] {H : Subgroup SL(2, ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ H) (h : SL(2, ZMod p) → M) :
    ∑ n ∈ Finset.univ.filter (· ∈ H), h (n * g) = ∑ n ∈ Finset.univ.filter (· ∈ H), h n :=
  Finset.sum_nbij' (fun n => n * g) (fun n => n * g⁻¹)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn hg)
    (fun _ hn => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
                    exact H.mul_mem hn (H.inv_mem hg))
    (fun n _ => by simp [mul_assoc]) (fun n _ => by simp [mul_assoc]) (fun _ _ => rfl)

end SubgroupSumCyclotomicDescent

open NormalizerSumGaloisDescent SubgroupSumCyclotomicDescent in
theorem weil_sum_galois_compatible : ArithmeticCore.ExtendedVars.RationalPlaces.SubgroupSumCyclotomicDescent := by
  intro F _ _ p _ ρ H ι f ζ hW hζ hσ
  have hprim : IsPrimitiveRoot ζ p := isPrimitiveRoot_of_map_stdAddChar ι ζ hζ
  set K := IntermediateField.adjoin F {ζ} with hKDef
  choose c hCastC hc using exists_weil_entry_preimage_in_adjoin (F := F) ι ζ hζ ρ hW
  let Z : ((Fin 3 → ZMod p) → AlgebraicClosure F) → (Fin 3 → ZMod p) → AlgebraicClosure F :=
    fun h x => ∑ m ∈ Finset.univ.filter (· ∈ H), ∑ y, (∏ i, c m (x i) (y i)) * h y
  have hDataZ : ∀ h x, ι (Z h x) =
      ∑ m ∈ Finset.univ.filter (· ∈ H), tensorAction ρ m (fun y => ι (h y)) x := by
    intro h x
    simp only [Z, tensorAction, map_sum, map_mul, map_prod, hc]
  have hfix : ∀ σ ∈ K.fixingSubgroup, ∀ x, σ (Z f x) = Z f x := by
    intro σ hSigmaBase x
    have hSigma4 : ∀ a ∈ K, σ a = a := fun a ha =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hSigmaBase a ha
    obtain ⟨g, hGH2, hfg⟩ := hσ σ (hSigma4 ζ (IntermediateField.mem_adjoin_simple_self F ζ))
    have hSigmaZ : σ (Z f x) = Z (fun y => σ (f y)) x := by
      simp only [Z, map_sum, map_mul, map_prod]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact Finset.prod_congr rfl fun i _ => hSigma4 _ (hCastC _ _ _)
    apply ι.injective
    rw [hSigmaZ, hDataZ, hDataZ]
    simp_rw [hfg]
    rw [show (fun y => tensorAction ρ g (fun y => ι (f y)) y) = tensorAction ρ g (fun y => ι (f y)) from rfl]
    simp_rw [tensor_action_comp2]
    exact sum_normalizer_mul_right hGH2 (fun m => tensorAction ρ m (fun y => ι (f y)) x)
  have hmem : ∀ x, Z f x ∈ K := by
    intro x
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ' => hfix σ hσ' x
  have : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨K, inferInstance, NumberField.of_module_finite F K, inferInstance,
    ι.comp (algebraMap K (AlgebraicClosure F)), fun x => ⟨Z f x, hmem x⟩,
    hprim.intermediateField_adjoin_isCyclotomicExtension F, fun a => rfl, fun x => ?_⟩
  show ι (Z f x) = _
  rw [hDataZ]
  simp only [sumTensorActions, Finset.sum_apply]

end ArithmeticCore.ExtendedVars.RationalPlaces
