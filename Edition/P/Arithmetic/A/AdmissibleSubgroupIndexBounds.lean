/- Reading edition
Uses finite place integrality and a common denominator to prove inclusions between
admissible subgroups and finite index of the integral coordinate subgroup.
-/

import P.Arithmetic.L.LatticeMinimaAndCovolumeReductions
import P.Arithmetic.U.UniformDenominatorsForAdmissibleVectors

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix LocalLatticeDenominatorBound

namespace AdmissibleSubgroupIndexProperties

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

omit [Fintype ι] in
theorem mulVec_entry_le_one (w : FinitePlace F) (A : Matrix ι (Fin n) F) (a : Fin n → F)
    (hA : ∀ l k, w (A l k) ≤ 1) (ha : ∀ k, w (a k) ≤ 1) (l : ι) : w ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine finite_place_sum_le_one w _ _ fun k _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA l k) (ha k) (apply_nonneg w _) zero_le_one

theorem finite_place_mul_entry_le_one_of_single_mem {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (h : ∀ k, Pi.single k 1 ∈ integralLattice2 M Φ) (w : FinitePlace F) (l : ι) (k : Fin n) :
    w ((Φ w * M) l k) ≤ 1 := by
  have hk : ∀ (w : FinitePlace F) l, w (((Φ w * M) *ᵥ Pi.single k 1) l) ≤ 1 := h k
  simpa [Matrix.mulVec_single_one] using hk w l

def integerOfIntegral (x : F) (hx : IsIntegral ℤ x) : 𝓞 F := ⟨x, (mem_integralClosure_iff ℤ F).2 hx⟩

omit [NumberField F] in
@[simp] theorem coe_integerOfIntegral (x : F) (hx : IsIntegral ℤ x) : (integerOfIntegral x hx : F) = x := rfl

theorem relative_index_ne_zero_of_le (G : AddSubgroup (Fin n → F)) (N : ℕ) (hN : 0 < N)
    (hG : ∀ a ∈ G, ∀ k, IsIntegral ℤ ((N : F) * a k)) :
    ((integralVectorSubgroup F n).addSubgroupOf G).index ≠ 0 := by
  let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN.ne'
  have : Finite (𝓞 F ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let f : G →+ (Fin n → 𝓞 F ⧸ I) :=
    { toFun := fun a k => Ideal.Quotient.mk I (integerOfIntegral ((N : F) * a.1 k) (hG a.1 a.2 k))
      map_zero' := by
        funext k
        simp only [AddSubgroup.coe_zero, Pi.zero_apply, mul_zero]
        exact (Ideal.Quotient.mk I).map_zero
      map_add' := fun a b => by
        funext k
        refine (congrArg (Ideal.Quotient.mk I) ?_).trans (map_add _ _ _)
        exact RingOfIntegers.ext (by simp [mul_add]) }
  have hKerLe : f.ker ≤ (integralVectorSubgroup F n).addSubgroupOf G := by
    intro a ha
    rw [AddSubgroup.mem_addSubgroupOf]
    intro k
    have hk := congr_fun ((AddMonoidHom.mem_ker).1 ha) k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hk)
    have hc' : ((integerOfIntegral _ (hG a.1 a.2 k) : 𝓞 F) : F) = (((N : 𝓞 F) * c : 𝓞 F) : F) :=
      congrArg _ hc
    rw [coe_integerOfIntegral] at hc'
    push_cast at hc'
    have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_left_cancel₀ hN' hc']
    exact RingOfIntegers.isIntegral_coe c
  have hf : f.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  exact ne_zero_of_dvd_ne_zero hf (AddSubgroup.index_dvd_of_le hKerLe)

end AdmissibleSubgroupIndexProperties

open AdmissibleSubgroupIndexProperties in
theorem admissible_subgroup_index_properties : AdmissibleSubgroupIndexProperties := by
  intro F ι _ _ _ _ n M Φ S T G G' hst hunit hG hG'
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have ha' : ∀ k, IsIntegral ℤ (a k) := ha
    rw [← SetLike.mem_coe, hG']
    refine ⟨fun w _ l => mulVec_entry_le_one w _ a (finite_place_mul_entry_le_one_of_single_mem hunit w) ?_ l,
      fun w _ k => finite_place_le_one_of_is_integral12 w (ha' k)⟩
    exact fun k => finite_place_le_one_of_is_integral12 w (ha' k)
  · rw [← SetLike.mem_coe, hG'] at ha
    rw [← SetLike.mem_coe, hG]
    intro w l
    by_cases hw : w ∈ T
    · exact ha.1 w hw l
    · exact mulVec_entry_le_one w _ a (finite_place_mul_entry_le_one_of_single_mem hunit w) (ha.2 w hw) l
  · obtain ⟨N, hN, hden⟩ := local_lattice_denominator_bound F ι n M Φ S hst
    refine relative_index_ne_zero_of_le G N hN fun a ha k => hden a ?_ k
    rw [← hG]
    exact ha

end ArithmeticCore.FixedDegree2
