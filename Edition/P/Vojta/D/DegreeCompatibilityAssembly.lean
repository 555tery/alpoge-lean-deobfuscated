/- Reading edition
Shows the degree compatibility statement by pulling a defining polynomial with nonnegative
graded data from the curve hypothesis and matching its degree with the coordinate pole
degrees.
-/

import P.Vojta.B.BoundedRationalFunctionRepresentation
import P.Vojta.B.BoxPolynomialEvaluationBounds

namespace ArithmeticCore.Vojta
open ValuedFunctionFields IntermediateField BoundedRationalRepresentation

theorem degree_compatible_holds : DegreeCompatibleStatement := by
  intro L hP hPD _ C n hC
  have hPl := hP ℂ C.K
  obtain ⟨G, hG, hG2, hGNonneg⟩ := hC
  obtain ⟨hz, -, ⟨j, hj⟩⟩ := hPD ℂ C.K C.z G n C.top hG hG2 hGNonneg
  refine ⟨fun D y => ?_, fun f D hD => ?_⟩
  · unfold PlaneCurveField.rationalEval
    rw [div_eq_mul_inv]
    have h1 := hPl.mul (MvPolynomial.aeval C.z (coordinateForm D fun m => y (true, m)))
      (MvPolynomial.aeval C.z (coordinateForm D fun m => y (false, m)))⁻¹
    rw [hPl.inv] at h1
    have h2 := pole_degree_aeval_le L hP C.z n hz D (fun m => y (true, m))
    have h3 := pole_degree_aeval_le L hP C.z n hz D (fun m => y (false, m))
    have : 4 * D * n = 2 * D * n + 2 * D * n := by ring
    omega
  · have hr : Set.range C.z = {C.z 0, C.z 1} := by
      ext a; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    have hAdjoinPair : adjoin ℂ ({C.z 0, C.z 1} : Set C.K) = ⊤ := hr ▸ C.top
    have hAdjoinPairSwap : adjoin ℂ ({C.z 1, C.z 0} : Set C.K) = ⊤ := by
      rw [Set.pair_comm]; exact hAdjoinPair
    have hNormComparison : n + 1 ≤ D := by nlinarith
    fin_cases j
    · replace hj : ∀ c : ℂ, C.z 0 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 0⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 0
      obtain ⟨c, c', -, hfeq⟩ := exists_bounded_monomial_sum_ratio L hP hj hAdjoinPair n hN (hz 1) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K),
          ((p.1 : ℕ), (p.2 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨p.1.2, by have := p.2.2; omega⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K) =>
          ((p.1 : ℕ), (p.2 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      obtain ⟨sub_mem_comm, hyAux3⟩ := exists_coefficients_of_injective_box C.z D _ c _ hinj hR _ (fun p => rfl)
      obtain ⟨hDegreeStep2, hyStep⟩ := exists_coefficients_of_injective_box C.z D _ c' _ hinj hR _ (fun p => rfl)
      refine ⟨fun b => cond b.1 (sub_mem_comm b.2) (hDegreeStep2 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (coordinateForm D sub_mem_comm) / MvPolynomial.aeval C.z (coordinateForm D hDegreeStep2)
      rw [hyAux3, hyStep]; exact hfeq
    · replace hj : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 1⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 1
      obtain ⟨c, c', -, hfeq⟩ := exists_bounded_monomial_sum_ratio L hP hj hAdjoinPairSwap n hN (hz 0) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K),
          ((p.2 : ℕ), (p.1 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨by have := p.2.2; omega, p.1.2⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K) =>
          ((p.2 : ℕ), (p.1 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.2) (Fin.ext h.1)
      obtain ⟨sub_mem_comm, hyAux3⟩ := exists_coefficients_of_injective_box C.z D _ c _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      obtain ⟨hDegreeStep2, hyStep⟩ := exists_coefficients_of_injective_box C.z D _ c' _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      refine ⟨fun b => cond b.1 (sub_mem_comm b.2) (hDegreeStep2 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (coordinateForm D sub_mem_comm) / MvPolynomial.aeval C.z (coordinateForm D hDegreeStep2)
      rw [hyAux3, hyStep]; exact hfeq

end ArithmeticCore.Vojta
