/- Reading edition
Combines norm axioms, gauge estimates and transferred local data to bound the covolume of
the twisted pair norm, assembling earlier matrix and height estimates.
-/

import P.Arithmetic.C.CoordinateGaugeEstimates

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module IntermediateField CoordinateGauges
open scoped NNReal

theorem pair_volume_bound_via_local_data : SignedSumReduction := by
  intro hA hG hCBound hCut hGaloisCompat hLoc transfer_local_data L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT hH
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB (V × V') (Fin r → Ω) (Fin r → Ω)
  obtain ⟨hIndep2, -⟩ := hGaloisCompat L Ω t hB N σ V V' r j ν ν' e hT
  have hLoc21 := hLoc L Ω t hB N σ V V' r j ν ν' e hT
  have hGAux7 := transfer_local_data L Ω t hB N σ V V' r j ν ν' e hT
  obtain ⟨C, hC⟩ := exists_linear_coordinate_retraction hT.ind
  obtain ⟨C', hCPrimeNonneg⟩ := exists_linear_coordinate_retraction hIndep2
  have hC' : ∀ a : Fin r → Ω, C' (∑ i, a i • j (e i)) = a := hCPrimeNonneg
  set f : V × V' →ₗ[Ω] (Fin r → Ω) := C ∘ₗ LinearMap.fst Ω V V' - C' ∘ₗ LinearMap.snd Ω V V' with hf
  have hfEq2 : ∀ p, f p = C p.1 - C' p.2 := fun p => rfl
  have hMemE2 : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ Submodule.span Ω (Set.range e) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hMemIff2 : ∀ a : Fin r → Ω, ∑ i, a i • j (e i) ∈ Submodule.span Ω (Set.range (j ∘ e)) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hSumMem11 : ∀ a : Fin r → Ω,
      ∑ i, a i • (e i, j (e i)) ∈ Submodule.span Ω (Set.range fun i => (e i, j (e i))) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hKernelSpec : both Ω j e ⊓ LinearMap.ker f = Submodule.span Ω (Set.range fun i => (e i, j (e i))) := by
    apply le_antisymm
    · rintro p ⟨hp, hk⟩
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hp
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
      obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
      simp only [Function.comp_apply] at ha'
      have hk' : f p = 0 := LinearMap.mem_ker.mp hk
      rw [hfEq2, ← ha, ← ha', hC, hC', sub_eq_zero] at hk'
      have hp' : p = ∑ i, a i • (e i, j (e i)) := by
        rw [sum_smul_prod]
        exact Prod.ext ha.symm (by rw [hk', ha'])
      rw [hp']
      exact hSumMem11 a
    · intro p hp
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
      rw [sum_smul_prod]
      refine Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨hMemE2 a, hMemIff2 a⟩, LinearMap.mem_ker.mpr ?_⟩
      rw [hfEq2, hC, hC', sub_self]
  have hDBound6 : Submodule.span Ω (Set.range fun i => (e i, j (e i))) ≤ both Ω j e := hKernelSpec ▸ inf_le_left
  refine ⟨?_, ?_⟩
  · have hsurj : (both Ω j e).map f = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine Submodule.mem_map.mpr ⟨(∑ i, y i • e i, 0),
        Submodule.mem_prod.mpr ⟨hMemE2 y, Submodule.zero_mem _⟩, ?_⟩
      rw [hfEq2, hC, map_zero, sub_zero]
    have hScale6 : (fun b => size2 (twistRadius N σ b)) = symmetricScale N σ := funext fun b => negLog_twistRadius b
    have hle := hD.map_le (pairTensorNorm N σ j ν ν' e) (fun b x => supValuation2 b.1 x) f (both Ω j e)
      (fun b => twistRadius N σ b) hGAux7.1 (by rw [hsurj]; exact admissible_sup_valuation_top)
      (fun b => twistRadius_pos b) (by rw [hScale6]; exact (hCBound L Ω t hB N).1 σ hT.move_agreeOn)
      (fun b v hWitness => matrixHeight_coord_diff_le hM hG hT hH hC hC' b (hLoc21 b).1 v hWitness)
    rw [hsurj, avgLogCovolume_matrixHeight hA hB, finrank_top, Module.finrank_fin_fun, hKernelSpec, hScale6, hGAux7.2.1] at hle
    linarith
  · intro W' hW'
    have hFrame : W' ≤ both Ω j e := hW'.trans hDBound6
    have hEstimate := (hCut L Ω t hB (V × V') (pairTensorNorm N σ j ν ν' e) W' (hD.sub _ _ _ hGAux7.1 hFrame)).2.2.1 0 ?_
    · simpa using hEstimate
    intro v hWitness hNonzero
    have hvb := hFrame hWitness
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hW' hWitness)
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra hc
      apply hNonzero
      simp [not_exists] at hc
      simp [hc]
    have hSAux := (hD.line (pairTensorNorm N σ j ν ν' e) (both Ω j e) _ hGAux7.1 hvb hNonzero).1
    have hProdBound := hM.product (a k) hk
    refine (hM.linear2.mono hM.both hSAux hProdBound.1 fun b => ?_).trans_eq hProdBound.2
    refine neg_log_le_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hk)) ?_
    calc b.1 (a k) ≤ ν b (∑ l, a l • e l) := hH b a k
      _ = ν b (∑ i, a i • (e i, j (e i))).1 := by rw [sum_smul_prod]
      _ ≤ ν b (∑ i, a i • (e i, j (e i))).1 ⊔ ν' b (∑ i, a i • (e i, j (e i))).2 := le_sup_left
      _ ≤ pairTensorNorm N σ j ν ν' e b (∑ i, a i • (e i, j (e i))) := ((hLoc21 b).2.2.2 _ hvb).1

end ArithmeticCore.ValuedFunctionFields.Pair
