/- Reading edition
Splits a basis of a subspace into a kernel part and a complement mapping to a basis of the
image, proving orthonormality passes to the quotient norm and log volume is additive.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

namespace QuotientVolumeAdditivity

open Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {n m : ℕ}

omit [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] in
theorem map_fin_append {α : Type} (g : α → α) (x : Fin n → α) (a : Fin m → α) (i : Fin (n + m)) :
    g (Fin.append x a i) = Fin.append (fun i => g (x i)) (fun j => g (a j)) i := by
  induction i using Fin.addCases <;> simp

theorem sum_smul_append (x : Fin n → Ω) (a : Fin m → Ω) (k : Fin n → V) (c : Fin m → V) :
    ∑ i, Fin.append x a i • Fin.append k c i = ∑ i, x i • k i + ∑ j, a j • c j := by
  simp [Fin.sum_univ_add]

theorem mem_of_span_eq2 {k : Fin n → V} {S : Submodule Ω V} (hk : Submodule.span Ω (Set.range k) = S)
    (i : Fin n) : k i ∈ S :=
  hk ▸ Submodule.subset_span ⟨i, rfl⟩

theorem sup_valuation_append (b : Valuation Ω ℝ≥0) (x : Fin n → Ω) (a : Fin m → Ω) :
    (Finset.univ.sup fun i => b (Fin.append x a i)) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i => simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (x i)) (Finset.mem_univ i))
    | right j => simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.castAdd m i))
    · simpa using Finset.le_sup (f := fun i => b (Fin.append x a i)) (Finset.mem_univ (Fin.natAdd n j))

theorem sup_valuation_zero (b : Valuation Ω ℝ≥0) : (Finset.univ.sup fun i => b ((0 : Fin n → Ω) i)) = 0 :=
  le_antisymm (Finset.sup_le fun i _ => by simp) (by positivity)

theorem orthonormal_left_of_append2 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e₀ : Fin n → V} {e₁ : Fin m → V}
    (h : IsOrthonormal2 b ν (Fin.append e₀ e₁)) : IsOrthonormal2 b ν e₀ := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [sum_smul_append, sup_valuation_append, sup_valuation_zero] at h1
  simpa using h1

theorem exists_coeffs_of_map_eq {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (a : Fin m → Ω) {v : V} (hWitness : v ∈ W) (hf : f v = ∑ j, a j • f (c j)) :
    ∃ x : Fin n → Ω, v = ∑ i, Fin.append x a i • Fin.append k c i := by
  have hm : v - ∑ j, a j • c j ∈ Submodule.span Ω (Set.range k) := by
    rw [hk]
    refine Submodule.mem_inf.mpr ⟨W.sub_mem hWitness (W.sum_mem fun j _ => W.smul_mem _ (hc j)), ?_⟩
    simp [LinearMap.mem_ker, map_sub, map_sum, map_smul, hf]
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hm
  exact ⟨x, by rw [sum_smul_append, hx, sub_add_cancel]⟩

theorem quotientNorm_sum_eq_sInf (ν : V → ℝ≥0) {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W) (a : Fin m → Ω) :
    quotientNorm2 ν f W (∑ j, a j • f (c j)) =
      sInf (Set.range fun x : Fin n → Ω => ν (∑ i, Fin.append x a i • Fin.append k c i)) := by
  have hInW : ∀ i, k i ∈ W := fun i => (Submodule.mem_inf.mp (mem_of_span_eq2 hk i)).1
  have hKerZero3 : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (mem_of_span_eq2 hk i)).2
  unfold quotientNorm2
  congr 1
  ext s
  constructor
  · rintro ⟨v, hWitness, hfv, rfl⟩
    obtain ⟨x, rfl⟩ := exists_coeffs_of_map_eq hk hc a hWitness hfv
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ?_, ?_, rfl⟩
    · rw [sum_smul_append]
      exact W.add_mem (W.sum_mem fun i _ => W.smul_mem _ (hInW i)) (W.sum_mem fun j _ => W.smul_mem _ (hc j))
    · simp [sum_smul_append, map_add, map_sum, map_smul, hKerZero3]

theorem orthonormal_quotient_of_append {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : IsOrthonormal2 b ν (Fin.append k c)) : IsOrthonormal2 b (quotientNorm2 ν f W) fun j => f (c j) := by
  intro a
  show quotientNorm2 ν f W (∑ j, a j • f (c j)) = _
  rw [quotientNorm_sum_eq_sInf ν hk hc a]
  have h' : ∀ x : Fin n → Ω, ν (∑ i, Fin.append x a i • Fin.append k c i) =
      (Finset.univ.sup fun i => b (x i)) ⊔ Finset.univ.sup fun j => b (a j) := fun x => by
    rw [h, sup_valuation_append]
  simp_rw [h']
  apply IsLeast.csInf_eq
  refine ⟨⟨0, by dsimp only; rw [sup_valuation_zero]; exact max_eq_right (by positivity)⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact le_sup_right

theorem exists_ker_basis_and_image_basis_lifts (f : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    ∃ (n m : ℕ) (k : Fin n → V) (c : Fin m → V),
      Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f ∧ LinearIndependent Ω k ∧ (∀ j, c j ∈ W) ∧
        LinearIndependent Ω (fun j => f (c j)) ∧ Submodule.span Ω (Set.range fun j => f (c j)) = W.map f := by
  have : FiniteDimensional Ω (W ⊓ LinearMap.ker f : Submodule Ω V) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨hkBound5, hkBound6⟩ := linearIndependent_and_span_base (W ⊓ LinearMap.ker f)
  obtain ⟨hy1, hy2⟩ := linearIndependent_and_span_base (W.map f)
  choose c hCoeff4 hcf using fun j => Submodule.mem_map.mp (basis_vector_mem (W.map f) j)
  have he : (fun j => f (c j)) = base_proof (W.map f) := funext hcf
  exact ⟨_, _, base_proof (W ⊓ LinearMap.ker f), c, hkBound6, hkBound5, hCoeff4, he ▸ hy1, he ▸ hy2⟩

theorem linearIndependent_append_of_kernel {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hki : LinearIndependent Ω k)
    (hci : LinearIndependent Ω fun j => f (c j)) : LinearIndependent Ω (Fin.append k c) := by
  have hKerZero3 : ∀ i, f (k i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (mem_of_span_eq2 hk i)).2
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [← Fin.append_castAdd_natAdd (f := g), sum_smul_append] at hg
  have h1 : ∑ j, g (Fin.natAdd n j) • f (c j) = 0 := by
    simpa [map_sum, map_smul, hKerZero3] using congrArg f hg
  have h2 := Fintype.linearIndependent_iff.mp hci _ h1
  have h3 : ∑ i, g (Fin.castAdd m i) • k i = 0 := by simpa [h2] using hg
  have h4 := Fintype.linearIndependent_iff.mp hki _ h3
  induction i using Fin.addCases with
  | left i => exact h4 i
  | right j => exact h2 j

theorem span_append_eq_of_kernel {f : V →ₗ[Ω] V'} {W : Submodule Ω V} {k : Fin n → V} {c : Fin m → V}
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hs : Submodule.span Ω (Set.range fun j => f (c j)) = W.map f) :
    Submodule.span Ω (Set.range (Fin.append k c)) = W := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => simpa using (Submodule.mem_inf.mp (mem_of_span_eq2 hk i)).1
    | right j => simpa using hc j
  · intro v hWitness
    have hfv : f v ∈ Submodule.span Ω (Set.range fun j => f (c j)) := hs ▸ Submodule.mem_map_of_mem hWitness
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hfv
    obtain ⟨x, rfl⟩ := exists_coeffs_of_map_eq hk hc a hWitness ha.symm
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem det_ne_zero_of_linear_independent_sums {r : ℕ} {e : Fin r → V} (g : Matrix (Fin r) (Fin r) Ω)
    (h : LinearIndependent Ω fun i => ∑ j, g i j • e j) : g.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw
  funext i
  refine Fintype.linearIndependent_iff.mp h w ?_ i
  calc ∑ i, w i • ∑ j, g i j • e j = ∑ j, (Matrix.vecMul w g) j • e j := by
        simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [hw0]

theorem dim_volume_append_eq_add (hN : NormScalingInvarianceAll) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {f : V →ₗ[Ω] V'}
    {W : Submodule Ω V} {e₀ k : Fin n → V} {e₁ c : Fin m → V}
    (he₀ : Submodule.span Ω (Set.range e₀) = W ⊓ LinearMap.ker f)
    (he : Submodule.span Ω (Set.range (Fin.append e₀ e₁)) = W) (hBasis26 : IsOrthonormal2 b ν (Fin.append e₀ e₁))
    (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f) (hc : ∀ j, c j ∈ W)
    (hi : LinearIndependent Ω (Fin.append k c)) :
    size2 (determinantNorm Ω ν (Fin.append k c)) = size2 (determinantNorm Ω ν k) + size2 (determinantNorm Ω (quotientNorm2 ν f W) fun j => f (c j)) := by
  have he0 : ∀ i, f (e₀ i) = 0 := fun i => LinearMap.mem_ker.mp (Submodule.mem_inf.mp (mem_of_span_eq2 he₀ i)).2
  have he1 : ∀ j, e₁ j ∈ W := fun j => by simpa using mem_of_span_eq2 he (Fin.natAdd n j)
  choose g₁ hg₁ using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show k i ∈ Submodule.span Ω (Set.range e₀) from he₀ ▸ mem_of_span_eq2 hk i)
  choose g₂ hg₂ using fun j => (Submodule.mem_span_range_iff_exists_fun Ω).mp
    (show c j ∈ Submodule.span Ω (Set.range (Fin.append e₀ e₁)) from he ▸ hc j)
  let h : Matrix (Fin m) (Fin m) Ω := Matrix.of fun j l => g₂ j (Fin.natAdd n l)
  let G : Matrix (Fin (n + m)) (Fin (n + m)) Ω := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.of g₁) 0 (Matrix.of fun j l => g₂ j (Fin.castAdd m l)) h)
  have hG : Fin.append k c = fun i => ∑ l, G i l • Fin.append e₀ e₁ l := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [G, Fin.sum_univ_add, ← hg₁ i]
    | right j => simp [G, h, Fin.sum_univ_add, ← hg₂ j]
  have v1 : determinantNorm Ω ν k = b (Matrix.of g₁).det := by
    rw [← (hN Ω V V' b).change2 ν n e₀ (Matrix.of g₁) (orthonormal_left_of_append2 hBasis26)]
    congr 1
    funext i
    exact (hg₁ i).symm
  have v2 : determinantNorm Ω (quotientNorm2 ν f W) (fun j => f (c j)) = b h.det := by
    rw [← (hN Ω V' V' b).change2 (quotientNorm2 ν f W) m (fun j => f (e₁ j)) h (orthonormal_quotient_of_append he₀ he1 hBasis26)]
    congr 1
    funext j
    rw [← hg₂ j, map_sum, Fin.sum_univ_add]
    simp [h, map_smul, he0]
  have v3 : determinantNorm Ω ν (Fin.append k c) = b G.det := by
    rw [hG]
    exact (hN Ω V V' b).change2 ν (n + m) (Fin.append e₀ e₁) G hBasis26
  have hDetAux4 : G.det = (Matrix.of g₁).det * h.det := by
    simp only [G, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have hGNonneg : G.det ≠ 0 := det_ne_zero_of_linear_independent_sums G (hG ▸ hi)
  rw [hDetAux4] at hGNonneg
  rw [v1, v2, v3, hDetAux4, map_mul, neg_log_mul]
  · exact (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hGNonneg)
  · exact (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hGNonneg)

end Local

section UniformGrowthWitnessExistence

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {n m : ℕ}

theorem independentSections_quotient {N : FiniteIntermediateField L t} {ν : NormalizedPlace L t → V → ℝ≥0} {f : V →ₗ[Ω] V'} {W : Submodule Ω V}
    {k : Fin n → V} {c : Fin m → V} (hk : Submodule.span Ω (Set.range k) = W ⊓ LinearMap.ker f)
    (hc : ∀ j, c j ∈ W) (h : IsGaloisEquivariantNormFamily N ν (Fin.append k c)) :
    IsGaloisEquivariantNormFamily N (fun b => quotientNorm2 (ν b) f W) fun j => f (c j) := by
  intro γ b b' hMapEq a
  show quotientNorm2 (ν b') f W (∑ j, a j • f (c j)) = quotientNorm2 (ν b) f W (∑ j, γ (a j) • f (c j))
  rw [quotientNorm_sum_eq_sInf (ν b') hk hc a, quotientNorm_sum_eq_sInf (ν b) hk hc fun j => γ (a j)]
  congr 1
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ (x i), ?_⟩
    dsimp only
    rw [h γ b b' hMapEq (Fin.append x a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [map_fin_append (⇑γ) x a i])
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => γ.symm (x i), ?_⟩
    dsimp only
    rw [h γ b b' hMapEq (Fin.append _ a)]
    exact congrArg (ν b) (Finset.sum_congr rfl fun i _ => by rw [map_fin_append (⇑γ) (fun i => γ.symm (x i)) a i]; simp)

end UniformGrowthWitnessExistence

end QuotientVolumeAdditivity

open Module QuotientVolumeAdditivity

theorem degree_additivity_quotient : ImageDegreeStep := by
  intro hN hM hSub hTorsionProd _ L Ω _ _ _ t hB V V' V'' _ _ _ _ _ _ ν f W hW
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hW
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨n, m, k, c, hk, hki, hc, hfi, hFrameEstimate⟩ := exists_ker_basis_and_image_basis_lifts f W
  have hi := linearIndependent_append_of_kernel hk hki hfi
  have hs := span_append_eq_of_kernel hk hc hFrameEstimate
  have hW7 : HasGaloisOrthonormalBasis ν (Submodule.span Ω (Set.range (Fin.append k c))) := by rw [hs]; exact hW
  obtain ⟨hA1, hA2, ⟨N, hNLeReal⟩, hAFour⟩ := hTorsionProd L Ω t hB V V' V'' ν _ _ hW7 hi
  have hq : HasGaloisOrthonormalBasis (fun b => quotientNorm2 (ν b) f W) (W.map f) := by
    refine ⟨fun b => ((hN Ω V V' b.1).quotient2 (ν b) f W (hW.1 b)).1, N, m, fun j => f (c j), hFrameEstimate,
      independentSections_quotient hk hc hNLeReal, ?_⟩
    obtain ⟨a, ha, hp⟩ := hAFour
    exact ⟨a, ha, fun b hb => orthonormal_quotient_of_append hk hc (hp b hb)⟩
  refine ⟨hq, ?_⟩
  have hK : HasGaloisOrthonormalBasis ν (Submodule.span Ω (Set.range k)) := by
    rw [hk]; exact hSub L Ω t hB V V' V'' ν W _ hW inf_le_left
  have hq' : HasGaloisOrthonormalBasis (fun b => quotientNorm2 (ν b) f W) (Submodule.span Ω (Set.range fun j => f (c j))) := by
    rw [hFrameEstimate]; exact hq
  obtain ⟨hK1, hK2, -⟩ := hTorsionProd L Ω t hB V V' V'' ν n k hK hki
  obtain ⟨hQLower, hQBound, -⟩ := hTorsionProd L Ω t hB V' V' V' (fun b => quotientNorm2 (ν b) f W) m _ hq' hfi
  have hPoint4 : (fun b : NormalizedPlace L t => size2 (determinantNorm Ω (ν b) (Fin.append k c))) =
      (fun b => size2 (determinantNorm Ω (ν b) k)) + fun b => size2 (determinantNorm Ω (quotientNorm2 (ν b) f W) fun j => f (c j)) := by
    funext b
    obtain ⟨r, s, e₀, e₁, h₀, h₁, hBasis26⟩ := (hN Ω V V' b.1).sub (ν b) W (W ⊓ LinearMap.ker f) (hW.1 b) inf_le_left
    have hr1 := HasOrthogonalBasis.finrank_eq_of_span_eq (orthonormal_left_of_append2 hBasis26) h₀
    have hR5 : finrank Ω ↥(W ⊓ LinearMap.ker f) = n := by
      rw [← hk, finrank_span_eq_card hki, Fintype.card_fin]
    have hs1 := HasOrthogonalBasis.finrank_eq_of_span_eq hBasis26 h₁
    have hSqrtLe4 : finrank Ω W = n + m := by
      rw [← hs, finrank_span_eq_card hi, Fintype.card_fin]
    have hrn : r = n := by omega
    have hOff2 : s = m := by omega
    subst hrn hOff2
    exact dim_volume_append_eq_add hN h₀ h₁ hBasis26 hk hc hi
  have e1 : avgLogCovolume ν W = mean2 fun b : NormalizedPlace L t => size2 (determinantNorm Ω (ν b) (Fin.append k c)) := by
    rw [← hA2, hs]
  have e2 : avgLogCovolume ν (W ⊓ LinearMap.ker f) = mean2 fun b : NormalizedPlace L t => size2 (determinantNorm Ω (ν b) k) := by
    rw [← hK2, hk]
  have e3 : avgLogCovolume (fun b => quotientNorm2 (ν b) f W) (W.map f) =
      mean2 fun b : NormalizedPlace L t => size2 (determinantNorm Ω (quotientNorm2 (ν b) f W) fun j => f (c j)) := by
    rw [← hQBound, hFrameEstimate]
  rw [e1, e2, e3, hPoint4, (hM L Ω t hB).linear2.add _ _ hK1 hQLower]
  ring

end ArithmeticCore.ValuedFunctionFields
