/- Reading edition
Proves the local basis change step by applying the norm and mean axioms over the reference
field to compare unit subobject bases across related vector spaces.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.O.OrthogonalBasisExtensionRows

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open IntermediateField UltrametricNorms
open scoped NNReal

theorem local_basis_change_step : LocalBasisChangeStep := by
  intro hN hM L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ N ν r e b hli hwAux7 hM4
  have hML := hM L Ω t hb
  have hU := IsUltrametricNorm2.of_unit_subobject hM4
  have hBase4 : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1 := by
    intro n hn
    have := hb.char
    simpa using b.2.1 (n : L) (Nat.cast_ne_zero.mpr hn)
  have happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.IsPullbackBy γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε := by
    intro s
    obtain ⟨N', -, hLevelAvoid, hGalois2⟩ := hML.level N s
    obtain ⟨w, hNSetAux, hw⟩ := (hML.exists_local_uniformizer_pow_factorization N b).2.1
    obtain ⟨n, -, -, γ, hn, -, -, hMapEq, -, hGammaBound3, -, -, hApprox28⟩ := hML.components2 N N' b w hNSetAux hw
    have : Normal L⟮t⟯ Ω := { toIsAlgebraic := hb.alg, splits' := fun _ => hb.closed.splits _ }
    have hMapEq12 := (normal_iff_forall_map_le (K := N'.1)).mp hGalois2.to_normal
      (γ.restrictScalars L⟮t⟯ : Ω →ₐ[L⟮t⟯] Ω)
    exact ⟨N'.1.toSubfield, n, γ, hn, hLevelAvoid, hMapEq, fun a ha => hMapEq12 ⟨a, ha, rfl⟩, hGammaBound3, hApprox28⟩
  obtain ⟨g, hgEq2, -, hgne, hValuationEq⟩ :=
    exists_orthogonal_basis2 N b (ν b) e hU (fun U hUW y hy => exists_best_approximation (hN Ω V V b.1) hM4 hUW hy) hli
      (fun γ hγ a => hwAux7 γ b b hγ a) hBase4 happ r le_rfl
  have hVal2 : ∀ i, ∃ c : Ω, b.1 c * ν b (∑ j, g i j • e j) = 1 := by
    intro i
    obtain ⟨r', f, hf, hNear⟩ := hM4
    have hmem : ∑ j, g i j • e j ∈ Submodule.span Ω (Set.range f) := by
      rw [hf]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨a, ha⟩ := IsOrthonormal2.mem_span_of _ hmem
    have hNonzero : (Finset.univ : Finset (Fin r')).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hgne i (by rw [ha]; simp)
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup _ hNonzero fun l => b.1 (a l)
    have haLe4 : a l ≠ 0 := by
      intro h0
      refine hgne i (hU.eq_zero _ ?_ ?_)
      · exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [ha, hNear, hl, h0, map_zero]
    refine ⟨(a l)⁻¹, ?_⟩
    rw [ha, hNear, hl, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr haLe4)]
  choose c hc using hVal2
  refine ⟨g, c, hgEq2, fun a => ?_⟩
  show ν b (∑ i, a i • (c i • ∑ j, g i j • e j)) = _
  have hs : ∑ i, a i • (c i • ∑ j, g i j • e j) = ∑ i, (a i * c i) • ∑ j, g i j • e j := by
    simp only [smul_smul]
  rw [hs, hValuationEq]
  congr 1
  funext i
  rw [map_mul, mul_assoc, hc i, mul_one]

end ArithmeticCore.ValuedFunctionFields
