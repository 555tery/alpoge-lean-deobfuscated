/- Reading edition
Defines subspaces stable under all semilinear automorphisms and proves that if universal
elements span, any vector of a stable subspace outside another subspace can be replaced by
a universal one.
-/

import P.Arithmetic.A.AutomorphismInvariantSubfield

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Slope3.UniversalDegree

open ArithmeticCore.ValuedFunctionFields

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def BoundedTensorSublattice (V : Submodule Ω F) : Prop :=
  ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) →
    ∀ v ∈ V, j v ∈ V

theorem exists_universal_separating_vector (hSpan : Submodule.span Ω (semilinearFixedField Ω F : Set F) = ⊤)
    {V W : Submodule Ω F} (hV : BoundedTensorSublattice V) {v : F} (hWitness : v ∈ V) (hW2 : v ∉ W) :
    ∃ w ∈ semilinearFixedField Ω F, w ∈ V ∧ w ∉ W := by
  classical
  let comb : (semilinearFixedField Ω F →₀ Ω) →ₗ[Ω] F :=
    Finsupp.linearCombination Ω (fun u : semilinearFixedField Ω F => (u : F))
  have hex : ∃ n, ∃ c : semilinearFixedField Ω F →₀ Ω, c.support.card = n ∧ comb c ∈ V ∧ comb c ∉ W := by
    have hv' : v ∈ Submodule.span Ω (Set.range fun u : semilinearFixedField Ω F => (u : F)) := by
      rw [Subtype.range_coe_subtype]
      exact hSpan ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv'
    have hcSpec : comb c = v := by rw [← hc, Finsupp.linearCombination_apply]
    exact ⟨_, c, rfl, hcSpec ▸ hWitness, hcSpec ▸ hW2⟩
  obtain ⟨c, hComparison5, hVAux4, hCoeff4⟩ := Nat.find_spec hex
  have hMin2 : ∀ e : semilinearFixedField Ω F →₀ Ω, e.support.card < Nat.find hex → comb e ∈ V →
      comb e ∈ W := fun e he hCombMem => by
    by_contra heAux5
    exact Nat.find_min hex he ⟨e, rfl, hCombMem, heAux5⟩
  obtain ⟨u₀, hAux4⟩ : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl
    exact hCoeff4 (by rw [map_zero]; exact W.zero_mem)
  have hc₀ : c u₀ ≠ 0 := Finsupp.mem_support_iff.1 hAux4
  set b := (c u₀)⁻¹ • c with hb
  have hbs : b.support = c.support := Finsupp.support_smul_eq (inv_ne_zero hc₀)
  have hMemV : comb b ∈ V := by rw [hb, map_smul]; exact V.smul_mem _ hVAux4
  have hProdNe3 : comb b ∉ W := by
    rw [hb, map_smul]
    intro h
    apply hCoeff4
    have := W.smul_mem (c u₀) h
    rwa [smul_smul, mul_inv_cancel₀ hc₀, one_smul] at this
  have hb₁ : b u₀ = 1 := by simp [hb, hc₀]
  clear_value b
  refine ⟨comb b, ?_, hMemV, hProdNe3⟩
  intro j σ hj
  have hact : ∀ e : semilinearFixedField Ω F →₀ Ω,
      j (comb e) = comb (e.mapRange σ (map_zero σ)) := fun e => by
    simp only [comb, Finsupp.linearCombination_apply]
    rw [map_finsuppSum, Finsupp.sum_mapRange_index
      (h := fun (i : semilinearFixedField Ω F) (a : Ω) => a • (i : F)) fun _ => zero_smul Ω _]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj, u.2 j σ hj]
  set d := b.mapRange σ (map_zero σ) - b with hd
  have hDApply : ∀ u, d u = σ (b u) - b u := fun u => by simp [hd]
  have hdb : ∀ u, b u = 0 → d u = 0 := fun u h => by rw [hDApply, h, map_zero, sub_zero]
  have hComposite : comb d = j (comb b) - comb b := by rw [hd, map_sub, hact]
  clear_value d
  have hdVal : comb d ∈ V := hComposite ▸ V.sub_mem (hV j σ hj _ hMemV) hMemV
  have hlt : ∀ e : semilinearFixedField Ω F →₀ Ω, ∀ u ∈ b.support, e.support ⊆ b.support.erase u →
      e.support.card < Nat.find hex := fun e u hu he => by
    rw [← hComparison5, ← hbs]
    exact (Finset.card_le_card he).trans_lt (Finset.card_erase_lt_of_mem hu)
  have hdSpec : comb d ∈ W := by
    refine hMin2 d (hlt d u₀ (hbs ▸ hAux4) fun u hu => ?_) hdVal
    rw [Finsupp.mem_support_iff] at hu
    refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (hdb u h)⟩
    rintro rfl
    exact hu (by rw [hDApply, hb₁, map_one, sub_self])
  have hdNonneg : d = 0 := by
    by_contra hNonzero
    obtain ⟨u₁, hu₁⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.2 hNonzero
    have hd₁ : d u₁ ≠ 0 := Finsupp.mem_support_iff.1 hu₁
    set e := b - (b u₁ / d u₁) • d with he
    have hce : comb e = comb b - (b u₁ / d u₁) • comb d := by rw [he, map_sub, map_smul]
    have hEApply : ∀ u, e u = b u - b u₁ / d u₁ * d u := fun u => by simp [he]
    clear_value e
    have hCombMem : comb e ∈ V := by
      rw [hce]
      exact V.sub_mem hMemV (V.smul_mem _ hdVal)
    have heAux5 : comb e ∈ W := by
      have hSupportU : u₁ ∈ b.support := Finsupp.mem_support_iff.2 fun h => hd₁ (hdb u₁ h)
      refine hMin2 e (hlt e u₁ hSupportU fun u hu => ?_) hCombMem
      rw [Finsupp.mem_support_iff] at hu
      have hu' := hEApply u
      refine Finset.mem_erase.2
        ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (by rw [hu', h, hdb u h]; ring)⟩
      rintro rfl
      exact hu (by rw [hu', div_mul_cancel₀ _ hd₁, sub_self])
    apply hProdNe3
    have : comb b = comb e + (b u₁ / d u₁) • comb d := by
      rw [hce, sub_add_cancel]
    rw [this]
    exact W.add_mem heAux5 (W.smul_mem _ hdSpec)
  have : j (comb b) - comb b = 0 := by rw [← hComposite, hdNonneg, map_zero]
  exact sub_eq_zero.1 this

end ArithmeticCore.ValuedFunctionFields.Slope3.UniversalDegree
