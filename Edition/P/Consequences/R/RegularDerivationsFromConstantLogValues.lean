/- Reading edition
Uses a basis with regular chart derivatives to express derivations having base field
logarithmic values as linear combinations over the base field.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace GenericFrameReduction
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem mem_range_of_linearIndependent_sum {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) (f : Fin n → K)
    (c : Fin g → k) (h : ∀ a, ∑ j, f j * algebraMap k K (e j a) = algebraMap k K (c a)) (j : Fin n) :
    f j ∈ (algebraMap k K).range := by
  have hK : LinearIndependent K (fun j => algebraMap k K ∘ e j) := linearIndependent_algebraMap_comp_iff.mpr he
  have hc : c ∈ Submodule.span k (Set.range e) := by
    by_contra hc
    have h2 := (linearIndependent_algebraMap_comp_iff (S := K)).mpr (linearIndependent_option'.mpr ⟨he, hc⟩)
    have h3 := Fintype.linearIndependent_iff.mp h2 (fun o => Option.casesOn' o (-1) f) ?_ none
    · simp at h3
    · funext a
      simp [Fintype.sum_option, h]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hc
  have h4 := Fintype.linearIndependent_iff.mp hK (fun i => f i - algebraMap k K (d i)) ?_ j
  · exact ⟨d j, (sub_eq_zero.mp h4).symm⟩
  · funext a
    have hca : c a = ∑ i, d i * e i a := by rw [← hd]; simp
    simp [sub_mul, Finset.sum_sub_distrib, h, hca, map_sum]

private theorem derivation_sum_apply2 {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem evalDerivation_eq_sum_repr_mul (Φ : ω.GenericFrame o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.value2 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [derivation_sum_apply2, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.coeffEq, importedLogForms.value2, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem exists_coeffs_derivation_eq_sum_of_mem_range (Φ : ω.GenericFrame o ξ) (D : Derivation k K K)
    (hD : ∀ a, ω.value2 a o ξ D ∈ (algebraMap k K).range) :
    ∃ a : Fin Φ.n → k, ∀ y, D y = ∑ j, a j • Φ.D j y := by
  choose c hc using hD
  choose a ha using fun j => mem_range_of_linearIndependent_sum Φ.independent _ c (fun a => by rw [hc a, evalDerivation_eq_sum_repr_mul Φ D a]) j
  refine ⟨a, fun y => ?_⟩
  conv_lhs => rw [← Φ.D.sum_repr D]
  simp only [derivation_sum_apply2, Derivation.smul_apply, ← ha, Algebra.smul_def, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply]

end GenericFrameReduction

open GenericFrameReduction in
theorem regularity_of_determined_frame : GenericFrameReduction := by
  intro hDetermined2 k _ _ r ι ρ hρ ω G hS hC K _ _ o ξ hg hΛ D hD b l
  obtain ⟨Φ⟩ := hDetermined2 k r ι ρ hρ ω G hS hC K o ξ hg
  obtain ⟨a, ha⟩ := exists_coeffs_derivation_eq_sum_of_mem_range Φ D hD
  rw [ha]
  refine Subalgebra.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Φ.regular b (hΛ b) j l)

end ArithmeticResults.LogCotangent2
