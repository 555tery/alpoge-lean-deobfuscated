/- Reading edition
Expresses derivations with base field logarithmic values in a chosen basis over that field
and proves a valuation criterion excluding a quotient from the valuation ring.
-/

module
public import P.Consequences.B.BoundedDerivativeSpecialization
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace DeriveLogDerivativeEscape
open MvPolynomial ArithmeticCore.V.Vojta

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem coeff_mem_range_of_linear_independent {n g : ℕ} {e : Fin n → Fin g → k} (he : LinearIndependent k e) (f : Fin n → K)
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

private theorem sum_derivation_apply2 {n : ℕ} (f : Fin n → Derivation k K K) (y : K) :
    (∑ j, f j) y = ∑ j, f j y :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation k K K => D y) fun _ _ => rfl) f Finset.univ

private theorem value_eq_sum_repr_mul_basis (Φ : ω.GenericFrame o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.value2 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [sum_derivation_apply2, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.coeffEq, importedLogForms.value2, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem exists_base_coeffs_of_constant_values (Φ : ω.GenericFrame o ξ) (D : Derivation k K K)
    (hD : ∀ a, ω.value2 a o ξ D ∈ (algebraMap k K).range) :
    ∃ a : Fin Φ.n → k, ∀ y, D y = ∑ j, a j • Φ.D j y := by
  choose c hc using hD
  choose a ha using fun j => coeff_mem_range_of_linear_independent Φ.independent _ c (fun a => by rw [hc a, value_eq_sum_repr_mul_basis Φ D a]) j
  refine ⟨a, fun y => ?_⟩
  conv_lhs => rw [← Φ.D.sum_repr D]
  simp only [sum_derivation_apply2, Derivation.smul_apply, ← ha, Algebra.smul_def, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply]

private theorem div_notMem_of_valuation_lt_one {O : ValuationSubring K} {u v : K} (hu : O.valuation u < 1)
    (hWitness : ¬ O.valuation v < 1) (hvu : u = 0 → v = 0) : v / u ∉ O := by
  intro h
  have h1 : O.valuation (v / u) ≤ 1 := (O.valuation_le_one_iff _).mpr h
  by_cases hu0 : u = 0
  · exact hWitness (by rw [hvu hu0, map_zero]; exact zero_lt_one)
  · apply hWitness
    have : v = v / u * u := (div_mul_cancel₀ v hu0).symm
    rw [this, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hu

end DeriveLogDerivativeEscape

open MvPolynomial ArithmeticCore.V.Vojta DeriveLogDerivativeEscape in
theorem valuation_bound_of_frame_expansion : DeriveLogDerivativeEscape := by
  intro G G' G'' hIndexJ hJ' hT hC hL g γ k _ _ _ c r ι ρ hρ ω K _ _ _ o ξ Φ U T hΦ hExpandEq ι' σ hσ hOpenInter O b hk hb hx hValSigma
  obtain ⟨i₀, w, hw, hwv⟩ := hOpenInter O b hk hb hx
  have hreg : ∀ i l, ∃ p : MvPolynomial (Fin (r + 1)) k, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) p := by
    intro i l
    have h := hExpandEq (Φ.D i) (fun a => ⟨Φ.e i a, (Φ.coeffEq i a).symm⟩) b l
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hp.symm⟩
  choose d hd using hreg
  have hsize : AlgOfSize2 (G' g) (combinedParameters c U ξ T) (aeval (fun l => ξ l / ξ b) (σ i₀)) :=
    orthogonalCore.alg_of_size_mono2 (orthogonalCore.growth_comp_le_iterated_lift hIndexJ g) (orthogonalCore.alg_of_size_aeval_coord_ratios hT hIndexJ.1 hΦ hb (hσ i₀))
  have hcard : Fintype.card Unit ≤ g := by
    have := hΦ.2.1
    simp only [Fintype.card_unit]
    omega
  obtain ⟨L, _, _, X, N, R, -, hm, hτ, hR, htan, hF⟩ := orthogonalCore.specialise_differential_polynomial_relations G G' G'' hIndexJ hJ' hT hC hL Φ hΦ hb d hd
    O hk hx (fun _ : Unit => σ i₀) hcard (fun _ => hsize) (fun _ => hValSigma i₀)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b with hxDef
  by_contra hcon
  push_neg at hcon
  have hUpper : ∀ l i, O.valuation (Φ.D i (aeval x (R l))) < 1 := by
    intro l i
    by_contra hWitness
    exact div_notMem_of_valuation_lt_one (hm _ (hR l).2) hWitness (fun h => by rw [h, map_zero])
      (hcon _ i (orthogonalCore.alg_of_size_mono2 (orthogonalCore.iterate_growth_le_tower hIndexJ hJ' g).1 (hR l).1))
  have hTangent3 : ∀ i (p : MvPolynomial (Fin (r + 1)) k), aeval X p = 0 → ∑ j, aeval X (pderiv j p) * aeval X (d i j) = 0 := by
    intro i p hp
    refine htan (fun j => aeval X (d i j)) (fun l => ?_) p hp
    have h := hF (MvPolynomial.X (l, i)) ⟨by rw [totalDegree_X]; omega, by rw [support_X]; simp⟩
      (by simpa using hUpper l i)
    simpa using h
  let S : Submodule k K :=
    { carrier := {f | ∃ p : MvPolynomial (Fin (r + 1)) k, aeval X p = 0 ∧ f = aeval x p}
      add_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        exact ⟨p + q, by simp [hp, hq], by simp⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro a _ ⟨p, hp, rfl⟩
        exact ⟨a • p, by simp [hp], by simp⟩ }
  have hD : ∀ i, ∀ f ∈ S, Φ.D i f ∈ S := by
    rintro i _ ⟨p, hp, rfl⟩
    refine ⟨∑ j, pderiv j p * d i j, ?_, ?_⟩
    · simpa [map_sum, map_mul] using hTangent3 i p hp
    · rw [FieldDerivations.map_aeval_of_intertwining]
      simp [map_sum, map_mul, hd, smul_eq_mul, hxDef]
  have hGenerated2 : ∀ w' : List (Derivation k K K), (∀ D ∈ w', ∀ a, ω.value2 a o ξ D ∈ (algebraMap k K).range) →
      w'.foldr (fun D f => D f) (aeval x (σ i₀)) ∈ S := by
    intro w' hw'
    induction w' with
    | nil => exact ⟨σ i₀, hτ (), rfl⟩
    | cons D w' ih =>
      have ih' := ih fun D' hD' => hw' D' (List.mem_cons_of_mem _ hD')
      obtain ⟨a, ha⟩ := exists_base_coeffs_of_constant_values Φ D (hw' D (by simp))
      rw [List.foldr_cons, ha]
      exact S.sum_mem fun j _ => S.smul_mem _ (hD j _ ih')
  obtain ⟨p, hp, hpe⟩ := hGenerated2 w hw
  have := hm p hp
  rw [← hpe] at this
  exact absurd hwv (not_le.mpr this)

end ArithmeticResults.LogCotangent2
