/- Reading edition
Combines substitution identities and the universal parameterization to show a homogeneous
form with an elimination certificate has parameters integral at every valuation where N·d
is a unit.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
set_option autoImplicit false

namespace SmoothHypersurfaces2.Vojta.integral_jacobian_encoding
open MvPolynomial
theorem map_val2 {n : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : MvPolynomial (Fin n) A) (P : MvPolynomial (MultiIndex n) ℤ) : f (val F P) = val (map f F) P :=
  DFunLike.congr_fun (ringHom_ext' (f := f.comp (val F)) (g := val (map f F)) (RingHom.ext_int _ _) fun α => by simp [val, coeff_map]) P
theorem valuation_nat_mul_eq_one_left2 {K : Type} [Field K] (O : ValuationSubring K) {N d : ℕ} (h : O.valuation ((N * d : ℕ) : K) = 1) : O.valuation (N : K) = 1 := by
  refine ((O.valuation_le_one_iff _).2 (natCast_mem O N)).antisymm ?_
  rw [← h, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O d))
theorem exists_integral_gradient_model_away_from {n d N : ℕ} (e : InvariantCertificate n d) {K : Type} [Field K] [CharZero K] (F : MvPolynomial (Fin n) K) (d0 : 0 < d) (hNPos35 : 0 < N)
    (dg : ∀ l i j, (e.G l i j).totalDegree ≤ e.N) (hF : F.IsHomogeneous d) (go : GoodReductionAwayFrom N F) :
    ∃ (A : Subring K) (F₀ : MvPolynomial (Fin n) A) (G : Fin n → Fin n → MvPolynomial (Fin n) A), map A.subtype F₀ = F ∧ F₀.IsHomogeneous d ∧
      (∀ i j, (G i j).totalDegree ≤ e.N) ∧ (∀ i, X i ^ e.N = ∑ j, G i j * pderiv j F₀) ∧ ∀ O : ValuationSubring K, O.valuation ((N * d : ℕ) : K) = 1 → ∀ a : A, a.1 ∈ O := by
  obtain ⟨A, hA⟩ : ∃ A : Subring K, ∀ a, a ∈ A ↔ ∀ O : ValuationSubring K, O.valuation ((N * d : ℕ) : K) = 1 → a ∈ O :=
    ⟨⨅ O : {O : ValuationSubring K // O.valuation ((N * d : ℕ) : K) = 1}, O.1.toSubring, fun a => Subring.mem_iInf.trans Subtype.forall⟩
  have co : ∀ α, F.coeff α ∈ A := fun α => (hA _).2 fun O h => by
    obtain ⟨F₁, rfl, -⟩ := go O (valuation_nat_mul_eq_one_left2 O h)
    rw [coeff_map]
    exact (F₁.coeff α).2
  obtain ⟨F₀, rfl⟩ : ∃ F₀ : MvPolynomial (Fin n) A, map A.subtype F₀ = F := ⟨∑ α ∈ F.support, monomial α ⟨_, co α⟩, by
    rw [map_sum]
    exact (Finset.sum_congr rfl fun α _ => map_monomial _ _ _).trans F.as_sum.symm⟩
  have h0 : F₀.IsHomogeneous d := .of_map Subtype.val_injective hF
  have top : Ideal.span (Set.range fun l => val F₀ (e.φ l)) = ⊤ := by
    by_contra n
    obtain ⟨B, le, hB⟩ := Ideal.image_subset_nonunits_valuationSubring _ n
    have n0 : ((N * d : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hNPos35 d0).ne'
    have v : B.valuation ((N * d : ℕ) : K) = 1 := by
      have q := (B.valuation_le_one_iff _).2 (le ((hA ((N * d : ℕ) : K)⁻¹).2 fun O h => (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])))
      refine ((B.valuation_le_one_iff _).2 (natCast_mem B _)).antisymm ?_
      rw [← map_one B.valuation, ← mul_inv_cancel₀ n0, map_mul]
      exact mul_le_of_le_one_right' q
    obtain ⟨F₁, e1, hF1Map⟩ := go B (valuation_nat_mul_eq_one_left2 B v)
    have h1 : F₁.IsHomogeneous d := .of_map Subtype.val_injective (e1 ▸ hF)
    obtain ⟨l, hl⟩ := e.ne _ (map (IsLocalRing.residue B) F₁) (by
      rw [← map_natCast (IsLocalRing.residue B), IsLocalRing.residue_ne_zero_iff_isUnit, B.valuation_eq_one_iff]
      exact valuation_nat_mul_eq_one_left2 B (mul_comm N d ▸ v)) (h1.map _) fun k _ φ x a b => hF1Map k (φ.comp (IsLocalRing.residue B)) x (by rwa [eval₂_map] at a) fun i => by
        have q := b i
        rwa [pderiv_map, eval₂_map] at q
    rw [← map_val2, IsLocalRing.residue_ne_zero_iff_isUnit, B.valuation_eq_one_iff] at hl
    have q := B.mem_nonunits_iff.1 (hB ⟨_, Ideal.subset_span ⟨l, rfl⟩, rfl⟩)
    rw [map_val2, ← e1, ← map_val2] at q
    exact q.ne hl
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 top)
  refine ⟨A, F₀, fun i j => ∑ l, C (c l) * map (val F₀) (e.G l i j), rfl, h0, fun i j => totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans ?_,
    fun i => ?_, fun O h a => (hA _).1 a.2 O h⟩
  · rw [totalDegree_C, zero_add]
    exact le_trans (Finset.sup_mono (support_map_subset _ _)) (dg l i j)
  · simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← e.cert A F₀ h0]
    simp only [← mul_assoc, ← C_mul]
    rw [← Finset.sum_mul, ← map_sum, hc, C_1, one_mul]
end SmoothHypersurfaces2.Vojta.integral_jacobian_encoding
theorem SmoothHypersurfaces2.Vojta.exists_integral_parameterization : SmoothHypersurfaces2.SubstitutionLaws → SmoothHypersurfaces2.GoodReductionCriterion → SmoothHypersurfaces2.Vojta.JacobianEncodingProperties → SmoothHypersurfaces2.Vojta.IntegralJacobianEncoding := by
  intro _ _ hTop n d N e K _ _ F d0 hNPos35 dg hF go
  obtain ⟨A, F₀, G, e0, h0, hG, id, le⟩ := SmoothHypersurfaces2.Vojta.integral_jacobian_encoding.exists_integral_gradient_model_away_from e F d0 hNPos35 dg hF go
  obtain ⟨y, e1, e2⟩ := (hTop n d e.N A).2 F₀ G h0 hG
  obtain ⟨a, b, -⟩ := ((hTop n d e.N A).1 y).2.2 K A.subtype
  exact ⟨A.subtype ∘ y, by rw [a, e1, e0], b fun i => by rw [e1, e2]; exact id i, fun O h i => le O h (y i)⟩
