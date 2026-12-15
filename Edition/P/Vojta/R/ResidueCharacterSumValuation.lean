/- Reading edition
Shows a sum of logarithmic derivatives minus character values over a residue cluster has
valuation below one, by reducing a product of linear forms modulo the maximal ideal.
-/

module
public import P.Vojta.L.LogDerivApproxAndTransferStatements
public import P.Vojta.T.TwistedDerivAndHyperplaneCluster

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial

namespace ResidueSumStatement

private lemma coeff_add' {R : Type} [CommRing R] {c : ℕ} (F G : MvPolynomial (Fin c) R)
    (α : Fin c →₀ ℕ) : (F + G).coeff α = F.coeff α + G.coeff α := by
  simp

section Small

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {c : ℕ}

private def SmallCoeffs (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, O.valuation (F.coeff α) < 1

private def Integral (F : MvPolynomial (Fin c) Ω) : Prop := ∀ α, F.coeff α ∈ O

private lemma valuation_sum_lt_one {ι : Type} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, O.valuation (f i) < 1) :
    O.valuation (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Valuation.map_add_lt _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma small_coeffs_add {F G : MvPolynomial (Fin c) Ω} (hF : SmallCoeffs O F) (hG : SmallCoeffs O G) :
    SmallCoeffs O (F + G) := fun α => by
  have : (F + G).coeff α = F.coeff α + G.coeff α := by simp
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (hG α)

private lemma small_coeffs_sub {F G : MvPolynomial (Fin c) Ω} (hF : SmallCoeffs O F) (hG : SmallCoeffs O G) :
    SmallCoeffs O (F - G) := fun α => by
  have : (F - G).coeff α = F.coeff α + -G.coeff α := by simp [sub_eq_add_neg]
  rw [this]
  exact Valuation.map_add_lt _ (hF α) (by rw [Valuation.map_neg]; exact hG α)

private lemma small_sum {ι : Type} (s : Finset ι) (F : ι → MvPolynomial (Fin c) Ω)
    (h : ∀ i ∈ s, SmallCoeffs O (F i)) : SmallCoeffs O (∑ i ∈ s, F i) := fun α => by
  rw [coeff_sum]
  exact valuation_sum_lt_one O _ _ fun i hi => h i hi α

private lemma small_coeffs_mul_integral {F G : MvPolynomial (Fin c) Ω} (hF : SmallCoeffs O F) (hG : Integral O G) :
    SmallCoeffs O (F * G) := fun α => by
  classical
  rw [coeff_mul]
  refine valuation_sum_lt_one O _ _ fun x _ => ?_
  rw [mul_comm]
  exact valuation_mul_lt_one_of_le_of_lt O ((O.valuation_le_one_iff _).2 (hG _)) (hF _)

private lemma integral_map_subtype (G : MvPolynomial (Fin c) O) : Integral O (map O.subtype G) :=
    fun α => by
  rw [coeff_map]
  exact (G.coeff α).2

private lemma small_linearForm (b₀ : Ω) (b : Fin c → Ω) (h₀ : O.valuation b₀ < 1)
    (hb : ∀ j, O.valuation (b j) < 1) : SmallCoeffs O (affineLinearForm2 b₀ b) := by
  classical
  refine small_coeffs_add O (fun α => ?_) (small_sum O _ _ fun j _ α => ?_)
  · rw [coeff_C]
    split_ifs
    · exact h₀
    · simp
  · rw [coeff_C_mul, mul_comm]
    refine valuation_mul_lt_one_of_le_of_lt O ?_ (hb j)
    rw [X, coeff_monomial]
    split_ifs <;> simp

private lemma residue_map_eq_zero_of_small (G : MvPolynomial (Fin c) O) (h : SmallCoeffs O (map O.subtype G)) :
    map (IsLocalRing.residue O) G = 0 := by
  ext α
  rw [coeff_map, show (0 : MvPolynomial (Fin c) (IsLocalRing.ResidueField O)).coeff α = 0 by simp]
  have := h α
  rw [coeff_map] at this
  exact (valuation_lt_one_iff_residue_zero O _).1 this

end Small

private lemma coeff_aeval_scaled_vars2 {Ω : Type} [Field Ω] {c : ℕ} (s : Fin c → Ω) (F : MvPolynomial (Fin c) Ω)
    (α : Fin c →₀ ℕ) :
    (aeval (fun j => C (s j) * X j) F).coeff α = (∏ j, s j ^ α j) * F.coeff α := by
  classical
  refine MvPolynomial.induction_on' F (fun β x => ?_) (fun p q hp hq => ?_)
  · have h : aeval (fun j => C (s j) * X j) (monomial β x) = monomial β ((∏ j, s j ^ β j) * x) := by
      rw [aeval_monomial, monomial_eq, algebraMap_eq]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [← map_finsuppProd, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hβ
    · subst hβ; rfl
    · simp
  · rw [map_add, coeff_add', coeff_add', hp, hq, mul_add]

private lemma valuation_sum_lt_one_of_residue_relation {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {n c : ℕ}
    (S : Finset (Fin n))
    (j₀ : Fin c) (lamRest : Fin n → O) (rowCoeffs correction3 : Fin n → Fin c → O) (basePoint24 : Fin c → O)
    (hResidueSum2 : map (IsLocalRing.residue O) (∑ l, affineLinearForm2 0 (fun j => rowCoeffs l j * correction3 l j) *
      ∏ k ∈ Finset.univ.erase l, affineLinearForm2 (lamRest k) (rowCoeffs k)) = 0)
    (hκ : O.valuation (basePoint24 j₀ : Ω) = 1)
    (hNearBase : ∀ l ∈ S, lamRest l = 1 ∧ ∀ j, O.valuation ((rowCoeffs l j : Ω) - basePoint24 j) < 1)
    (hTm : ∀ l ∉ S, (lamRest l = 1 ∧ ¬ ∀ j, O.valuation ((rowCoeffs l j : Ω) - basePoint24 j) < 1) ∨
      (O.valuation (lamRest l : Ω) < 1 ∧ ∃ j, rowCoeffs l j = -1)) :
    O.valuation (∑ l ∈ S, (correction3 l j₀ : Ω)) < 1 := by
  have hres : ∀ x y : O, IsLocalRing.residue O x = IsLocalRing.residue O y ↔
      O.valuation ((x : Ω) - y) < 1 := fun x y => by
    rw [← sub_eq_zero, ← map_sub, ← valuation_lt_one_iff_residue_zero]
    exact Iff.rfl
  have hκ' : IsLocalRing.residue O (basePoint24 j₀) ≠ 0 := fun h => by
    have h1 := (valuation_lt_one_iff_residue_zero O _).2 h
    rw [hκ] at h1
    exact lt_irrefl _ h1
  have hS' : ∀ l ∈ S, map (IsLocalRing.residue O) (affineLinearForm2 (lamRest l) (rowCoeffs l)) =
      affineLinearForm2 1 (fun j => IsLocalRing.residue O (basePoint24 j)) := fun l hl => by
    rw [map_affine_linear_form, (hNearBase l hl).1, map_one]
    congr 1
    funext j
    exact (hres _ _).2 ((hNearBase l hl).2 j)
  have hT' : ∀ l ∉ S, ∃ b₀ b, map (IsLocalRing.residue O) (affineLinearForm2 (lamRest l) (rowCoeffs l)) = affineLinearForm2 b₀ b ∧
      ¬ ∀ j, b j = b₀ * IsLocalRing.residue O (basePoint24 j) := by
    intro l hl
    refine ⟨IsLocalRing.residue O (lamRest l), fun j => IsLocalRing.residue O (rowCoeffs l j), map_affine_linear_form _ _ _,
      fun imported_bound_spec => ?_⟩
    rcases hTm l hl with ⟨h1, h2⟩ | ⟨h1, jMax, h2⟩
    · refine h2 fun j => ?_
      have h3 := imported_bound_spec j
      rw [h1, map_one, one_mul] at h3
      exact (hres _ _).1 h3
    · have h3 := imported_bound_spec jMax
      rw [(valuation_lt_one_iff_residue_zero O _).1 h1, zero_mul] at h3
      dsimp only at h3
      rw [h2, map_neg, map_one, neg_eq_zero] at h3
      exact one_ne_zero h3
  have hsum : ∑ l, affineLinearForm2 0 (fun j => IsLocalRing.residue O (rowCoeffs l j * correction3 l j)) *
      ∏ k ∈ Finset.univ.erase l, map (IsLocalRing.residue O) (affineLinearForm2 (lamRest k) (rowCoeffs k)) = 0 := by
    rw [← hResidueSum2, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_prod, map_affine_linear_form, map_zero]
  have key := cluster_coeff_sum_eq_zero (fun l => map (IsLocalRing.residue O) (affineLinearForm2 (lamRest l) (rowCoeffs l)))
    (fun l j => IsLocalRing.residue O (rowCoeffs l j * correction3 l j)) S _ j₀ hκ' hS' hT' hsum
  have hKey7 : IsLocalRing.residue O (basePoint24 j₀) * IsLocalRing.residue O (∑ l ∈ S, correction3 l j₀) = 0 := by
    rw [← key, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, (hres _ _).2 ((hNearBase l hl).2 j₀)]
  have h := (valuation_lt_one_iff_residue_zero O _).2 ((mul_eq_zero.1 hKey7).resolve_left hκ')
  rwa [show ((∑ l ∈ S, correction3 l j₀ : O) : Ω) = ∑ l ∈ S, (correction3 l j₀ : Ω) from map_sum O.subtype _ _] at h

section Main

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ} (𝒲 : ValuationCharData O N)
  (D : Derivation ℚ Ω Ω)

private lemma residue_cluster_sum_small {n c : ℕ} (p : Fin n → Fin c → Ω) (r : Fin c → Ω) (i : Fin n) (j₀ : Fin c)
    (S : Finset (Fin n))
    (hp : ∀ l j, p l j = 0 ∨ p l j ∈ 𝒲.H ∧ D (p l j) / p l j ∈ O)
    (hr : ∀ j, r j ∈ 𝒲.H ∧ p i j / r j ∈ O) (hi : O.valuation (p i j₀ / r j₀) = 1)
    (hCoeffBound47 : ∀ α, 𝒲.ControlledApprox D ((∏ l, (1 - ∑ j, X j * C (p l j)) : MvPolynomial (Fin c) Ω).coeff α))
    (hS : ∀ l, l ∈ S ↔ ∀ j, O.valuation ((p l j - p i j) / r j) < 1) :
    O.valuation (∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀))) < 1 := by
  classical
  have hr0 : ∀ j, r j ≠ 0 := fun j => ne_zero_of_mem_h 𝒲 (hr j).1
  have hInvR : ∀ j, (r j)⁻¹ ∈ 𝒲.H := fun j => (inv_mem_and_ch_residue_inv 𝒲 (hr j).1).1
  obtain ⟨q, hq⟩ : ∃ q : Fin n → Fin c → Ω, q = fun l j => p l j * (r j)⁻¹ := ⟨_, rfl⟩
  have hqv : ∀ l j, q l j = p l j * (r j)⁻¹ := fun l j => by rw [hq]
  have hq5 : ∀ j, q i j ∈ O := fun j => by rw [hqv, ← div_eq_mul_inv]; exact (hr j).2
  have hCoeffAbs : ∀ l j, p l j ≠ 0 → q l j ∈ 𝒲.H := fun l j h => by
    rw [hqv]; exact (mul_mem_and_ch_residue_mul 𝒲 ((hp l j).resolve_left h).1 (hInvR j)).1
  have hSBound2 : ∀ l ∈ S, ∀ j, O.valuation (q l j - q i j) < 1 := fun l hl j => by
    have := (hS l).1 hl j
    rwa [div_eq_mul_inv, sub_mul, ← hqv, ← hqv] at this
  have hSubring : ∀ l ∈ S, ∀ j, q l j ∈ O := fun l hl j => by
    have h1 : q l j - q i j ∈ O := (O.valuation_le_one_iff _).1 (hSBound2 l hl j).le
    simpa using O.add_mem _ _ h1 (hq5 j)
  have hLamBound : ∀ l, ∃ μ : Ω, μ ∈ 𝒲.H ∧ μ⁻¹ ∈ O ∧ (∀ j, q l j * μ⁻¹ ∈ O) ∧
      ((∀ j, q l j ∈ O) → μ = 1) ∧ (μ = 1 ∨ O.valuation μ⁻¹ < 1 ∧ ∃ j, q l j * μ⁻¹ = 1) := by
    intro l
    by_cases h : ∀ j, q l j ∈ O
    · exact ⟨1, (one_mem' 𝒲).1, by simp, fun j => by simpa using h j,
        fun _ => rfl, Or.inl rfl⟩
    · push Not at h
      obtain ⟨j₁, hj₁⟩ := h
      obtain ⟨jMax, -, hjm⟩ := Finset.exists_max_image Finset.univ (fun j => O.valuation (q l j))
        ⟨j₁, Finset.mem_univ _⟩
      have h1 : 1 < O.valuation (q l j₁) := not_le.1 fun h' => hj₁ ((O.valuation_le_one_iff _).1 h')
      have hgt : 1 < O.valuation (q l jMax) := lt_of_lt_of_le h1 (hjm j₁ (Finset.mem_univ _))
      have hNonzero : q l jMax ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; simp at hgt
      have hp0 : p l jMax ≠ 0 := fun h0 => hNonzero (by rw [hqv, h0, zero_mul])
      have hpos : 0 < O.valuation (q l jMax) := lt_trans zero_lt_one hgt
      refine ⟨q l jMax, hCoeffAbs l jMax hp0, (O.valuation_le_one_iff _).1 ?_,
        fun j => (O.valuation_le_one_iff _).1 ?_, fun h' => absurd (h' j₁) hj₁,
        Or.inr ⟨?_, jMax, mul_inv_cancel₀ hNonzero⟩⟩
      · rw [map_inv₀]; exact inv_le_one_of_one_le₀ hgt.le
      · rw [map_mul, map_inv₀, ← div_eq_mul_inv]
        exact (div_le_one₀ hpos).2 (hjm j (Finset.mem_univ _))
      · rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
  choose lam hSummand hLamInvMem hMulInvMem hLamOne hCases8 using hLamBound
  have hLamNonneg : ∀ l, lam l ≠ 0 := fun l => ne_zero_of_mem_h 𝒲 (hSummand l)
  have hLamEq3 : ∀ l ∈ S, lam l = 1 := fun l hl => hLamOne l (hSubring l hl)
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Fin c → Ω,
      a = fun l j => if p l j = 0 then 0 else D (p l j) / p l j - 𝒲.ch (p l j) := ⟨_, rfl⟩
  have haMemO : ∀ l j, a l j ∈ O := fun l j => by
    rw [ha]
    dsimp only
    split_ifs with h
    · exact O.zero_mem
    · exact sub_mem ((hp l j).resolve_left h).2 (𝒲.integral _ ((hp l j).resolve_left h).1)
  obtain ⟨scaleK, hbSq⟩ : ∃ scaleK : Fin n → Fin c → Ω, scaleK = fun l j => -(q l j * (lam l)⁻¹) := ⟨_, rfl⟩
  have hCoeffEq11 : ∀ l j, scaleK l j = -(q l j * (lam l)⁻¹) := fun l j => by rw [hbSq]
  have hCoeffMem7 : ∀ l j, scaleK l j ∈ O := fun l j => by rw [hCoeffEq11]; exact O.neg_mem _ (hMulInvMem l j)
  let Lower : Fin n → MvPolynomial (Fin c) O :=
    fun l => affineLinearForm2 ⟨(lam l)⁻¹, hLamInvMem l⟩ (fun j => ⟨scaleK l j, hCoeffMem7 l j⟩)
  let AnalyticDiscComparisons : Fin n → MvPolynomial (Fin c) O :=
    fun l => affineLinearForm2 0 (fun j => ⟨scaleK l j, hCoeffMem7 l j⟩ * ⟨a l j, haMemO l j⟩)
  have hLRed : ∀ l, map O.subtype (Lower l) = affineLinearForm2 (lam l)⁻¹ (scaleK l) := fun l => by
    simp only [Lower, map_affine_linear_form]; rfl
  have hMapN : ∀ l, map O.subtype (AnalyticDiscComparisons l) = affineLinearForm2 0 (fun j => scaleK l j * a l j) := fun l => by
    simp only [AnalyticDiscComparisons, map_affine_linear_form, map_zero, map_mul]; rfl
  have hIntegral7 : ∀ s : Finset (Fin n), Integral O (∏ k ∈ s, affineLinearForm2 (lam k)⁻¹ (scaleK k)) := fun s => by
    have : ∏ k ∈ s, affineLinearForm2 (lam k)⁻¹ (scaleK k) = map O.subtype (∏ k ∈ s, Lower k) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun k _ => (hLRed k).symm
    rw [this]; exact integral_map_subtype O _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin c → Ω, ρ = fun j => D (r j) / r j - 𝒲.ch (r j) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin n → Ω, κ = fun l => D (lam l) / lam l - 𝒲.ch (lam l) := ⟨_, rfl⟩
  have hA : ∀ l, SmallCoeffs O (frobeniusRootMatrix D ρ (affineLinearForm2 (lam l)⁻¹ (scaleK l)) +
      C (κ l) * affineLinearForm2 (lam l)⁻¹ (scaleK l) -
      affineLinearForm2 0 (fun j => scaleK l j * a l j)) := by
    intro l
    rw [twisted_deriv_affine_form, affine_form_add_mul_sub]
    refine small_linearForm O _ _ ?_ fun j => ?_
    · have huInvAux := inv_mem_and_ch_residue_inv 𝒲 (hSummand l)
      have e : D (lam l)⁻¹ + κ l * (lam l)⁻¹ - 0 = (lam l)⁻¹ * ((-chSubring 𝒲 (lam l) : O) : Ω) := by
        rw [hκ]
        push_cast
        rw [coe_ch_subring 𝒲 (hSummand l), Derivation.leibniz_inv, smul_eq_mul]
        field_simp [hLamNonneg l]
        ring
      rw [e]
      refine valuation_mul_lift_lt_one 𝒲 (hLamInvMem l) huInvAux.1 _ ?_
      rw [map_neg, huInvAux.2]
      rfl
    · by_cases h0 : p l j = 0
      · have hNonneg6 : scaleK l j = 0 := by rw [hCoeffEq11, hqv, h0]; simp
        simp [hNonneg6]
      · have hSeriesAux := ((hp l j).resolve_left h0).1
        have h1 := mul_mem_and_ch_residue_mul 𝒲 hSeriesAux (inv_mem_and_ch_residue_inv 𝒲 (hr j).1).1
        have h2 := mul_mem_and_ch_residue_mul 𝒲 h1.1 (inv_mem_and_ch_residue_inv 𝒲 (hSummand l)).1
        have h3 := mul_mem_and_ch_residue_mul 𝒲 (neg_one_mem_and_ch_residue 𝒲).1 h2.1
        have hbe : scaleK l j = -1 * (p l j * (r j)⁻¹ * (lam l)⁻¹) := by rw [hCoeffEq11, hqv]; ring
        have hMulAux6 : scaleK l j ∈ 𝒲.H ∧
            chResidue 𝒲 (scaleK l j) =
              chResidue 𝒲 (p l j) - chResidue 𝒲 (r j) - chResidue 𝒲 (lam l) := by
          rw [hbe]
          refine ⟨h3.1, ?_⟩
          rw [h3.2, h2.2, h1.2, (neg_one_mem_and_ch_residue 𝒲).2, (inv_mem_and_ch_residue_inv 𝒲 (hr j).1).2,
            (inv_mem_and_ch_residue_inv 𝒲 (hSummand l)).2]
          ring
        have e : D (scaleK l j) + ρ j * scaleK l j + κ l * scaleK l j - scaleK l j * a l j =
            scaleK l j * ((chSubring 𝒲 (p l j) - chSubring 𝒲 (r j) - chSubring 𝒲 (lam l) : O) : Ω) := by
          push_cast
          rw [coe_ch_subring 𝒲 hSeriesAux, coe_ch_subring 𝒲 (hr j).1, coe_ch_subring 𝒲 (hSummand l), hbe, hρ, hκ, ha]
          simp only [h0, ↓reduceIte]
          rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_inv,
            Derivation.leibniz_inv]
          simp only [smul_eq_mul, map_neg, Derivation.map_one_eq_zero]
          field_simp [h0, hr0 j, hLamNonneg l]
          ring
        rw [e]
        refine valuation_mul_lift_lt_one 𝒲 (hCoeffMem7 l j) hMulAux6.1 _ ?_
        rw [map_sub, map_sub, hMulAux6.2]
        rfl
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin c) Ω, P = ∏ l, (1 - ∑ j, X j * C (p l j)) := ⟨_, rfl⟩
  have hGenericBound : ∀ l, affineLinearForm2 (lam l)⁻¹ (scaleK l) =
      C (lam l)⁻¹ * aeval (fun j => C (r j)⁻¹ * X j) (1 - ∑ j, X j * C (p l j)) := by
    intro l
    rw [map_sub, map_one, map_sum, affineLinearForm2, mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, aeval_X, aeval_C, algebraMap_eq, hCoeffEq11, hqv, map_neg]
    ring
  have hQ : ∏ l, affineLinearForm2 (lam l)⁻¹ (scaleK l) =
      C (∏ l, (lam l)⁻¹) * aeval (fun j => C (r j)⁻¹ * X j) P := by
    rw [hP, map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => hGenericBound l
  have hB : SmallCoeffs O (frobeniusRootMatrix D ρ (∏ l, affineLinearForm2 (lam l)⁻¹ (scaleK l)) +
      C (∑ l, κ l) * ∏ l, affineLinearForm2 (lam l)⁻¹ (scaleK l)) := by
    intro α
    have hCAux8 := hIntegral7 Finset.univ α
    have hcoeff : (∏ l, affineLinearForm2 (lam l)⁻¹ (scaleK l)).coeff α =
        (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) := by
      rw [hQ, coeff_C_mul, coeff_aeval_scaled_vars2]
    rw [coeff_add', coeff_weighted_derivation, coeff_C_mul, hcoeff]
    rw [hcoeff] at hCAux8
    have hnα := hCoeffBound47 α
    rw [← hP] at hnα
    rcases hnα with he | ⟨heH, hAlphaAux8⟩
    · rw [he]; simp
    have hu := prod_mem_and_ch_residue_prod 𝒲 Finset.univ (fun l => (lam l)⁻¹) fun l _ => (inv_mem_and_ch_residue_inv 𝒲 (hSummand l)).1
    have hs := prod_mem_and_ch_residue_prod 𝒲 Finset.univ (fun j => (r j)⁻¹ ^ α j)
      fun j _ => (pow_mem_and_ch_residue_pow 𝒲 (hInvR j) _).1
    have hse := mul_mem_and_ch_residue_mul 𝒲 hs.1 heH
    have hc := mul_mem_and_ch_residue_mul 𝒲 hu.1 hse.1
    have hu0 := ne_zero_of_mem_h 𝒲 hu.1
    have hs0 := ne_zero_of_mem_h 𝒲 hs.1
    have he0 := ne_zero_of_mem_h 𝒲 heH
    have hc0 := ne_zero_of_mem_h 𝒲 hc.1
    have hEst : D (∏ l, (lam l)⁻¹) / ∏ l, (lam l)⁻¹ = -∑ l, D (lam l) / lam l := by
      rw [log_deriv_prod2 D _ _ fun l _ => inv_ne_zero (hLamNonneg l), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => log_deriv_inv4 D (hLamNonneg l)
    have hDs : D (∏ j, (r j)⁻¹ ^ α j) / ∏ j, (r j)⁻¹ ^ α j =
        -∑ j, (α j : Ω) * (D (r j) / r j) := by
      rw [log_deriv_prod2 D _ _ fun j _ => pow_ne_zero _ (inv_ne_zero (hr0 j)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [log_deriv_pow3 D (inv_ne_zero (hr0 j)), log_deriv_inv4 D (hr0 j)]
      ring
    have hDAux2 := log_deriv_mul8 D hu0 (mul_ne_zero hs0 he0)
    rw [log_deriv_mul8 D hs0 he0, hEst, hDs] at hDAux2
    set cc := (∏ l, (lam l)⁻¹) * ((∏ j, (r j)⁻¹ ^ α j) * P.coeff α) with hcc
    have hCoeffBoundD : D cc = cc * (-∑ l, D (lam l) / lam l + (-∑ j, (α j : Ω) * (D (r j) / r j) +
        D (P.coeff α) / P.coeff α)) := by
      rw [← hDAux2]; field_simp
    have hwt : exponentWeight2 ρ α = ∑ j, (α j : Ω) * (D (r j) / r j) - ∑ j, (α j : Ω) * 𝒲.ch (r j) := by
      simp only [exponentWeight2, hρ, mul_sub, Finset.sum_sub_distrib]
    have hκs : ∑ l, κ l = ∑ l, D (lam l) / lam l - ∑ l, 𝒲.ch (lam l) := by
      simp only [hκ, Finset.sum_sub_distrib]
    let IsChartRelation : O := chSubring 𝒲 (P.coeff α) - ∑ j, (α j : O) * chSubring 𝒲 (r j) - ∑ l, chSubring 𝒲 (lam l)
    have hBaseGe : (IsChartRelation : Ω) = 𝒲.ch (P.coeff α) - ∑ j, (α j : Ω) * 𝒲.ch (r j) - ∑ l, 𝒲.ch (lam l) := by
      simp only [IsChartRelation]
      push_cast
      rw [coe_ch_subring 𝒲 heH]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [coe_ch_subring 𝒲 (hr j).1]
      · exact Finset.sum_congr rfl fun l _ => coe_ch_subring 𝒲 (hSummand l)
    have e : D cc + exponentWeight2 ρ α * cc + (∑ l, κ l) * cc =
        cc * (D (P.coeff α) / P.coeff α - 𝒲.ch (P.coeff α)) + cc * IsChartRelation := by
      rw [hCoeffBoundD, hwt, hκs, hBaseGe]
      ring
    rw [e]
    refine Valuation.map_add_lt _ (valuation_mul_lt_one_of_le_of_lt O ((O.valuation_le_one_iff _).2 hCAux8) hAlphaAux8) ?_
    refine valuation_mul_lift_lt_one 𝒲 hCAux8 hc.1 IsChartRelation ?_
    rw [hc.2, hse.2, hu.2, hs.2]
    simp only [IsChartRelation, map_sub, map_sum, map_mul, map_natCast]
    have h1 : ∑ l, chResidue 𝒲 (lam l)⁻¹ = -∑ l, chResidue 𝒲 (lam l) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ => (inv_mem_and_ch_residue_inv 𝒲 (hSummand l)).2
    have h2 : ∑ j, chResidue 𝒲 ((r j)⁻¹ ^ α j) =
        -∑ j, (α j : IsLocalRing.ResidueField O) * chResidue 𝒲 (r j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(pow_mem_and_ch_residue_pow 𝒲 (hInvR j) _).2, (inv_mem_and_ch_residue_inv 𝒲 (hr j).1).2]
      ring
    rw [h1, h2]
    simp only [chResidue]
    ring
  have hF : SmallCoeffs O (∑ l, affineLinearForm2 0 (fun j => scaleK l j * a l j) *
      ∏ k ∈ Finset.univ.erase l, affineLinearForm2 (lam k)⁻¹ (scaleK k)) := by
    have hLeibniz := twisted_deriv_prod D ρ Finset.univ (fun l => affineLinearForm2 (lam l)⁻¹ (scaleK l))
    have hProductAux7 : C (∑ l, κ l) * ∏ l, affineLinearForm2 (lam l)⁻¹ (scaleK l) =
        ∑ l, (C (κ l) * affineLinearForm2 (lam l)⁻¹ (scaleK l)) *
        ∏ k ∈ Finset.univ.erase l, affineLinearForm2 (lam k)⁻¹ (scaleK k) := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun k => affineLinearForm2 (lam k)⁻¹ (scaleK k))
          (Finset.mem_univ l)]
    have e : ∑ l, affineLinearForm2 0 (fun j => scaleK l j * a l j) *
        ∏ k ∈ Finset.univ.erase l, affineLinearForm2 (lam k)⁻¹ (scaleK k) =
        (frobeniusRootMatrix D ρ (∏ l, affineLinearForm2 (lam l)⁻¹ (scaleK l)) + C (∑ l, κ l) * ∏ l, affineLinearForm2 (lam l)⁻¹ (scaleK l)) -
        ∑ l, (frobeniusRootMatrix D ρ (affineLinearForm2 (lam l)⁻¹ (scaleK l)) + C (κ l) * affineLinearForm2 (lam l)⁻¹ (scaleK l) -
          affineLinearForm2 0 (fun j => scaleK l j * a l j)) *
            ∏ k ∈ Finset.univ.erase l, affineLinearForm2 (lam k)⁻¹ (scaleK k) := by
      rw [hLeibniz, hProductAux7, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    exact small_coeffs_sub O hB (small_sum O _ _ fun l _ => small_coeffs_mul_integral O (hA l) (hIntegral7 _))
  have hResidueSum2 : map (IsLocalRing.residue O) (∑ l, AnalyticDiscComparisons l * ∏ k ∈ Finset.univ.erase l, Lower k) = 0 := by
    refine residue_map_eq_zero_of_small O _ ?_
    have : map O.subtype (∑ l, AnalyticDiscComparisons l * ∏ k ∈ Finset.univ.erase l, Lower k) =
        ∑ l, affineLinearForm2 0 (fun j => scaleK l j * a l j) *
          ∏ k ∈ Finset.univ.erase l, affineLinearForm2 (lam k)⁻¹ (scaleK k) := by
      simp only [map_sum, map_mul, map_prod, hLRed, hMapN]
    rw [this]
    exact hF
  have hfin := valuation_sum_lt_one_of_residue_relation S j₀ (fun l => ⟨(lam l)⁻¹, hLamInvMem l⟩) (fun l j => ⟨scaleK l j, hCoeffMem7 l j⟩)
    (fun l j => ⟨a l j, haMemO l j⟩) (fun j => ⟨-(q i j), O.neg_mem _ (hq5 j)⟩) hResidueSum2 ?_ ?_ ?_
  · have e : ∑ l ∈ S, (D (p l j₀) / p l j₀ - 𝒲.ch (p l j₀)) = ∑ l ∈ S, a l j₀ := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hp0 : p l j₀ ≠ 0 := by
        intro h0
        have h1 := hSBound2 l hl j₀
        rw [hqv l j₀, h0, zero_mul, zero_sub, Valuation.map_neg, hqv, ← div_eq_mul_inv, hi] at h1
        exact lt_irrefl _ h1
      rw [ha]
      simp only [hp0, ↓reduceIte]
    rw [e]
    exact hfin
  · change O.valuation (-(q i j₀)) = 1
    rw [Valuation.map_neg, hqv, ← div_eq_mul_inv, hi]
  · intro l hl
    refine ⟨Subtype.ext (by simp [hLamEq3 l hl]), fun j => ?_⟩
    change O.valuation (scaleK l j - -(q i j)) < 1
    rw [hCoeffEq11, hLamEq3 l hl, inv_one, mul_one, show -q l j - -q i j = -(q l j - q i j) by ring,
      Valuation.map_neg]
    exact hSBound2 l hl j
  · intro l hl
    rcases hCases8 l with h1 | ⟨hLarge11, jMax, hjm⟩
    · left
      refine ⟨Subtype.ext (by simp [h1]), fun imported_bound_spec => hl ((hS l).2 fun j => ?_)⟩
      have h2 := imported_bound_spec j
      change O.valuation (scaleK l j - -(q i j)) < 1 at h2
      rw [hCoeffEq11, h1, inv_one, mul_one, hqv, hqv,
        show -(p l j * (r j)⁻¹) - -(p i j * (r j)⁻¹) = -((p l j - p i j) / r j) by ring,
        Valuation.map_neg] at h2
      exact h2
    · right
      exact ⟨hLarge11, jMax, Subtype.ext (by change scaleK l jMax = -1; rw [hCoeffEq11, hjm])⟩

end Main

end ResidueSumStatement

open ResidueSumStatement in
theorem residue_sum_assembly : ResidueSumStatement := by
  intro _ Ω _ _ _ O N n c 𝒲 D p r i j₀ hp hr hi hCoeffBound47
  exact residue_cluster_sum_small 𝒲 D p r i j₀ _ hp hr hi hCoeffBound47 fun l => by simp

end ArithmeticCore.V.AtlasAssembly
