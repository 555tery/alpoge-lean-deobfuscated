/- Reading edition
Shows dividing by a coordinate of maximal valuation lands in the valuation ring, deduces
partner forms are valuatively integral, and assembles valuative forms of low degree
sections.
-/

import P.Hyperbolicity.R.RegularDifferentialWedgeSums

noncomputable section

open ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2

namespace ValuativeForms

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem div_max_valuation_mem {O : ValuationSubring K} {ι : Type} {x : ι → K} {b : ι} (hb : x b ≠ 0)
    (hmax : ∀ a, O.valuation (x a) ≤ O.valuation (x b)) (a : ι) : x a / x b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hb)]
  exact hmax a

variable [CharZero k] {ξ : Fin n → K} {D : Fin n → Derivation k K K}

theorem partner_form_valuative (hξ : IsTranscendenceBasis k ξ)
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    {M : ℕ} {x : Fin M → K} (hx : ∀ b, x b ≠ 0) (L : Fin M → (Fin (n + 1) → Fin M) → k)
    {O : ValuationSubring K} (hO : ∀ a : k, algebraMap k K a ∈ O) {b : Fin M}
    (hmax : ∀ a, O.valuation (x a) ≤ O.valuation (x b)) :
    isRegularWedgeSum k n (O : Set K) ((partner_orientation_spec (fun a α => algebraMap k K (L a α)) x (derivationFrame x D) /
      x b ^ (n + 2)) • wedgeD2 k n ξ) := by
  have hy := div_max_valuation_mem (hx b) hmax
  have e : partner_orientation_spec (fun a α => algebraMap k K (L a α)) x (derivationFrame x D) / x b ^ (n + 2) =
      ∑ a, ∑ α, (algebraMap k K (L a α) * (x a / x b)) *
        columnMinor (derivationFrame (fun i => x i / x b) D) α := by
    unfold partner_orientation_spec
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [minorDet_eq_pow_mul_dehomogenized x D b (hx b) α]
    field_simp [hx b]
    ring
  rw [e, Finset.sum_smul]
  refine regular_wedge_sum_finset_sum _ _ fun a _ => ?_
  rw [Finset.sum_smul]
  refine regular_wedge_sum_finset_sum _ _ fun α _ => ?_
  rw [mul_smul, frame_minor_smul_wedgeD_eq_sum hξ hD]
  refine isRegularWedgeSum.smul (mul_mem (hO _) (hy a)) (regular_wedge_sum_finset_sum _ _ fun c _ => ?_)
  exact isRegularWedgeSum.smul (mul_mem (pow_mem (neg_mem (one_mem O)) _) (hy _))
    (regular_wedge_sum_wedgeD fun i => hy _)

end ValuativeForms

open ValuativeForms

theorem low_degree_section_valuative : ValuativeFormsOfLowDegreeSection := by
  intro k K _ _ _ _ n Y ξ D l ζ hN m j s hjm hs hS
  obtain ⟨hξ, hD, hζ, hNondeg, -⟩ := hN
  set T : PluriForm2 k K n m := PiTensorProduct.tprod K fun _ : Fin m => wedgeD2 k n ξ with hT
  set e : Fin (n + 1) → K := Fin.cons 1 ξ with he
  refine ⟨⟨ξ, hξ⟩, m, fun i => (s * e i * ζ ^ m) • T, ⟨?_, ξ, hξ.1, fun i => ?_⟩, fun i O hO => ?_⟩
  · exact smul_ne_zero (mul_ne_zero (mul_ne_zero hs (by simp [he])) (pow_ne_zero _ hζ))
      (tensor_pow_wedgeD_basis_ne_zero hξ m)
  · simp only [he, Fin.cons_succ, Fin.cons_zero, smul_smul]
    congr 1
    ring
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (Y.x b)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (e i)
  have hBase4 : 1 ≤ O.valuation (e i₀) := by simpa [he] using hi₀ 0
  have hNonzero : e i₀ ≠ 0 := fun h => by simp [h] at hBase4
  have hxb := Y.x_ne b
  have hW : isRegularWedgeSum k n (O : Set K) ((e i₀ * ζ / Y.x b ^ (n + 2)) • wedgeD2 k n ξ) := by
    have h := partner_form_valuative hξ hD Y.x_ne (l i₀) hO hb
    rw [hNondeg i₀] at h
    exact h
  have hd : s * Y.x b ^ ((n + 2) * m) * e i / e i₀ ^ m ∈ O := by
    obtain ⟨i', hi'⟩ := hS b O hO
    have hpos : 0 < O.valuation (e i₀ ^ m) := by
      rw [map_pow]
      exact pow_pos (lt_of_lt_of_le zero_lt_one hBase4) m
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos, map_mul]
    calc O.valuation (s * Y.x b ^ ((n + 2) * m)) * O.valuation (e i)
        ≤ O.valuation (e i₀) ^ j * O.valuation (e i₀) := by
          refine mul_le_mul' (hi'.trans ?_) (hi₀ i)
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hi₀ i') j
      _ = O.valuation (e i₀) ^ (j + 1) := (pow_succ _ _).symm
      _ ≤ O.valuation (e i₀) ^ m := pow_le_pow_right₀ hBase4 hjm
      _ = O.valuation (e i₀ ^ m) := (map_pow _ _ _).symm
  have hω : (s * e i * ζ ^ m) • T = (s * Y.x b ^ ((n + 2) * m) * e i / e i₀ ^ m) •
      (PiTensorProduct.tprod K fun _ : Fin m => (e i₀ * ζ / Y.x b ^ (n + 2)) • wedgeD2 k n ξ :
        PluriForm2 k K n m) := by
    have hPowBound8 := (PiTensorProduct.tprod K).map_smul_univ
      (fun _ : Fin m => e i₀ * ζ / Y.x b ^ (n + 2)) fun _ => wedgeD2 k n ξ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hPowBound8
    rw [hPowBound8, hT, smul_smul]
    congr 1
    have hX : Y.x b ^ (n + 2) ≠ 0 := pow_ne_zero _ hxb
    rw [pow_mul, div_pow, mul_pow]
    generalize Y.x b ^ (n + 2) = X at hX ⊢
    field_simp
  change IsRegularOn2 k n m (O : Set K) ((s * e i * ζ ^ m) • T)
  rw [hω]
  exact regular_smul_tensor_pow_of_wedge_sum hd hW

end ArithmeticCore.Hyperbolic2
