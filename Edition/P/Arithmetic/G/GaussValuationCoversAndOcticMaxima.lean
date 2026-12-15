/- Reading edition
Transfers valuation bounds from covers of Gauss valuations and derives equality of
coordinate maxima and a strict eighth-power difference bound under local hypotheses.
-/

import P.Arithmetic.Z.ZetaTwistMatchedSymmetries

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

section
variable {K F : Type} [NormedField K] [Field F] [Algebra K F] {D : Derivation K F F}
local notation "ι" => algebraMap K F

theorem gauss_valuation_parameter_eq_one {t : F} {w : Valuation F Γ} (hw : w ∈ gaussValuations K t) : w t = 1 := by
  have h := hw.2 Polynomial.X
  simpa using h

theorem bound_of_gauss_valuation_cover {V : Type} (S : V → DirectionalValuationSystem 2 K F D) {t g : F} {c : K}
    (hN : ∀ x, isNormCompatible K (S x).projectedUnitValuation) (hcov : ∀ w ∈ gaussValuations K t, ∃ x,
        (S x).projectedUnitValuation.IsEquiv w)
    (h : ∀ x, (∃ w ∈ gaussValuations K t, (S x).projectedUnitValuation.IsEquiv w) →
        (S x).projectedUnitValuation g ≤ (S x).projectedUnitValuation (ι c)) :
    Le K t g ‖c‖ := by
  intro w hw c' hc'
  obtain ⟨x, hx⟩ := hcov w hw
  have h1 := h x ⟨w, hw, hx⟩
  have h2 : (S x).projectedUnitValuation (ι c) ≤ (S x).projectedUnitValuation (ι c') := ((hN x) c c').2 hc'
  exact (hx g (ι c')).1 (h1.trans h2)

theorem strict_bound_of_finite_gauss_cover {V : Type} [Finite V] (S : V → DirectionalValuationSystem 2 K F D) {t g : F}
    (hN : ∀ x, isNormCompatible K (S x).projectedUnitValuation) (hcov : ∀ w ∈ gaussValuations K t, ∃ x,
        (S x).projectedUnitValuation.IsEquiv w)
    (h : ∀ x, (∃ w ∈ gaussValuations K t, (S x).projectedUnitValuation.IsEquiv w) → (S x).projectedUnitValuation g < 1) :
    StrictLe K t g 1 := by
  choose c hc using fun x => (S x).scale g
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨0, zero_lt_one, fun w hw => ?_⟩
    obtain ⟨x, _⟩ := hcov w hw
    exact (IsEmpty.false x).elim
  · let f : V → ℝ := fun x => if (∃ w ∈ gaussValuations K t, (S x).projectedUnitValuation.IsEquiv w) then ‖c x‖ else 0
    obtain ⟨x0, hx0⟩ := Finite.exists_max f
    refine ⟨f x0, ?_, fun w hw c' hc' => ?_⟩
    · simp only [f]
      split_ifs with hG
      · have h1 := h x0 hG
        rw [hc x0] at h1
        have h5 : ¬ ‖(1:K)‖ ≤ ‖c x0‖ := fun h2 => by
          have h6 := ((hN x0) 1 (c x0)).2 h2
          rw [map_one, map_one] at h6
          exact absurd h1 (not_lt.2 h6)
        simpa using not_le.1 h5
      · exact zero_lt_one
    · obtain ⟨x, hx⟩ := hcov w hw
      have hG : ∃ w ∈ gaussValuations K t, (S x).projectedUnitValuation.IsEquiv w := ⟨w, hw, hx⟩
      have h3 : ‖c x‖ ≤ ‖c'‖ := by
        have h7 := hx0 x
        simp only [f, if_pos hG] at h7
        exact h7.trans hc'
      have h4 : (S x).projectedUnitValuation g ≤ (S x).projectedUnitValuation (ι c') := by rw [hc x]; exact ((hN x) _ _).2 h3
      exact (hx g (ι c')).1 h4

end

section
variable {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)

theorem coord_valuation_le_max (i : Fin 4) : v (a i) ≤ n746359 v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)

theorem exists_coord_valuation_eq_max : ∃ i, v (a i) = n746359 v a := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  exact ⟨i, hi.symm⟩

theorem coord_max_swap_pairs : n746359 v (swapPairs3 a) = n746359 v a := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_coord_valuation_eq_max v (swapPairs3 a)
    rw [← hi]
    fin_cases i <;> simp [swapPairs3] <;> exact coord_valuation_le_max v a _
  · obtain ⟨i, hi⟩ := exists_coord_valuation_eq_max v a
    rw [← hi]
    have e : ∀ j : Fin 4, ∃ k : Fin 4, swapPairs3 a k = a j := fun j => by
      fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨k, hk⟩ := e i
    rw [← hk]
    exact coord_valuation_le_max v _ k

end

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem both_eq_max_of_octic_diff_lt {x y : F} {M : Γ} (hM : M ≠ 0) (hmax : max (v x) (v y) = M)
    (hs : v (x ^ 8 - y ^ 8) < M ^ 8) : v x = M ∧ v y = M := by
  have hx : v x ≤ M := hmax ▸ le_max_left _ _
  have hy : v y ≤ M := hmax ▸ le_max_right _ _
  by_contra hc
  rcases max_choice (v x) (v y) with h | h
  · have hxM : v x = M := h.symm.trans hmax
    have hyAux4 : v y < M := lt_of_le_of_ne hy (fun e => hc ⟨hxM, e⟩)
    have hMulLe33 : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow, hxM]; exact pow_lt_pow_left₀ hyAux4 zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v hMulLe33, map_pow, hxM] at hs
    exact lt_irrefl _ hs
  · have hyAux4 : v y = M := h.symm.trans hmax
    have hxM : v x < M := lt_of_le_of_ne hx (fun e => hc ⟨e, hyAux4⟩)
    have hMulLe33 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, hyAux4]; exact pow_lt_pow_left₀ hxM zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v hMulLe33, map_pow, hyAux4] at hs
    exact lt_irrefl _ hs

theorem octic_sum_sub_lt_of_all_lt {x y z : F} {M : Γ} (hx : v x < M) (hy : v y < M) (hz : v z < M) :
    v (x ^ 8 + y ^ 8 - z ^ 8) < M ^ 8 := by
  have p : ∀ {g : F}, v g < M → v (g ^ 8) < M ^ 8 := fun hg => by
    rw [map_pow]; exact pow_lt_pow_left₀ hg zero_le' (by norm_num)
  exact lt_of_le_of_lt ((v.map_sub _ _).trans (max_le_max (v.map_add _ _) le_rfl))
    (max_lt (max_lt (p hx) (p hy)) (p hz))

theorem valuation_lt_of_pow_eight_lt {x : F} {M : Γ} (h : v (x ^ 8) < M ^ 8) : v x < M := by
  by_contra hc
  have : M ^ 8 ≤ v x ^ 8 := pow_le_pow_left₀ zero_le' (not_lt.1 hc) 8
  rw [map_pow] at h
  exact absurd h (not_lt.2 this)

theorem all_coords_max_and_octic_diff_lt {K : Type} [Field K] [Algebra K F] (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F}
    (hNonzero : ∀ i, a i ≠ 0) (e : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h13 : v (a 1) = v (a 3)) (s : Bool)
    (hR : ExistsOcticWithUniqueSingularRoot.IsAdmissibleBlock D v δ
        (ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic s a)) :
    (∀ i, v (a i) = n746359 v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < n746359 v a ^ 8 := by
  have hle := coord_valuation_le_max v a
  have hM : n746359 v a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (hNonzero 0))) (hle 0))
  have e2 : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -e
  obtain ⟨i0, hiBound3⟩ := exists_coord_valuation_eq_max v a
  have hNotMax01Lt : ¬ max (v (a 0)) (v (a 1)) < n746359 v a := by
    intro h
    have h0 : v (a 0) < n746359 v a := lt_of_le_of_lt (le_max_left _ _) h
    have h1 : v (a 1) < n746359 v a := lt_of_le_of_lt (le_max_right _ _) h
    have h3 : v (a 3) < n746359 v a := h13 ▸ h1
    have h2 : v (a 2) < n746359 v a := valuation_lt_of_pow_eight_lt v (by
      have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]; exact octic_sum_sub_lt_of_all_lt v h0 h3 h1)
    fin_cases i0 <;> simp at hiBound3 <;> simp_all
  have hNotMax23Lt : ¬ max (v (a 2)) (v (a 3)) < n746359 v a := by
    intro h
    have h2 : v (a 2) < n746359 v a := lt_of_le_of_lt (le_max_left _ _) h
    have h3 : v (a 3) < n746359 v a := lt_of_le_of_lt (le_max_right _ _) h
    have h1 : v (a 1) < n746359 v a := h13 ▸ h3
    have h0 : v (a 0) < n746359 v a := valuation_lt_of_pow_eight_lt v (by
      have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]; exact octic_sum_sub_lt_of_all_lt v h1 h2 h3)
    fin_cases i0 <;> simp at hiBound3 <;> simp_all
  have hMax01 : max (v (a 0)) (v (a 1)) = n746359 v a := le_antisymm (max_le (hle 0) (hle 1)) (not_lt.1 hNotMax01Lt)
  have hMax23Norm : max (v (a 2)) (v (a 3)) = n746359 v a := le_antisymm (max_le (hle 2) (hle 3)) (not_lt.1 hNotMax23Lt)
  have fin : v (a 0 ^ 8 - a 1 ^ 8) < n746359 v a ^ 8 → (∀ i, v (a i) = n746359 v a) ∧ v (a 0 ^ 8 - a 1 ^ 8) < n746359 v a ^ 8 := by
    intro h3
    obtain ⟨p0, p1⟩ := both_eq_max_of_octic_diff_lt v hM hMax01 h3
    obtain ⟨p2, hStep16⟩ := both_eq_max_of_octic_diff_lt v hM hMax23Norm (by rw [e2]; exact h3)
    exact ⟨fun i => by fin_cases i <;> assumption, h3⟩
  have hpos : 0 < n746359 v a := zero_lt_iff.2 hM
  have hNormPow8Pos : 0 < n746359 v a ^ 8 := pow_pos hpos 8
  cases s
  · have hs : ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic false a =
      a := by simp [ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic]
    rw [hs] at hR
    unfold ExistsOcticWithUniqueSingularRoot.IsAdmissibleBlock at hR
    split_ifs at hR with hem
    · exact absurd ((div_lt_one₀ hpos).1 (by     simpa [ExistsOcticWithUniqueSingularRoot.e721402] using hem)) hNotMax01Lt
    · apply fin
      have := hR.2.1
      simp only [ExistsOcticWithUniqueSingularRoot.o097893, ExistsOcticWithUniqueSingularRoot.octicDifference] at this
      exact (div_lt_one₀ hNormPow8Pos).1 this
  · have hs : ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic true a =
      swapPairs3 a := by simp [ExistsOcticWithUniqueSingularRoot.homogeneous_vanish_of_generic]
    rw [hs] at hR
    unfold ExistsOcticWithUniqueSingularRoot.IsAdmissibleBlock at hR
    have hA := coord_max_swap_pairs v a
    split_ifs at hR with hem
    · simp only [ExistsOcticWithUniqueSingularRoot.e721402, hA] at hem
      exact absurd ((div_lt_one₀ hpos).1 (by simpa      [swapPairs3] using hem)) hNotMax23Lt
    · apply fin
      have := hR.2.1
      simp only [ExistsOcticWithUniqueSingularRoot.o097893, ExistsOcticWithUniqueSingularRoot.octicDifference, hA] at this
      rw [← e2]
      exact (div_lt_one₀ hNormPow8Pos).1 (by simpa [swapPairs3] using this)

end
end ArithmeticCore.GaussNorm
