/- Reading edition
Proves at most four Cartan normalizer elements satisfy a nontrivial linear relation
between first-column entries, by bounding conic–line intersections and quadratic roots
over 𝔽ₚ.
-/

module
public import P.Arithmetic.C.CartanAndIsotropicStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Matrix Polynomial
open scoped MatrixGroups

private lemma quadratic_roots_card_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (α β γ : F) (h : ¬(α = 0 ∧ β = 0 ∧ γ = 0)) :
    (Finset.univ.filter fun t : F => α * t ^ 2 + β * t + γ = 0).card ≤ 2 := by
  set P : F[X] := C α * X ^ 2 + C β * X + C γ with hP
  have hP0 : P ≠ 0 := by
    intro h0
    apply h
    have h2 := congrArg (fun P : F[X] => P.coeff 2) h0
    have h1 := congrArg (fun P : F[X] => P.coeff 1) h0
    have hAtZero := congrArg (fun P : F[X] => P.coeff 0) h0
    simp [hP, coeff_X, coeff_C] at h2 h1 hAtZero
    exact ⟨h2, h1, hAtZero⟩
  calc (Finset.univ.filter fun t : F => α * t ^ 2 + β * t + γ = 0).card
      ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
        simp [hP, ht]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ ≤ 2 := natDegree_quadratic_le

private lemma conic_line_intersection_card_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (j₀ j₁ j₂ k a b c : F) (hD : j₀ ^ 2 + j₁ * j₂ ≠ 0) (hk : k ≠ 0)
    (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (Finset.univ.filter fun v : F × F =>
      -j₂ * v.1 ^ 2 + 2 * j₀ * v.1 * v.2 + j₁ * v.2 ^ 2 = k ∧ a * v.1 + b = c * v.2).card ≤ 2 := by
  by_cases hc : c = 0
  · by_cases ha : a = 0
    · have hb : b ≠ 0 := by tauto
      have : (Finset.univ.filter fun v : F × F =>
          -j₂ * v.1 ^ 2 + 2 * j₀ * v.1 * v.2 + j₁ * v.2 ^ 2 = k ∧ a * v.1 + b = c * v.2) = ∅ := by
        ext v
        simp [ha, hc, hb]
      rw [this, Finset.card_empty]
      exact Nat.zero_le 2
    refine le_trans (Finset.card_le_card_of_injOn (fun v : F × F => v.2) ?_ ?_)
      (quadratic_roots_card_le_two (j₁ * a ^ 2) (-2 * j₀ * a * b) (-j₂ * b ^ 2 - k * a ^ 2) ?_)
    · intro v hWitness
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hWitness ⊢
      obtain ⟨hq, hl⟩ := hWitness
      rw [hc, zero_mul] at hl
      linear_combination a ^ 2 * hq + (-j₂ * (b - a * v.1) - 2 * j₀ * a * v.2) * hl
    · intro v hWitness w hw hvw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hWitness hw
      have h1 : a * v.1 = a * w.1 := by
        have := hWitness.2; have := hw.2; rw [hc] at *; linear_combination hWitness.2 - hw.2
      exact Prod.ext (mul_left_cancel₀ ha h1) hvw
    · rintro ⟨hα, hβ, hγ⟩
      by_cases hb : b = 0
      · subst hb
        exact hk (by simpa [ha] using hγ)
      · have hjZero : j₀ = 0 := by
          have : (2 * a * b) * j₀ = 0 := by linear_combination -hβ
          exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero h2 ha) hb)
        have hj₁ : j₁ = 0 := (mul_eq_zero.1 hα).resolve_right (pow_ne_zero 2 ha)
        exact hD (by simp [hjZero, hj₁])
  · refine le_trans (Finset.card_le_card_of_injOn (fun v : F × F => v.1) ?_ ?_)
      (quadratic_roots_card_le_two (-j₂ * c ^ 2 + 2 * j₀ * a * c + j₁ * a ^ 2)
        (2 * j₀ * b * c + 2 * j₁ * a * b) (j₁ * b ^ 2 - k * c ^ 2) ?_)
    · intro v hWitness
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hWitness ⊢
      obtain ⟨hq, hl⟩ := hWitness
      linear_combination c ^ 2 * hq + (2 * j₀ * c * v.1 + j₁ * (a * v.1 + b + c * v.2)) * hl
    · intro v hWitness w hw hvw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hWitness hw
      have h1 : c * v.2 = c * w.2 := by
        rw [← hWitness.2, ← hw.2]; simp only at hvw; rw [hvw]
      exact Prod.ext hvw (mul_left_cancel₀ hc h1)
    · rintro ⟨hα, hβ, hγ⟩
      by_cases hb : b = 0
      · subst hb
        exact hk (by simpa [hc] using hγ)
      · have hl : j₀ * c + j₁ * a = 0 := by
          have : (2 * b) * (j₀ * c + j₁ * a) = 0 := by linear_combination hβ
          exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h2 hb)
        have : (j₀ ^ 2 + j₁ * j₂) * c ^ 2 = 0 := by
          linear_combination (-j₁) * hα + (j₀ * c + j₁ * a) * hl
        exact mul_ne_zero hD (pow_ne_zero 2 hc) this

private lemma commute_entries {F : Type*} [CommRing F] {g J : Matrix (Fin 2) (Fin 2) F}
    (h : g * J = J * g) :
    g 0 0 * J 0 0 + g 0 1 * J 1 0 = J 0 0 * g 0 0 + J 0 1 * g 1 0 ∧
      g 1 0 * J 0 0 + g 1 1 * J 1 0 = J 1 0 * g 0 0 + J 1 1 * g 1 0 := by
  have hZeroAux := congrFun (congrFun h 0) 0
  have hAux2 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hZeroAux hAux2
  exact ⟨hZeroAux, hAux2⟩

private lemma anticommute_entries {F : Type*} [CommRing F] {g J : Matrix (Fin 2) (Fin 2) F}
    (h : g * J = -(J * g)) :
    g 0 0 * J 0 0 + g 0 1 * J 1 0 = -(J 0 0 * g 0 0 + J 0 1 * g 1 0) ∧
      g 1 0 * J 0 0 + g 1 1 * J 1 0 = -(J 1 0 * g 0 0 + J 1 1 * g 1 0) := by
  have hZeroAux := congrFun (congrFun h 0) 0
  have hAux2 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at hZeroAux hAux2
  exact ⟨hZeroAux, hAux2⟩

theorem cartan_normalizer_line_fiber_bound : CartanNormalizerLineFiberBound := by
  intro p _ hp J hStepError hDetAux4 hAux2 a b c habc
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have hEleven : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at hStepError
    linear_combination hStepError
  have hD : J 0 0 ^ 2 + J 0 1 * J 1 0 ≠ 0 := by
    intro h
    apply hDetAux4
    rw [Matrix.det_fin_two, hEleven]
    linear_combination -h
  have hgDet2 : ∀ g : SL(2, ZMod p), g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := fun g => by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  set line : SL(2, ZMod p) → Prop := fun g => a * g 0 0 + b = c * g 1 0 with hSAux
  have hA : (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = J * g.1 ∧ line g).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun g : SL(2, ZMod p) => (g 0 0, g 1 0)) ?_ ?_)
      (conic_line_intersection_card_le_two h2 (J 0 0) (J 0 1) (J 1 0) (-J 1 0) a b c hD (neg_ne_zero.2 hAux2) habc)
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hSAux] at hg ⊢
      obtain ⟨hTopLeft, hEntry2⟩ := commute_entries hg.1
      rw [hEleven] at hEntry2
      refine ⟨?_, hg.2⟩
      linear_combination g 0 0 * hEntry2 - g 1 0 * hTopLeft - J 1 0 * hgDet2 g
    · intro g hg g' hg' hgg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
      simp only [Prod.mk.injEq] at hgg
      obtain ⟨hTopLeft, hEntry2⟩ := commute_entries hg.1
      obtain ⟨hTopLeftEq4, hBottomLeft2⟩ := commute_entries hg'.1
      have hPair2 : g 0 1 = g' 0 1 := mul_right_cancel₀ hAux2 (by
        linear_combination hTopLeft - hTopLeftEq4 + J 0 1 * hgg.2)
      have hEntry11 : g 1 1 = g' 1 1 := mul_right_cancel₀ hAux2 (by
        linear_combination hEntry2 - hBottomLeft2 + J 1 0 * hgg.1 + (J 1 1 - J 0 0) * hgg.2)
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j
      exacts [hgg.1, hPair2, hgg.2, hEntry11]
  have hB : (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = -(J * g.1) ∧ line g).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun g : SL(2, ZMod p) => (g 0 0, g 1 0)) ?_ ?_)
      (conic_line_intersection_card_le_two h2 (J 0 0) (J 0 1) (J 1 0) (J 1 0) a b c hD hAux2 habc)
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, hSAux] at hg ⊢
      obtain ⟨hTopLeft, hEntry2⟩ := anticommute_entries hg.1
      rw [hEleven] at hEntry2
      refine ⟨?_, hg.2⟩
      linear_combination J 1 0 * hgDet2 g - g 0 0 * hEntry2 + g 1 0 * hTopLeft
    · intro g hg g' hg' hgg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
      simp only [Prod.mk.injEq] at hgg
      obtain ⟨hTopLeft, hEntry2⟩ := anticommute_entries hg.1
      obtain ⟨hTopLeftEq4, hBottomLeft2⟩ := anticommute_entries hg'.1
      have hPair2 : g 0 1 = g' 0 1 := mul_right_cancel₀ hAux2 (by
        linear_combination hTopLeft - hTopLeftEq4 - 2 * J 0 0 * hgg.1 - J 0 1 * hgg.2)
      have hEntry11 : g 1 1 = g' 1 1 := mul_right_cancel₀ hAux2 (by
        linear_combination hEntry2 - hBottomLeft2 - J 1 0 * hgg.1 - (J 1 1 + J 0 0) * hgg.2)
      refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j
      exacts [hgg.1, hPair2, hgg.2, hEntry11]
  calc ((cartanNormalizer J).filter fun g => a * g 0 0 + b = c * g 1 0).card
      ≤ ((Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = J * g.1 ∧ line g) ∪
          (Finset.univ.filter fun g : SL(2, ZMod p) => g.1 * J = -(J * g.1) ∧ line g)).card := by
        apply Finset.card_le_card
        intro g hg
        simp only [cartanNormalizer, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hSAux]
        tauto
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 4 := by omega

end ArithmeticCore.ExtendedVars.RationalPlaces
