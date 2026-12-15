/- Reading edition
Constructs an initial sum-product state with no auxiliary variables and combines level
descent with jump estimates to obtain the matrix descent conclusion.
-/

module
public import P.Vojta.Q.QuantitativeDescentImplications
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
open StatementData NumberField MvPolynomial Module

private theorem bounded_mono107 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bounded_mono107 h hb, hz⟩

private theorem is_exceptional_point_mono3 {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (hV : IsExceptionalPoint g x v) : IsExceptionalPoint g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hlt⟩
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun l _ => Height.zero_le_logHeight₁ (x l))
  gcongr

private def initialSumProductState (σ : Type) [Fintype σ] : SumProductState σ where
  γ := Empty
  U := ∅
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem initial_sum_product_state_size (σ : Type) [Fintype σ] (g : ℕ) : (initialSumProductState σ).Size2 g :=
  ⟨by show Fintype.card Empty ≤ g; rw [Fintype.card_eq_zero]; exact Nat.zero_le g, fun j => j.elim, fun _ =>
      ⟨by simp [initialSumProductState], by simp [initialSumProductState]⟩⟩

private theorem initial_state_height_conductor_bound {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (initialSumProductState σ).FieldInequalityAt (fun j => j.elim) t :=
  ⟨⟨fun i => i.elim, fun _ _ _ => funext fun i => i.elim⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ hWitness _ => funext fun l => hWitness l (Finset.mem_univ l)⟩⟩

private theorem iterate_shifted_iterate_le_jump {G : ℕ → ℕ} (hG : Good G) {g d k : ℕ} (hk : k ≤ g) :
    G^[k + 1] (G^[g] g + d) ≤ jump2 G (g + d) := by
  have h1 : G^[g] g + d ≤ G^[g + 1] (g + d) :=
    hG.val_add_le (hG.iterate_growth_le_tower le_rfl (Nat.le_add_right g d)) ((Nat.le_add_left d g).trans (hG.le_growth_iterate g _))
  refine (hG.iterate_mono_step (k + 1) h1).trans (hG.iterate_le_jump ?_)
  have h2 : (g + d + 1) + (g + d + 1) ≤ G^[2] (g + d) :=
    hG.val_add_le (by rw [Function.iterate_one]; exact hG.lowerTail (g + d))
      (by rw [Function.iterate_one]; exact hG.lowerTail (g + d))
  have h3 : G^[2] (g + d) ≤ G^[99] (g + d) := hG.iterate_growth_le_tower (by norm_num) le_rfl
  omega

private theorem succ_iterate_le_jump {G : ℕ → ℕ} (hG : Good G) {g i : ℕ} (hi : i ≤ g) :
    G^[i + 1] g ≤ jump2 G g :=
  hG.iterate_le_jump (by have := hG.add_le_iterate 99 g; omega)

theorem tangent_exception_of_recursive_step : TangentExceptionOfRecursiveStep := by
  intro G G' hIndexJ level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hT hV hH
  have hG := hIndexJ.1
  have hBaseProductFormula : ∀ b, jump2 G b ≤ G' b := fun b => by simpa using hIndexJ.2 b
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h1
    linarith
  have hσ : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  obtain ⟨E, hE⟩ : ∃ E, E = G^[g] g + finrank ℚ F := ⟨_, rfl⟩
  have hm : ∀ k ≤ g, (G (G^[k] E) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) := fun k hk => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hD) hH
    have : G (G^[k] E) ≤ G' (g + finrank ℚ F) := by
      rw [← Function.iterate_succ_apply' G k E, hE]; exact (iterate_shifted_iterate_le_jump hG hk).trans (hBaseProductFormula _)
    exact_mod_cast this
  have hpos : ∀ k, (0 : ℝ) < G^[k] E := fun k => by
    have := hG.le_growth_iterate k E
    exact_mod_cast (show 0 < G^[k] E by omega)
  have step : ∀ (k i : ℕ) (S : SumProductState σ) (c : S.γ → F), k ≤ g → i + S.T.card ≤ g → S.Size2 (G^[i] g) →
      S.FieldInequalityAt c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional2 (G^[i + 1] g) (x ∘ .inl) ∨ ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G^[i + 1] g) ∧
        S'.FieldInequalityAt c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ 1 / (G^[k] E : ℝ) * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro k i S c hk hi hS hc hcj
    have hgi : g ≤ G^[i] g := hG.le_growth_iterate i g
    have hd' : G^[i] g + finrank ℚ F ≤ G^[k] E :=
      hE ▸ (Nat.add_le_add_right (hG.iterate_growth_le_tower (by omega) le_rfl) _).trans (hG.le_growth_iterate k _)
    have hr : (1 : ℝ) ≤ (G^[k] E : ℕ) * (1 / (G^[k] E : ℝ)) := by rw [mul_one_div_cancel (hpos k).ne']
    rw [Function.iterate_succ_apply']
    exact level (G^[i] g) σ ν ρ S (hcard.trans hgi) (fun l => bounded_mono107 hgi (hρ l)) hS F (G^[k] E) _ hd' hr
      x v c hT hc (is_exceptional_point_mono3 hgi hV) (hm k hk) hcj
  have key : ∀ (k i : ℕ) (S : SumProductState σ) (c : S.γ → F), k ≤ g → S.T.card ≤ k → i + S.T.card ≤ g →
      S.Size2 (G^[i] g) → S.FieldInequalityAt c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional2 (G^[g + 1] g) (x ∘ .inl) := by
    intro k
    induction k with
    | zero =>
      intro i S c hk hT0 hi hS hc hcj
      rcases step 0 i S c hk hi hS hc hcj with h | ⟨S', c', -, -, -, hlt⟩
      · exact exceptional_mono (hG.iterate_growth_le_tower (by omega) le_rfl) h
      · omega
    | succ k ih =>
      intro i S c hk hT2 hi hS hc hcj
      rcases step (k + 1) i S c hk hi hS hc hcj with h | ⟨S', c', hS', hc', hcNormLt, hlt⟩
      · exact exceptional_mono (hG.iterate_growth_le_tower (by omega) le_rfl) h
      refine ih (i + 1) S' c' (by omega) (by omega) (by omega) hS' hc' fun j => ?_
      have hNonzero := (hpos (k + 1)).ne'
      rw [← Function.iterate_succ_apply' G k E]
      calc (G^[k + 1] E : ℝ) * ht (c' j) ≤ (G^[k + 1] E : ℝ) * (1 / (G^[k + 1] E : ℝ) * ∑ l, ht (x l)) :=
            mul_le_mul_of_nonneg_left (hcNormLt j) (hpos _).le
        _ = ∑ l, ht (x l) := by field_simp
  have h0 := key (Fintype.card σ) 0 (initialSumProductState σ) (fun j => j.elim) hσ (by simp [initialSumProductState])
    (by simpa [initialSumProductState] using hσ) (initial_sum_product_state_size σ _)
        (initial_state_height_conductor_bound _) (fun j => j.elim)
  exact exceptional_mono ((succ_iterate_le_jump hG le_rfl).trans (hBaseProductFormula g)) h0

end ArithmeticCore.V.Vojta.QuantitativeMatrixDescent
