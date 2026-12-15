/- Reading edition
Transfers projective level bounds through coordinate restriction and compatible row
transformations, characterizes the empty target case, and derives tangent height bounds.
-/

module
public import P.Vojta.A.AdelicLogTangentHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix ArithmeticCore.One ArithmeticCore.V.AbcCriteria

namespace ProjectiveLevelTransferFacts

theorem sloped_witt_bound_comp {ι ι' : Type} {w : Option Nat.Primes} {ε : ℝ} {x u : ι' → ℚ} (j : ι → ι')
    (h : WittCoeffFiltrationBound2 w ε x u) : WittCoeffFiltrationBound2 w ε (x ∘ j) (u ∘ j) := by
  cases w with
  | none => exact fun l => h (j l)
  | some q =>
    obtain ⟨c, hc, hl⟩ := h
    exact ⟨c, hc, fun l => hl (j l)⟩

theorem place_norm_mul2 (additionLawsExistIff : stages2.ProductFormulaProperties) (w : Option Nat.Primes) (a b : ℚ) :
    placeNorm w (a * b) = placeNorm w a * placeNorm w b := by
  rw [← additionLawsExistIff.1, ← additionLawsExistIff.1, ← additionLawsExistIff.1, map_mul]

theorem place_norm_pos2 (additionLawsExistIff : stages2.ProductFormulaProperties) (w : Option Nat.Primes) {a : ℚ} (ha : a ≠ 0) : 0 < placeNorm w a := by
  rw [← additionLawsExistIff.1]
  exact (stages2.stageFactor w).pos ha

theorem placeNorm_one (w : Option Nat.Primes) : placeNorm w 1 = 1 := by
  cases w <;> simp [placeNorm]

theorem projective_level_transfer (additionLawsExistIff : stages2.ProductFormulaProperties) {ι ι' κ κ' β β' : Type} [Fintype κ] [Fintype κ'] [Fintype β]
    [Fintype β'] [DecidableEq β] [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ)
    (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ) (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ)
    (R : Matrix β' β' ℚ) (e : β' ≃ β) {G G' : ℝ} (hG : G' ≤ G) (hV : V'.submatrix id j = P * V)
    (hU : U'.submatrix id j = Q * V + R * U.submatrix e id) (hR : R.det ≠ 0) (h : DeterminantDecayBound (x' ∘ j) V U G) :
    DeterminantDecayBound x' V' U' G' := by
  obtain ⟨o, ho, hGNonneg, hC⟩ := h
  obtain ⟨hfin, hsum, -⟩ := additionLawsExistIff.2.2 R.det hR
  refine ⟨fun w => o w + Real.log (placeNorm w R.det), (ho.union hfin).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho hfin, hsum, add_zero]
    linarith
  intro w C' C hball
  have hM : (C' * V' + C * U').submatrix id j = (C' * P + C * Q) * V + (C * R) * U.submatrix e id := by
    have h1 : (C' * V' + C * U').submatrix id j = C' * V'.submatrix id j + C * U'.submatrix id j := rfl
    rw [h1, hV, hU]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hE : (C * R).submatrix e.symm e.symm * U = ((C * R) * U.submatrix e id).submatrix e.symm id := by
    rw [← submatrix_mul_equiv (C * R) (U.submatrix e id) e.symm e.symm id]
    congr 1
    ext b l
    simp
  have key : ∀ b, WittCoeffFiltrationBound2 w 1 (x' ∘ j)
      (((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b) := by
    intro b
    have hb := sloped_witt_bound_comp j (hball (e.symm b))
    have hAction4 : ((C' * P + C * Q).submatrix e.symm id * V + (C * R).submatrix e.symm e.symm * U) b =
        (C' * V' + C * U') (e.symm b) ∘ j := by
      rw [hE]
      change (((C' * P + C * Q) * V + (C * R) * U.submatrix e id).submatrix e.symm id) b = _
      rw [← hM]
      rfl
    rw [hAction4]
    exact hb
  have hDetAux4 := hC w _ _ key
  rw [det_submatrix_equiv_self, det_mul, place_norm_mul2 additionLawsExistIff] at hDetAux4
  have hpos := place_norm_pos2 additionLawsExistIff w hR
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact hDetAux4

theorem projective_level_empty_iff {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ) :
    DeterminantDecayBound x V (emptyRowMatrix ι) G ↔ G ≤ 0 := by
  constructor
  · rintro ⟨o, ho, hG, hC⟩
    have hle : ∀ w, o w ≤ 0 := fun w => by
      have h1 := hC w 0 1 (fun a => a.elim)
      rw [det_isEmpty, placeNorm_one, Real.one_le_exp_iff] at h1
      linarith
    rw [finsum_eq_sum_of_support_subset o ho.coe_toFinset.symm.subset] at hG
    exact hG.trans (Finset.sum_nonpos fun w _ => hle w)
  · intro hG
    refine ⟨0, by simp, by simpa using hG, fun w C' C _ => ?_⟩
    rw [det_isEmpty, placeNorm_one]
    simp

theorem tangent_height_of_empty_base_level {ι κ : Type} [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ)
    (h : DeterminantDecayBound x (emptyRowMatrix ι) V G) : HasHeightGap x V G := by
  obtain ⟨o, ho, hG, hC⟩ := h
  have hfin : (Function.support fun q : Nat.Primes => o (some q)).Finite :=
    ho.preimage (Option.some_injective _).injOn
  have hlog : ∀ q : Nat.Primes, 0 < Real.log (q : ℕ) := fun q =>
    Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hrows : ∀ (C : Matrix κ κ ℚ) a, ((0 : Matrix κ Empty ℚ) * emptyRowMatrix ι + C * V) a = (C * V) a := by
    intro C a
    simp
  refine ⟨hfin.toFinset, fun q => o (some q) / Real.log (q : ℕ), o none, fun q hq => ?_, ?_,
    fun C hCNonneg => ⟨fun q hq => ?_, fun hq => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
    simp [hq]
  · rw [finsum_option hfin] at hG
    rw [Finset.sum_congr rfl fun q _ => div_mul_cancel₀ _ (hlog q).ne',
      ← finsum_eq_sum_of_support_subset _ hfin.coe_toFinset.symm.subset]
    linarith
  · have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h1 := hC (some q) 0 C fun a => by rw [hrows]; exact hq a
    change ((padicNorm q C.det : ℚ) : ℝ) ≤ _ at h1
    rw [padicNorm.eq_zpow_of_nonzero hCNonneg, Rat.cast_zpow, Rat.cast_natCast] at h1
    have hqPos2 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h2 := Real.log_le_log (zpow_pos hqPos2 _) h1
    rw [Real.log_zpow, Real.log_exp] at h2
    rw [div_le_iff₀ (hlog q)]
    push_cast at h2
    linarith
  · have h1 := hC none 0 C fun a l => by
      rw [hrows]
      change |(((C * V) a l / x l : ℚ) : ℝ)| ≤ 1
      exact_mod_cast hq a l
    change |((C.det : ℚ) : ℝ)| ≤ _ at h1
    have hpos : 0 < |((C.det : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast hCNonneg)
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_exp] at h2
    linarith

end ProjectiveLevelTransferFacts

open ProjectiveLevelTransferFacts in
theorem projective_level_transfer_facts : ProjectiveLevelTransferFacts := by
  intro additionLawsExistIff
  refine ⟨?_, fun ι κ _ _ x V G => ⟨projective_level_empty_iff x V G, tangent_height_of_empty_base_level x V G⟩⟩
  intro ι ι' κ κ' β β' _ _ _ _ _ _ x' j V U V' U' P Q R e G G' hG hV hU hR h
  exact projective_level_transfer additionLawsExistIff x' j V U V' U' P Q R e hG hV hU hR h

end ArithmeticCore.V.AtlasAssembly
