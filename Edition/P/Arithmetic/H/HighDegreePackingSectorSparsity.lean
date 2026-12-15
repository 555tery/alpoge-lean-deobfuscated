/- Reading edition
Combines rational subsector estimates with the irrational direction dichotomy and excludes
exceptional polynomial forms by surjectivity to establish sparsity for high-degree sector
packings.
-/

module
public import P.Arithmetic.S.SectorPackingReductionFramework

@[expose] public section

namespace ArithmeticCore.Deduction2.sourceSectorPacking
open MvPolynomial ArithmeticCore.Deduction2.BinaryValues2

private lemma slope_sector_mono {q α : ℝ} (hq : 0 < q) (hqAux15 : q ≤ α) : slopeSector q ⊆ slopeSector α := by
  rintro z ⟨h0, h1⟩
  have hAtZero : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right hqAux15 hx)⟩

private lemma packing_not_exceptional (hT : DegenerateFormsSparse) (hF : SparseMissesNatural) {f :
    BinaryPolynomial2} {α : ℝ} (hp : PacksSlopeSector f α) :
    ¬ IsCompositeOrQuadraticNorm f := by
  intro ht
  obtain ⟨n, hn⟩ := hF f (hT f ht)
  obtain ⟨z, -, hz⟩ := hp.2.surjOn ⟨n, rfl⟩
  exact hn ⟨z, hz⟩

private lemma sparse_on_rational_subsector (hR : RationalSectorDichotomy) (hC : LineFamilyNotInjective) (hT :
    DegenerateFormsSparse) (hF : SparseMissesNatural)
    {f : BinaryPolynomial2} {α : ℝ} (hp : PacksSlopeSector f α) (hd : 3 ≤ f.totalDegree) {q : ℚ} (hq : 0 < q) (hqAux15 : (q : ℝ) ≤ α) :
    HasPowerSavingCount f (slopeSector q) := by
  have hsub := slope_sector_mono (by exact_mod_cast hq) hqAux15
  rcases hR f q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC f _ h (hp.2.injOn.mono fun z hz => hsub hz)).elim
  · exact absurd h (packing_not_exceptional hT hF hp)
  · refine absurd ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩ hb
    obtain ⟨n, hn⟩ := hp.2.mapsTo (hsub hz)
    rw [← hn]
    exact Nat.cast_nonneg n

theorem high_degree_packing_sparsity : PackingSparsityReduction := by
  intro hL hR hY hC hT hF f α hp hd
  have hα := hp.1
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ :=
      (hY f α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right (packing_not_exceptional hT hF hp)
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, hqLower, hTwoLe7⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans hqLower
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right hqLower hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _
      (sparse_on_rational_subsector hR hC hT hF hp hd (by exact_mod_cast hq) hTwoLe7.le)
      ((hL f).2.1 _ _ hs ((hL f).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have hAtZero : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
    by_cases hz : (z.2 : ℝ) ≤ c
    · refine Or.inr (Or.inr ?_)
      show |z.2| ≤ A
      rw [abs_of_nonneg h0]
      exact_mod_cast hz.trans hA.le
    by_cases hz' : (z.2 : ℝ) ≤ q * z.1
    · exact Or.inl ⟨h0, hz'⟩
    rw [not_le] at hz hz'
    refine Or.inr (Or.inl ⟨?_, hz⟩)
    simp only [Rat.cast_one, Real.rpow_one]
    have e1 : α⁻¹ * z.2 ≤ z.1 := by rwa [inv_mul_le_iff₀ hα]
    have e2 : (q : ℝ) * (z.1 - (α⁻¹ + κ) * z.2) < 0 := by nlinarith
    have e3 : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact sparse_on_rational_subsector hR hC hT hF hp hd (by exact_mod_cast hα) le_rfl

end ArithmeticCore.Deduction2.sourceSectorPacking
