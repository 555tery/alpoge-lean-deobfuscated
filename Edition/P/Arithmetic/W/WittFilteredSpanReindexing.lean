/- Reading edition
Shows that reindexing Witt coordinates preserves unit weights and polynomial weight
bounds, then derives monotonicity of filtered spans under reindexing and enlargement of
the bound.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework

noncomputable section
namespace ArithmeticCore.FixedDegree2.FilteredSpanReindexMono
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
    ArithmeticCore.FixedDegree2

variable {p : ℕ} [Fact p.Prime]

def reindexWittCoord3 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : CoordIndex fun _ : κ' => n) : CoordIndex fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem indexWeight_mapDomain_reindex {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : WittMultiIndex fun _ : κ' => n) :
    indexWeight p (1 : κ → ℝ) (Finsupp.mapDomain (reindexWittCoord3 n f) a) = indexWeight p 1 a := by
  unfold indexWeight
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h := fun (i : CoordIndex fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * coordWeight p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem rename_mem_weight_at_most_of_le {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : CoordPolynomial R fun _ : κ' => n} (hP : P ∈ weightAtMost p (fun _ : κ' => n) R 1 γ) :
    rename (reindexWittCoord3 n f) P ∈ weightAtMost p (fun _ : κ => n) R 1 γ' := by
  rw [mem_weightAtMost_iff] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [indexWeight_mapDomain_reindex]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem rename_mem_weight_at_least4 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ} {P : CoordPolynomial R fun _ : κ' => n}
    (hP : P ∈ weightAtLeast p (fun _ : κ' => n) R 1 γ) : rename (reindexWittCoord3 n f) P ∈ weightAtLeast p (fun _ : κ => n) R 1 γ := by
  rw [mem_weightedDegGeOne] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [indexWeight_mapDomain_reindex]
  exact hP u (mem_support_iff.2 hu)

end FilteredSpanReindexMono

open MvPolynomial

theorem filtered_span_reindex_mono : FilteredSpanReindexMono := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (FilteredSpanReindexMono.reindexWittCoord3 n e) P,
    ⟨FilteredSpanReindexMono.rename_mem_weight_at_least4 e hP.1, FilteredSpanReindexMono.rename_mem_weight_at_most_of_le e
        (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end ArithmeticCore.FixedDegree2
