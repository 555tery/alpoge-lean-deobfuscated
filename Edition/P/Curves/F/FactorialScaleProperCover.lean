/- Reading edition
Introduces factorial scales eventually divisible by every positive integer along the
hyperfilter, shows filtration levels grow along divisibility, and proves the proper cover
bound by contradiction.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily




def factorialScale2 (k : ℕ) : ℕ+ := ⟨(k + 1).factorial, Nat.factorial_pos _⟩

lemma eventually_dvd_factorialScale (M : ℕ+) :
    ∀ᶠ k in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      (M : ℕ) ∣ (factorialScale2 k : ℕ) := by
  apply Filter.hyperfilter_le_cofinite
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop (M : ℕ)] with k hk
  exact Nat.dvd_factorial M.pos (by omega)

lemma filtration_mono_of_dvd {L : Type} [Field L] {β : ℕ+ → Set L} (hβ : IsHomogeneousGauge β)
    {M N : ℕ+}
    (h : (M : ℕ) ∣ (N : ℕ)) : β M ⊆ β N := by
  obtain ⟨c, hc⟩ := h
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · simp [h0] at hc
    · exact h0
  have hN : N = M * c.toPNat hc0 := PNat.eq (by rw [PNat.mul_coe]; exact hc)
  rw [hN]
  exact hβ.mono _ _

theorem proper_cover_bound_step : ProperCoverBoundStep := by
  intro _ _ hLE hProdAux hLP hSp X _ b _ ι _ U S hU hS
  classical
  by_contra hneg
  have key : ∀ N : ℕ+, ∃ (L : Type) (_ : Field L)
      (p : AlgebraicGeometry.Spec (CommRingCat.of L) ⟶ X) (β : ℕ+ → Set L),
      IsHomogeneousGauge β ∧ ∀ i, ¬ HasValuesInOnOpen p (β N) (U i) (S i) := by
    intro N
    by_contra h
    apply hneg
    refine ⟨N, fun L _ p β hβ => ?_⟩
    by_contra h'
    exact h ⟨L, inferInstance, p, β, hβ, fun i hi => h' ⟨i, hi⟩⟩
  choose L hF p β hβ hnb using key
  let _ : ∀ N, Field (L N) := hF
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let fac := factorialScale2
  obtain ⟨⟨Ω, _, ℓ, hℓ⟩, -⟩ := hLE 𝒰 (fun k => L (fac k))
  obtain ⟨O, hO, hOn⟩ :=
    hProdAux 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => β (fac k)) hℓ (fun k => hβ (fac k))
  have : CompactSpace X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace b
  obtain ⟨q, hSizeEstimate, hqV⟩ := hLP X 𝒰 (fun k => L (fac k)) Ω ℓ (fun k => p (fac k)) hℓ
  obtain ⟨y, hy, hY5⟩ := hSp X b Ω q O hOn
  obtain ⟨i, hi⟩ : ∃ i, y ∈ U i := by
    have : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    exact TopologicalSpace.Opens.mem_iSup.mp this
  have hq5 : pointImage q ∈ U i := hy.mem_open (U i).isOpen hi
  have hf : ∀ f ∈ S i, ∀ᶠ k in (𝒰 : Filter ℕ),
      ∃ z ∈ β (fac k) (fac k), HasValueAt (p (fac k)) f z := by
    intro f hMapLe2
    obtain ⟨z, hEvalMem3, hz⟩ := hY5 f ((hS i).2 f hMapLe2 y hi)
    obtain ⟨w, hw, hwv⟩ := hqV f z hz
    rw [← hw] at hEvalMem3
    obtain ⟨M, hM⟩ := (hO w).1 hEvalMem3
    filter_upwards [hM, hwv, eventually_dvd_factorialScale M] with k h1 h2 h3
    exact ⟨w k, filtration_mono_of_dvd (hβ _) h3 h1, h2⟩
  have imported_bound_spec : ∀ᶠ k in (𝒰 : Filter ℕ),
      ∀ f ∈ S i, ∃ z ∈ β (fac k) (fac k), HasValueAt (p (fac k)) f z :=
    (Filter.eventually_all_finite (hS i).1).2 hf
  obtain ⟨k, hkBound5, hkBound6⟩ := ((hSizeEstimate (U i) hq5).and imported_bound_spec).exists
  exact hnb (fac k) i ⟨hkBound5, hkBound6⟩

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
