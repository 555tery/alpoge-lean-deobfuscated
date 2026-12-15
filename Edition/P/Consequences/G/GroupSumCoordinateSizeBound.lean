/- Reading edition
Pushes algebraic size bounds forward under ring homomorphisms and injective reindexings,
then bounds the algebraic size of normalized coordinates of a group-law sum over the
combined algebraically independent coordinates.
-/

module
public import P.Consequences.B.BoundedChartArithmetic
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
open MvPolynomial ArithmeticCore.V.Vojta

variable (S : ProductCompatibility) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private theorem algOfSize_map_reindex {τ τ' K F : Type} [CommRing K] [CommRing F] (φ : K →+* F) (e : τ → τ')
    (he : Function.Injective e) {y : τ' → F} {w : τ → K} (hw : ∀ t, φ (w t) = y (e t)) {x : K} {g : ℕ}
    (h : AlgOfSize2 g w x) : AlgOfSize2 g y (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => hH ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective he) (by rw [h0, map_zero])
  · rw [aeval_rename]
    have hc : ((fun o : Option τ' => o.elim (φ x) y) ∘ Option.map e) = fun o : Option τ => φ.toIntAlgHom (o.elim x w) := by
      funext o; cases o <;> simp [hw]
    rw [hc, ← comp_aeval_apply, hz, map_zero]

theorem sum_rep_algOfSize_bound {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) {g : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize g θ)
    (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1)))
    (hDataZ : S.PointOfSize g Z chartIndex4 ζ T₀) (δ : S.G.RationalPoint2 L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hδ : S.PointOfSize g δ o b T) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω)
    (indexedWittVariables : Fin (S.r + 1) → Ω) (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).Has2 indexedWittVariables) (hxo : indexedWittVariables chartIndex4 = 1)
    (hyi : AlgebraicIndependent ℚ (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    let y := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
    (∀ l, AlgOfSize2 (G^[4] g) y (i₀ (ζ l))) ∧ (∀ l, AlgOfSize2 (G^[4] g) y (i₁ (b l))) ∧
      (∀ l, AlgOfSize2 (G^[4] g) y (indexedWittVariables l)) ∧
      ∀ p : MvPolynomial T₀ ℤ, Bounded2 g p → aeval (fun s : T₀ => i₀ (ζ s)) p ≠ 0 →
        AlgOfSize2 (G^[4] g) y (aeval (fun s : T₀ => i₀ (ζ s)) p)⁻¹ := by
  intro y
  have hR : Size2.QuotientClosure G := hT.1.2.1
  have hζ : ∀ l, AlgOfSize2 g y (i₀ (ζ l)) := fun l =>
    algOfSize_map_reindex i₀.toRingHom Sum.inl Sum.inl_injective (fun _ => rfl) (hDataZ.2.2.2 l)
  have hb : ∀ l, AlgOfSize2 g y (i₁ (b l)) := fun l =>
    algOfSize_map_reindex i₁.toRingHom Sum.inr Sum.inr_injective (fun _ => rfl) (hδ.2.2.2 l)
  have h4 : g ≤ G^[4] g := hG.le_growth_iterate 4 g
  refine ⟨fun l => (hζ l).mono h4, fun l => (hb l).mono h4, fun l => ?_, fun p hp hp0 => ?_⟩
  · obtain ⟨-, z, -, hPz, hzs⟩ := ProductCompatibility.exists_chart_add_bounded S hR hG hS hyi
      (S.G.map_has_coords S.homogeneous (i₀.restrictScalars S.k) hDataZ.2.1)
      (S.G.map_has_coords S.homogeneous (i₁.restrictScalars S.k) hδ.2.1) hζ hb
    obtain ⟨u, -, hu⟩ := hPz.exists_finite_approx_smul hxh
    have hxl : ∀ m, indexedWittVariables m = u * z m := fun m => by simpa using congrFun hu m
    have hZero : z chartIndex4 ≠ 0 := fun h => by simpa [h] using (hxl chartIndex4).symm.trans hxo
    have hu' : u = (z chartIndex4)⁻¹ := eq_inv_of_mul_eq_one_left ((hxl chartIndex4).symm.trans hxo)
    have h1 : 1 ≤ G^[3] g := (Nat.le_add_left 1 g).trans (by have := hG.add_le_iterate 3 g; omega)
    have hd := ProductCompatibility.alg_of_size_aeval_div_aeval hR hyi z hzs (a := X l) (b := X chartIndex4) ((bounded_X l).mono h1)
      ((bounded_X chartIndex4).mono h1) (by simpa using hZero)
    rw [hxl, hu', inv_mul_eq_div]
    have e : G^[4] g = G (G^[3] g) := Function.iterate_succ_apply' G 3 g
    rw [e]
    simpa using hd
  · have hGSq : 2 ≤ G g := by have := hG.add_two_le_growth g; omega
    have hy : ∀ i, AlgOfSize2 (G g) y (y i) := fun i =>
      ⟨X none - X (some i), sub_ne_zero.2 fun h => by simpa using X_injective h,
        ((bounded_X _).sub2 (bounded_X _)).mono hGSq, by simp⟩
    have hgLe : g ≤ G g := (hG.lowerTail g).le
    have hNonzero : aeval y (rename Sum.inl p) ≠ 0 := by
      rw [aeval_rename]; exact hp0
    have hd := ProductCompatibility.alg_of_size_aeval_div_aeval hR hyi y hy (a := 1) (b := rename Sum.inl p) (bounded_one _)
      ((hp.rename _).mono hgLe) hNonzero
    rw [aeval_rename, map_one, one_div] at hd
    exact hd.mono (hG.iterate_growth_le_tower (i := 2) (j := 4) (by norm_num) le_rfl)

end ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
