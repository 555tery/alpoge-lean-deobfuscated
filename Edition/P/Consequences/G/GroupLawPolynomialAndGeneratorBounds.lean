/- Reading edition
Bounds the number of distinct group law polynomials and controls the algebraic sizes of
associated cone generators and inverse evaluations using iterated growth estimates.
-/

module
public import P.Consequences.C.ChartDenominatorSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace GroupLawGeneratorBounds
variable {G : ℕ → ℕ}

theorem alg_of_size_two_coordinate {τ K : Type} [CommRing K] (y : τ → K) (t : τ) : AlgOfSize2 2 y (y t) := by
  have hNonzero : (X none - X (some t) : MvPolynomial (Option τ) ℤ) ≠ 0 :=
    sub_ne_zero.2 fun h => Option.some_ne_none t (X_injective h).symm
  have hb : Bounded2 2 (X none - X (some t) : MvPolynomial (Option τ) ℤ) := (bounded_X none).sub2 (bounded_X (some t))
  have ha : aeval (fun o : Option τ => o.elim (y t) y) (X none - X (some t) : MvPolynomial (Option τ) ℤ) = 0 := by
    rw [map_sub, aeval_X, aeval_X]
    exact sub_self _
  exact ⟨_, hNonzero, hb, ha⟩

theorem map_aeval_int4 {σ K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (v : σ → K)
    (H : MvPolynomial σ ℤ) : f (aeval v H) = aeval (fun s => f (v s)) H := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left,
    RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ K')]
  rfl

theorem alg_of_size_map_reindex {τ τ' K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {w : τ → K} {y : τ' → K'}
    (j : τ → τ') (hj : Function.Injective j) (hy : ∀ t, y (j t) = f (w t)) {g : ℕ} {x : K}
    (h : AlgOfSize2 g w x) : AlgOfSize2 g y (f x) := by
  obtain ⟨H, hHNonneg, hErrorBound, hEstimate11⟩ := h
  have h1 : rename (Option.map j) H ≠ 0 := fun h0 =>
    hHNonneg (rename_injective _ (Option.map_injective hj) (h0.trans (map_zero _).symm))
  have e : ((fun o : Option τ' => o.elim (f x) y) ∘ Option.map j) = fun o => f (o.elim x w) := by
    funext o
    cases o
    · rfl
    · exact hy _
  have h2 : aeval (fun o : Option τ' => o.elim (f x) y) (rename (Option.map j) H) = 0 := by
    rw [aeval_rename, e, ← map_aeval_int4, hEstimate11, map_zero]
  exact ⟨_, h1, hErrorBound.rename _, h2⟩

theorem alg_of_size_of_bounded_int_root {τ k K : Type} [Field k] [CommRing K] [Algebra k K] (y : τ → K) {θ : k} {g : ℕ}
    {μ : MvPolynomial Unit ℤ} (hμ0 : μ ≠ 0) (hSpan5 : Bounded2 g μ) (hAtPoint3 : aeval (fun _ => θ) μ = 0) :
    AlgOfSize2 g y (algebraMap k K θ) := by
  have h1 : rename (fun _ : Unit => (none : Option τ)) μ ≠ 0 := fun h0 =>
    hμ0 (rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm))
  have h2 : aeval (fun o : Option τ => o.elim (algebraMap k K θ) y) (rename (fun _ : Unit => (none : Option τ)) μ) = 0 := by
    rw [aeval_rename]
    exact (map_aeval_int4 (algebraMap k K) (fun _ => θ) μ).symm.trans (by rw [hAtPoint3, map_zero])
  exact ⟨_, h1, hSpan5.rename _, h2⟩

theorem aeval_aeval_option_int {σ k K : Type} [Field k] [CommRing K] [Algebra k K] (θ : k) (v : σ → K)
    (q : MvPolynomial (Option σ) ℤ) :
    aeval v (aeval (fun o : Option σ => o.elim (C θ) X) q) = aeval (fun o => o.elim (algebraMap k K θ) v) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem iterate_growth_mono_in_count (hG : Good G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  ValuativeChartBound.iterate_le_iterate_of_le6 hG g h

theorem three_mul_add_four_le_growth (hG : Good G) (c : ℕ) : 3 * c + 4 ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 c]

theorem pow_pow_le_growth_iterate_three (hG : Good G) (g m : ℕ) (hm : m ≤ 2 * g + 1) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G^[3] g := by
  have hgg : g < G g := ValuativeChartBound.lt_growth hG g
  have hGLePow : G g < G (G g) := ValuativeChartBound.lt_growth hG _
  have h1 : 2 ^ (g + 1) + 1 ≤ G g := by
    have h2 : 2 ^ (g + 1) ≤ (g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
    have h3 : (g + 2) ^ (g + 1) < (g + 2) ^ (g + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have := hG.2 g
    omega
  have h2 : (g + 1) ^ m ≤ G (G g) := by
    have h4 : 2 * g + 1 ≤ G g := by have := three_mul_add_four_le_growth hG g; omega
    calc (g + 1) ^ m ≤ (2 * g + 3) ^ (2 * g + 3) :=
          (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (2 * g + 1) := hG.2 _
      _ ≤ G (G g) := hG.1 h4
  calc (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G g ^ G (G g) :=
        (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
    _ ≤ (G (G g) + 2) ^ (G (G g) + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G (G g)) := hG.2 _

open Classical in
def lawPolynomials (S : ProductCompatibility) : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :=
  Finset.univ.image fun p : Fin S.G.n × Fin (S.r + 1) => S.G.law p.1 p.2

open Classical in
theorem law_mem_law_polynomials (S : ProductCompatibility) (j : Fin S.G.n) (l : Fin (S.r + 1)) : S.G.law j l ∈ lawPolynomials S :=
  Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩

theorem card_law_polynomials_le (hG : Good G) (S : ProductCompatibility) {g : ℕ} {θ : S.k} (hL : S.G.LawsOfSize2 g θ)
    (hr : S.r + 1 ≤ g) : (lawPolynomials S).card ≤ G^[3] g := by
  classical
  obtain ⟨s, hs, hcard⟩ := exists_finset_bounded_polynomials2 (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) g
  have hsub : lawPolynomials S ⊆ s.image fun q => aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    exact Finset.mem_image.2 ⟨q, hs q hq, e⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard.trans (pow_pow_le_growth_iterate_three hG g _ ?_)))
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

theorem growth_apply_iterate (n g : ℕ) : G (G^[n] g) = G^[n + 1] g := (Function.iterate_succ_apply' G n g).symm

theorem cone_generators_and_inverse_bounds (hBox11 : Size2.BoxEstimates G) (hG : Good G) (S : ProductCompatibility) {g : ℕ} {θ : S.k} (hL : S.G.LawsOfSize2 g θ)
    (hr : S.r + 1 ≤ g) (E : IndependentParameterField) [Algebra S.k E.K] (hτ : Fintype.card E.τ ≤ G g) {X₀ Y₀ : Fin (S.r + 1) → E.K}
    (hθ : AlgOfSize2 g E.y (algebraMap S.k E.K θ)) (hX : ∀ l, AlgOfSize2 (G^[4] g) E.y (X₀ l))
    (hY : ∀ l, AlgOfSize2 (G^[4] g) E.y (Y₀ l)) (b b' : Fin (S.r + 1)) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ lawPolynomials S) :
    E.StructuralData (G^[8] g) (chartRatioValues S θ (lawPolynomials S) X₀ Y₀ b b' (aeval (Sum.elim X₀ Y₀) d₀)) ∧
      AlgOfSize2 (G^[8] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
  classical
  have hA := hBox11.arithmetic
  have hgLe : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_growth_mono_in_count hG g h
  have hIterBound2 : g ≤ G^[4] g := le_trans (by omega) (ValuativeChartBound.add_le_iterate hG g 4)
  have hDistEq : ∀ d ∈ lawPolynomials S, AlgOfSize2 (G^[5] g) E.y (aeval (Sum.elim X₀ Y₀) d) := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    rw [← e, aeval_aeval_option_int]
    have hw : ∀ o, AlgOfSize2 (G^[4] g) E.y
        ((fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) o) := by
      rintro (_ | (l | l))
      · exact hθ.mono hIterBound2
      · exact hX l
      · exact hY l
    have := (hBox11.independence E (G^[4] g) (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)))).1 _
      (aeval (fun o => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) q) hw
      ⟨q, 1, hq.mono hIterBound2, bounded_one _, by simp, by simp⟩
    rwa [growth_apply_iterate (G := G)] at this
  have hinv : AlgOfSize2 (G^[6] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
    have := Size2.ArithmeticSizeBounds.inv2 hA (hDistEq d₀ hd₀)
    rwa [growth_apply_iterate (G := G)] at this
  have hcard : (lawPolynomials S).card ≤ G^[3] g := card_law_polynomials_le hG S hL hr
  have hThreeLtFour : 3 * G^[3] g + 4 ≤ G^[4] g := by
    have := three_mul_add_four_le_growth hG (G^[3] g)
    rwa [growth_apply_iterate (G := G)] at this
  have hg3 : g ≤ G^[3] g := le_trans (by omega) (ValuativeChartBound.add_le_iterate hG g 3)
  refine ⟨⟨hτ.trans (hgLe (i := 1) (by omega)), ?_, ?_⟩, hinv.mono (hgLe (by omega))⟩
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe]
    have := hgLe (i := 4) (j := 8) (by omega)
    omega
  · rintro (_ | _ | l | (_ | _) | d)
    · exact (hDistEq d₀ hd₀).mono (hgLe (by omega))
    · exact hθ.mono (hIterBound2.trans (hgLe (by omega)))
    · rcases l with l | l
      · exact (hX l).mono (hgLe (by omega))
      · exact (hY l).mono (hgLe (by omega))
    · have := Size2.ArithmeticSizeBounds.inv2 hA (hY b')
      rw [growth_apply_iterate (G := G)] at this
      exact this.mono (hgLe (by omega))
    · have := Size2.ArithmeticSizeBounds.inv2 hA (hX b)
      rw [growth_apply_iterate (G := G)] at this
      exact this.mono (hgLe (by omega))
    · have := (hA E (G^[6] g) _ _ ((hDistEq d.1 d.2).mono (hgLe (by omega))) hinv).2.1
      rw [growth_apply_iterate (G := G)] at this
      simp only [chartRatioValues, div_eq_mul_inv]
      exact this.mono (hgLe (by omega))

end GroupLawGeneratorBounds
end ArithmeticResults.LogCotangent2
