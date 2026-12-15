/- Reading edition
Combines frame improvement hypotheses with size estimates for logarithmic Jacobians and
finite place bounds for factorials to derive a field frame bound.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial NumberField Module Real ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

private lemma bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma algOfSize_mono51 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono h hb, he⟩

private lemma is_frame_mono {n : ℕ} {X : DifferentialField n} {g g' : ℕ} {u : Fin n → X.K} (h : g ≤ g') (hu : X.IsFrame2 g u) :
    X.IsFrame2 g' u :=
  ⟨fun l => algOfSize_mono51 h (hu.1 l), hu.2⟩

private lemma generic_sequence_antitone3 {n : ℕ} {X : DifferentialField n} {E : Type} [Field E] {z :
    ScaledPoint X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.ContainsElementsOfSize z e') : X.ContainsElementsOfSize z e :=
  fun f hf => hz f (algOfSize_mono51 h hf)

private lemma self_le_apply11 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private lemma iterate_le_iterate9 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (self_le_apply11 hG) h b

private lemma natCast_le_one6 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (k : ℕ) :
    v (k : E) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (v.add_le _ _).trans (max_le ih (by simp))

private lemma factorial_unit_of_le {E : Type} [Field E] [NumberField E] (v : FinitePlace E) {k N : ℕ}
    (h : k ≤ N) (hN : v (N.factorial : E) = 1) : v (k.factorial : E) = 1 := by
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
  rw [hq, Nat.cast_mul, map_mul] at hN
  have h1 := natCast_le_one6 v k.factorial
  have h2 := natCast_le_one6 v q
  have h0 : 0 ≤ v (k.factorial : E) := apply_nonneg v _
  have hAtZero : 0 ≤ v (q : E) := apply_nonneg v _
  exact le_antisymm h1 (by nlinarith)

private lemma ScaledPoint.val_mul38 {K F : Type} [Field K] [Field F] (z : ScaledPoint K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  unfold ScaledPoint.val
  simp only [hx, hy, z.A.mul_mem hx hy, ↓reduceDIte]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma algOfSize_det {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G) {n : ℕ} (X : DifferentialField n) {g : ℕ}
    (hn : n ≤ g) {u : Fin n → X.K} (hu : ∀ l, AlgOfSize2 g X.τ (u l)) :
    AlgOfSize2 (G^[4] g) X.τ (placeVolumeSum X.D u) := by
  obtain ⟨hMAux8, hR, -, -, -, -, -, hD, -⟩ := hS
  let B : IndependentParameterField := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hg := self_le_apply11 hG
  have hEntryBound : ∀ a i, AlgOfSize2 (G (G (G g))) X.τ (X.D a (u i) / u i) := by
    intro a i
    have hFrameCond : B.StructuralData (G g) (fun l => X.D a (B.y l)) := by
      refine ⟨?_, ?_, fun l => ?_⟩
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show AlgOfSize2 (G g) X.τ (X.D a (X.τ l))
        rw [X.dual a l]
        split_ifs
        · exact_mod_cast (hMAux8 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
        · exact_mod_cast (hMAux8 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 0 (by simp)
    have h1 : AlgOfSize2 (G (G g)) X.τ (X.D a (u i)) :=
      hD B (G g) (X.D a) (u i) hFrameCond (algOfSize_mono51 (hg g) (hu i))
    have h2 : AlgOfSize2 (G g) X.τ (u i)⁻¹ := (hMAux8 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (hMAux8 B (G (G g)) _ _ h1 (algOfSize_mono51 (hg (G g)) h2)).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G (G g)) := by
    simpa using hn.trans ((hg g).trans ((hg (G g)).trans (hg (G (G g)))))
  exact (hR B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => X.D a (u i) / u i) hcard hEntryBound

theorem field_frame_bound_from_improvement : FieldFrameBoundFromImprovement := by
  intro hPL G G' hL hS hV hI hA hSAux5 s n m X b F E _ _ _ _ z v hO hm hz hWitness hb
  have hG := hL.1
  have CanMatch : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (iterate_le_iterate9 hG hk s).trans (hL.2 s)
  have hgen : ∀ k ≤ 99, X.ContainsElementsOfSize z (G^[k] s) := fun k hk => generic_sequence_antitone3 (CanMatch k hk) hz
  have hfac : ∀ k ≤ 99, v ((G^[k] s).factorial : E) = 1 :=
    fun k hk => factorial_unit_of_le v (CanMatch k hk) hWitness
  obtain ⟨u₁, c₁, hu₁, hAgreement, hCases, hineq⟩ := hSAux5 s n m X b F E z v hO.1 hm (hgen 1 (by norm_num))
    (hfac 1 (by norm_num)) hb
  rcases hCases with ⟨rfl, hunit⟩ | hLogTwo2
  swap
  · exact ⟨u₁, c₁, is_frame_mono (CanMatch 1 (by norm_num)) hu₁, Or.inr hLogTwo2, hineq⟩
  by_cases imported_bound_spec : ∀ x, AlgOfSize2 (G s) X.τ x → v (z.val x) ≤ 1
  · exact ⟨u₁, 0, is_frame_mono (CanMatch 1 (by norm_num)) hu₁,
      Or.inl ⟨rfl, hA s n X F E z v hO (hgen 1 (by norm_num)) imported_bound_spec⟩, hineq⟩
  push Not at imported_bound_spec
  obtain ⟨x, hx, hx1⟩ := imported_bound_spec
  have hs : s ≤ G s := self_le_apply11 hG s
  have hPointExpansion : HasBoundedFieldGenerators (G s) X.τ := by
    obtain ⟨hn, -, r, w, ⟨hr, hw⟩, hWitnessSpec8, -⟩ := hO
    exact ⟨X.basis.1, hn.trans hs, r, hr.trans hs, w, fun l => algOfSize_mono51 hs (hw l), hWitnessSpec8⟩
  obtain ⟨u', c, hu', hcMemGen, hSizeBound39, hvol, hvc⟩ :=
    hI (G s) n X E z v u₁ x hPointExpansion (hgen 2 (by norm_num)) (hfac 2 (by norm_num)) hu₁ hunit hx hx1
  have hn₂ : n ≤ G^[2] s := hO.1.trans (iterate_le_iterate9 hG (by norm_num : 0 ≤ 2) s)
  have hwAlg : AlgOfSize2 (G^[6] s) X.τ (placeVolumeSum X.D u') := by
    have := algOfSize_det hG hS X hn₂ hu'.1
    rwa [← Function.iterate_add_apply] at this
  have hnIterLe : n ≤ G^[6] s := hn₂.trans (iterate_le_iterate9 hG (by norm_num) s)
  have hcAlg : AlgOfSize2 (G^[6] s) X.τ c := algOfSize_mono51 (iterate_le_iterate9 hG (by norm_num : 2 ≤ 6) s) hSizeBound39
  obtain ⟨-, hNonzero, hRangeAux⟩ := hV (G^[6] s) n X E z hnIterLe (hgen 7 (by norm_num))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu₁.2 (by rw [hvol, zero_mul])
  have hInput5 : z.val c ≠ 0 := (hNonzero c hc0 hcAlg).1
  have hzw : z.val (placeVolumeSum X.D u') ≠ 0 := (hNonzero _ hu'.2 hwAlg).1
  have hmul : z.val (placeVolumeSum X.D u₁) = z.val c * z.val (placeVolumeSum X.D u') := by
    rw [hvol]
    exact z.val_mul38 (hgen 6 (by norm_num) c hcAlg) (hgen 6 (by norm_num) _ hwAlg)
  have hClosed4 : z.val c ∈ Subfield.closure (Set.range (z.val ∘ u₁)) :=
    (hRangeAux (Fin n) u₁ fun l => algOfSize_mono51 (iterate_le_iterate9 hG (by norm_num : 1 ≤ 6) s) (hu₁.1 l)).2
      (by simpa using hnIterLe) c hcMemGen hcAlg
  have hcF : z.val c ∈ IntermediateField.adjoin F (Set.range (z.val ∘ u₁)) :=
    (Subfield.closure_le (t := (IntermediateField.adjoin F (Set.range (z.val ∘ u₁))).toSubfield)).2
      (IntermediateField.subset_adjoin F _) hClosed4
  obtain ⟨a, ha⟩ := hAgreement _ hcF
  have hLogNormNonneg2 : 0 ≤ IndexSet.logNorm2 (.inr v : IndexSet E) := ((hPL E).2.1 (.inr v) 1 1).2.2.1
  have hLocalTerm : IndexSet.nonUnitLogNorm (.inr v : IndexSet E) (z.val ∘ u') ≤ IndexSet.logNorm2 (.inr v : IndexSet E) := by
    unfold IndexSet.nonUnitLogNorm
    split_ifs
    · exact le_rfl
    · exact hLogNormNonneg2
  have hch₁ : IndexSet.nonUnitLogNorm (.inr v : IndexSet E) (z.val ∘ u₁) = 0 := by
    unfold IndexSet.nonUnitLogNorm
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (hunit i) hi
    · rfl
  refine ⟨u', log (v (z.val c)) + IndexSet.nonUnitLogNorm (.inr v : IndexSet E) (z.val ∘ u'),
    is_frame_mono (CanMatch 2 (by norm_num)) hu', Or.inr ⟨a, ?_, ha ▸ hvc, ?_⟩, ?_⟩
  · rintro rfl
    rw [map_zero, map_zero] at ha
    exact hInput5 ((map_eq_zero v).1 ha)
  · rw [← ha]
    linarith
  · have hFourK : X.localFrameContribution z (.inr v) u₁ =
        X.localFrameContribution z (.inr v) u' + (log (v (z.val c)) + IndexSet.nonUnitLogNorm (.inr v : IndexSet E) (z.val ∘ u')) := by
      simp only [DifferentialField.localFrameContribution, hch₁, IndexSet.norm]
      rw [hmul, map_mul, Real.log_mul ((map_ne_zero v).2 hInput5) ((map_ne_zero v).2 hzw)]
      ring
    rw [← hFourK]
    simpa using hineq

end ArithmeticCore.MilnorWood2.Cone
