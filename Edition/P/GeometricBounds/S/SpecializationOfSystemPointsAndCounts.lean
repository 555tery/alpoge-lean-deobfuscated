/- Reading edition
Transfers simple roots and global sections of a polynomial system along specializations,
lifts bounded sections, and bounds the number of forms with values in a finite set by
r·|T|ᴺ.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

section
variable {n : ℕ} {G : ℕ → ℕ}

private lemma add_two_le_growth2 (hg : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hg.2 b)

private lemma iterate_le_iterate_of_le_of_le6 (hg : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hg.1.iterate i hb).trans (monotone_nat_of_le_succ (f := fun k => G^[k] b') (fun k => by
    simp only [Function.iterate_succ_apply']
    exact (Nat.le_add_right _ 2).trans (add_two_le_growth2 hg _)) hij)

private lemma growth_le_iterate_succ4 (hg : Good G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hg.1 hx

private lemma add_mul_pow_le_iterate_succ2 (hg : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hg.2 m)
  refine ⟨le_trans ?_ h2, le_trans ?_ h2, ((Nat.pow_le_pow_left (hx.trans (by omega)) y).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hg.2 m)⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul hx hy]

private lemma bounded_mono208 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

private lemma bounded_neg2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.1 h

private lemma bounded_add2 {σ : Type} {g : ℕ} {P P' : MvPolynomial σ ℤ} (h : Bounded2 g P) (h' : Bounded2 g P') :
    Bounded2 (g + 1) (P + P') :=
  (polynomial_bound_properties2 σ σ g g P P').2.2.2.2.2.1 h h'

private lemma bounded_X {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1 i

private lemma bounded_pow {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 h k

private lemma bounded_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.2.1 h i

private lemma bounded_aeval {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) :=
  (polynomial_bound_properties2 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 h f hf

private lemma alg_of_size_mono2 {ι K : Type} [CommRing K] {g g' : ℕ} {y : ι → K} {u : K} (h : g ≤ g')
    (hu : AlgOfSize2 g y u) : AlgOfSize2 g' y u :=
  let ⟨H, hH, hb, hz⟩ := hu
  ⟨H, hH, bounded_mono208 h hb, hz⟩

private lemma alg_of_size_two_coord4 {ι K : Type} [CommRing K] (y : ι → K) (l : ι) : AlgOfSize2 2 y (y l) := by
  refine ⟨X none + -X (some l), fun h => ?_, bounded_add2 (bounded_X none) (bounded_neg2 (bounded_X (some l))), ?_⟩
  · have := congrArg (eval fun o : Option ι => if o = none then (1 : ℤ) else 0) h
    simp at this
  · simp

private lemma forGenericSequence_antitone3 {X : DifferentialField n} {E : Type} [Field E] {z : ScaledPoint X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.ContainsElementsOfSize z e') : X.ContainsElementsOfSize z e :=
  fun f hf => hz f (alg_of_size_mono2 h hf)

private lemma scaled_point_val_zero {K E : Type} [Field K] [Field E] (z : ScaledPoint K E) : z.val 0 = 0 := by
  unfold ScaledPoint.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private lemma size_mono31 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.Size2 s) : Q.Size2 s' :=
  ⟨hQ.1.trans h, fun i => ⟨bounded_mono208 h (hQ.2 i).1,
    fun S => ⟨bounded_mono208 h ((hQ.2 i).2 S).1, bounded_mono208 h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma map_aeval_eq_aeval_comp6 {K M σ : Type} [CommRing K] [CommRing M] (ρ : K →+* M) (u : σ → K)
    (P : MvPolynomial σ ℤ) : ρ (aeval u P) = aeval (ρ ∘ u) P :=
  comp_aeval_apply u ρ.toIntAlgHom P

private lemma option_elim_comp {K M : Type} (θ : K → M) (u : K) (t : Fin n → K) :
    (fun o : Option (Fin n) => o.elim (θ u) (θ ∘ t)) = θ ∘ fun o => o.elim u t := by
  funext o
  cases o <;> rfl

private def DifferentialField.toIndependentParameterField6 (X : DifferentialField n) : IndependentParameterField where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma is_point_map6 {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) {x : Fin Q.N → K}
    (h : Q.IsPoint2 x) : Q.IsPoint2 (ρ ∘ x) := by
  obtain ⟨h0, l, hl⟩ := h
  exact ⟨fun i => by rw [← map_aeval_eq_aeval_comp6, h0 i, map_zero], l, by rw [← map_aeval_eq_aeval_comp6]; exact (map_ne_zero ρ).2 hl⟩

private lemma simple_root_map_ringHom {K M : Type} [Field K] [Field M] (ρ : K →+* M) {u : K} {t : Fin n → K}
    {P : MvPolynomial (Option (Fin n)) ℤ} (h0 : aeval (fun o : Option (Fin n) => o.elim u t) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u t) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) (pderiv none P) ≠ 0 := by
  rw [option_elim_comp, ← map_aeval_eq_aeval_comp6, ← map_aeval_eq_aeval_comp6, h0, map_zero]
  exact ⟨rfl, (map_ne_zero ρ).2 h1⟩

private lemma val_aeval_and_reflects_zero_of_bounded (hV : PlaceResidueProperties G) {X : DifferentialField n}
    {E : Type} [Field E] {z : ScaledPoint X.K E} {g : ℕ} (hn : n ≤ g)
    (hz : X.ContainsElementsOfSize z (G g)) {ι : Type} [Fintype ι] {w : ι → X.K} (hw : ∀ i, AlgOfSize2 g X.τ (w i))
    (p : MvPolynomial ι ℤ) :
    z.val (aeval w p) = aeval (z.val ∘ w) p ∧ (Bounded2 g p → aeval (z.val ∘ w) p = 0 → aeval w p = 0) :=
  ((hV g n X E z hn hz).2.2 ι w hw).1 p

private lemma simple_root_specialize (hV : PlaceResidueProperties G) {X : DifferentialField n} {E : Type}
    [Field E] {z : ScaledPoint X.K E} {g : ℕ}
    (hn : n ≤ 2 * g) (h2 : 2 ≤ 2 * g) (hz : X.ContainsElementsOfSize z (G (2 * g))) {u : X.K} (hu : AlgOfSize2 (2 * g) X.τ u)
    {P : MvPolynomial (Option (Fin n)) ℤ} (hP : Bounded2 g P)
    (h0 : aeval (fun o : Option (Fin n) => o.elim u X.τ) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u X.τ) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
  have hw : ∀ o : Option (Fin n), AlgOfSize2 (2 * g) X.τ (o.elim u X.τ) := by
    rintro (_ | l)
    · exact hu
    · exact alg_of_size_mono2 h2 (alg_of_size_two_coord4 X.τ l)
  rw [option_elim_comp]
  refine ⟨by rw [← (val_aeval_and_reflects_zero_of_bounded hV hn hz hw P).1, h0, scaled_point_val_zero], fun h => h1 ?_⟩
  exact (val_aeval_and_reflects_zero_of_bounded hV hn hz hw _).2 (bounded_pderiv hP none) h

private lemma exists_bounded_lift_of_section (hS : GlobalSectionCoordinateSizeBound G) {Q : System} {X :
    DifferentialField n} {M : Type} [Field M]
    [CharZero M] (θ : X.K → M) (x : Fin Q.N → X.K) {g s₁ : ℕ} (hQ : Q.Size2 g) (hL : Q.BoxEstimates) (hn : n ≤ g)
    (hPoint4 : Q.IsPoint2 (θ ∘ x))
    (hDiffSize : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded2 g P ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) (pderiv none P) ≠ 0)
    (hg : G g ≤ s₁) (hlift : ∀ y, AlgOfSize2 s₁ (θ ∘ X.τ) y → ∃ a, AlgOfSize2 s₁ X.τ a ∧ θ a = y)
    {S : Fin Q.r} {b : Fin Q.N ⊕ Fin Q.A → M} (hb : Q.IsGlobalSection (θ ∘ x) S b) :
    ∃ c : Fin Q.N ⊕ Fin Q.A → X.K, (∀ l, AlgOfSize2 s₁ X.τ (c l)) ∧ θ ∘ c = b := by
  have hsize := hS g n Q M (θ ∘ X.τ) (θ ∘ x) hQ hL hn hPoint4 hDiffSize S b hb
  choose c hc hθ using fun l => hlift (b l) (alg_of_size_mono2 hg (hsize l))
  exact ⟨c, hc, funext hθ⟩

private lemma is_global_section_of_comp {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) (x : Fin Q.N → K)
    {S : Fin Q.r} {c : Fin Q.N ⊕ Fin Q.A → K} {b : Fin Q.N ⊕ Fin Q.A → M} (hc : ρ ∘ c = b)
    (h : Q.IsGlobalSection (ρ ∘ x) S b) : Q.IsGlobalSection x S c := by
  intro i
  apply ρ.injective
  rw [map_aeval_eq_aeval_comp6, map_zero, Sum.comp_elim, hc]
  exact h i

private lemma eq_pair_comp_inl_of_comp_eq_sum_elim {K M : Type} {N A r : ℕ} (θ : K → M) (w : Fin r × (Fin N → M)) {b : Fin A → M}
    {c : Fin N ⊕ Fin A → K} (hc : θ ∘ c = Sum.elim w.2 b) : w = (w.1, θ ∘ (c ∘ Sum.inl)) :=
  Prod.ext rfl (funext fun p => (congrFun hc (Sum.inl p)).symm)

private lemma exists_root_algOfSize {K M : Type} [Field K] [Field M] [IsAlgClosed M] (ρ : K →+* M) {t : Fin n → K} {u : K}
    {g k : ℕ} (hk : 0 < k) (hu : AlgOfSize2 g t u) : ∃ y : M, y ^ k = ρ u ∧ AlgOfSize2 (g + g * k) (ρ ∘ t) y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ρ u) hk
  obtain ⟨H, hH, hb, hz⟩ := hu
  let f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hf : ∀ {R : Type} [CommRing R] (v : R) (t' : Fin n → R),
      aeval (fun o : Option (Fin n) => o.elim v t') (aeval f H) =
        aeval (fun o : Option (Fin n) => o.elim (v ^ k) t') H := by
    intro R _ v t'
    rw [comp_aeval_apply]
    exact congrArg (fun φ : Option (Fin n) → R => aeval φ H) (funext fun o => by cases o <;> simp [f])
  refine ⟨y, hy, aeval f H, fun h => hH ?_, bounded_aeval hb f ?_, ?_⟩
  · apply MvPolynomial.funext
    intro v
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((v none : ℤ) : ℂ) hk
    have h' := hf c fun l => ((v (some l) : ℤ) : ℂ)
    rw [h, map_zero, hc] at h'
    have hWitness : (fun o : Option (Fin n) => o.elim ((v none : ℤ) : ℂ) fun l => ((v (some l) : ℤ) : ℂ)) =
        (Int.castRingHom ℂ) ∘ v := by
      funext o
      cases o <;> rfl
    rw [hWitness, ← map_aeval_eq_aeval_comp6] at h'
    rw [map_zero, ← coe_aeval_eq_eval]
    have h'' := h'.symm
    rw [eq_intCast] at h''
    exact_mod_cast h''
  · rintro (_ | l)
    · simpa [f] using bounded_pow (bounded_X (none : Option (Fin n))) k
    · exact bounded_mono208 hk (bounded_X _)
  · rw [hf, hy, option_elim_comp, ← map_aeval_eq_aeval_comp6, hz, map_zero]

private lemma encard_le_of_values_finite {K : Type} {N r : ℕ} {T : Set K} (hT : T.Finite) {F : Set (Fin r × (Fin N → K))}
    (hF : ∀ w ∈ F, ∀ p, w.2 p ∈ T) : F.encard ≤ ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
  classical
  let B : Finset (Fin r × (Fin N → K)) := Finset.univ ×ˢ Fintype.piFinset fun _ => hT.toFinset
  have hsub : F ⊆ (B : Set (Fin r × (Fin N → K))) := by
    intro w hw
    simp only [B, Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and, Finset.mem_coe,
      Fintype.mem_piFinset, Set.Finite.mem_toFinset]
    exact hF w hw
  calc F.encard ≤ (B : Set (Fin r × (Fin N → K))).encard := Set.encard_le_encard hsub
    _ = ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.ncard_eq_toFinset_card T hT]
      simp [B, Finset.card_product, Fintype.card_piFinset]
end

theorem system_point_count_bound : SpecializedFormsFromCoordinateBounds := by
  intro G G' hG hSizeAux5 hC hV hS s
  have hg := hG.1
  have CanMatch : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => iterate_le_iterate_of_le_of_le6 hg h le_rfl
  have hs : ∀ i, s ≤ G^[i] s := fun i => CanMatch (Nat.zero_le i)
  have hsG : s + 2 ≤ G s := add_two_le_growth2 hg s
  have hlift : ∀ {i y : ℕ}, y ≤ G^[i] s → i ≤ 99 → y ≤ G' s := fun h hi => (h.trans (CanMatch hi)).trans (hG.2 s)
  refine ⟨G^[4] s, ?_, hlift le_rfl (by norm_num), ?_⟩
  · have hFour : G^[1] s ≤ G^[4] s := CanMatch (by norm_num)
    change s + 2 ≤ G^[1] s at hsG
    omega
  intro n Q X E _ _ z x hQ hL hn hx hgen exists_algebraic_witness hLogNonneg2 hPoint4
  have hGenAux2 : ∀ {e : ℕ}, e ≤ G^[5] s → X.ContainsElementsOfSize z e := fun h =>
      forGenericSequence_antitone3 (hlift h (by norm_num)) hgen
  have hN : Q.N ≤ s := hx.1
  have hxs : ∀ p, AlgOfSize2 s X.τ (x p) := hx.2
  have hQs : 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s := hQ.1
  have hDoubleLeIterate : 2 * G s ≤ G^[2] s := by
    have := (add_mul_pow_le_iterate_succ2 hg (i := 1) (b := s) (x := G s) (y := G s) le_rfl le_rfl).1
    simpa [two_mul] using this
  have hGLePow : G (G s) ≤ G^[4] s := CanMatch (i := 2) (by norm_num)
  have hVs := val_aeval_and_reflects_zero_of_bounded hV hn (hGenAux2 (CanMatch (i := 1) (by norm_num))) hxs
  have hPointProperty2 : Q.IsPoint2 x := by
    obtain ⟨h0, l, hl⟩ := hPoint4
    refine ⟨fun i => (hVs (Q.eqn i)).2 (hQ.2 i).1 (h0 i), l, fun h => hl ?_⟩
    rw [← (hVs _).1, h, scaled_point_val_zero]
  have hDiffSize : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded2 (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) (pderiv none P) ≠ 0 :=
    fun p => hSizeAux5.2.2.2.2.2.2.1 X.toIndependentParameterField6 s (x p) (hxs p)
  have hExistsBoundedPoly : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded2 (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
    intro p
    obtain ⟨P, hb, h0, h1⟩ := hDiffSize p
    exact ⟨P, hb, simple_root_specialize hV (by omega) (by omega)
      (hGenAux2 ((growth_le_iterate_succ4 hg hDoubleLeIterate).trans (CanMatch (by norm_num))))
          (alg_of_size_mono2 (by omega) (hxs p)) hb h0 h1⟩
  have hInitial5 : Q.Size2 (G s) := size_mono31 (by omega) hQ
  have hUpperBound11 : n ≤ G s := by omega
  have hEvalEq6 : ∀ S c, Q.IsGlobalSection x S c → ∀ l, AlgOfSize2 (G^[2] s) X.τ (c l) :=
    fun S c h => hS (G s) n Q X.K X.τ x hInitial5 hL hUpperBound11 hPointProperty2 hDiffSize S c h
  refine ⟨hPointProperty2, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := exists_bounded_lift_of_section hS ρ x hInitial5 hL hUpperBound11 (is_point_map6 ρ hPointProperty2)
      (fun p => let ⟨P, hP, h0, h1⟩ := hDiffSize p; ⟨P, hP, simple_root_map_ringHom ρ h0 h1⟩) hGLePow
      (fun y hy => exists_algebraic_witness L' ρ y hy) hb
    refine ⟨(w.1, c ∘ Sum.inl), ⟨c ∘ Sum.inr, ?_⟩, eq_pair_comp_inl_of_comp_eq_sum_elim ρ w hc⟩
    exact is_global_section_of_comp ρ x (by rw [Sum.elim_comp_inl_inr]; exact hc) hb
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := exists_bounded_lift_of_section hS (ρ ∘ z.val) x hInitial5 hL hUpperBound11 (is_point_map6 ρ hPoint4)
      (fun p => let ⟨P, hP, h0, h1⟩ := hExistsBoundedPoly p; ⟨P, hP, simple_root_map_ringHom ρ h0 h1⟩) hGLePow
      (fun y hy => hLogNonneg2 L' ρ y hy) hb
    refine ⟨(w.1, z.val ∘ (c ∘ Sum.inl)), ⟨z.val ∘ (c ∘ Sum.inr), ?_⟩, eq_pair_comp_inl_of_comp_eq_sum_elim (ρ ∘ z.val) w hc⟩
    refine is_global_section_of_comp ρ (z.val ∘ x) ?_ hb
    rw [← Sum.comp_elim, Sum.elim_comp_inl_inr]
    exact hc
  ·
    have hn2 : Fintype.card X.toIndependentParameterField6.τ ≤ G^[2] s := by
      show Fintype.card (Fin n) ≤ G^[2] s
      rw [Fintype.card_fin]; exact hn.trans (hs 2)
    obtain ⟨hfin, hcard⟩ := hC X.toIndependentParameterField6 (G^[2] s) hn2
    refine (encard_le_of_values_finite hfin fun w hw p => ?_).trans ?_
    · obtain ⟨b, hb⟩ := hw
      exact hEvalEq6 w.1 _ hb (Sum.inl p)
    have h3 : G (G^[2] s) ≤ G^[3] s := growth_le_iterate_succ4 hg le_rfl
    have hPowBound8 : {f | AlgOfSize2 (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G^[4] s :=
      (Nat.pow_le_pow_left (hcard.trans h3) _).trans (add_mul_pow_le_iterate_succ2 hg le_rfl (hN.trans (hs 3))).2.2
    have hmul : Q.r * {f | AlgOfSize2 (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G' s :=
      hlift (add_mul_pow_le_iterate_succ2 hg (i := 4) ((by omega : Q.r ≤ s).trans (hs 4)) hPowBound8).2.1 (by norm_num)
    exact_mod_cast hmul
  ·
    ext ⟨S, w⟩
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨c, hcs, hc⟩ := exists_bounded_lift_of_section hS z.val x hInitial5 hL hUpperBound11 hPoint4 hExistsBoundedPoly hGLePow
        (fun y hy => hLogNonneg2 E (RingHom.id E) y hy) hb
      refine ⟨(S, c ∘ Sum.inl), ⟨c ∘ Sum.inr, fun i => ?_⟩, (eq_pair_comp_inl_of_comp_eq_sum_elim z.val (S, w) hc).symm⟩
      have hw : ∀ l, AlgOfSize2 (G^[4] s) X.τ (Sum.elim x c l) := by
        rintro (p | l)
        · exact alg_of_size_mono2 (hs 4) (hxs p)
        · exact hcs l
      have hV4 := val_aeval_and_reflects_zero_of_bounded hV (hn.trans (hs 4))
          (hGenAux2 (growth_le_iterate_succ4 hg le_rfl)) hw (Q.presentedSubmodule S i)
      rw [Sum.elim_comp_inl_inr]
      refine hV4.2 (bounded_mono208 (hs 4) ((hQ.2 i).2 S).1) ?_
      rw [Sum.comp_elim, hc]
      exact hb i
    · rintro ⟨⟨S', w'⟩, ⟨b, hb⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      refine ⟨z.val ∘ b, fun i => ?_⟩
      have hw : ∀ l, AlgOfSize2 (G^[2] s) X.τ (Sum.elim x (Sum.elim w' b) l) := by
        rintro (p | l)
        · exact alg_of_size_mono2 (hs 2) (hxs p)
        · exact hEvalEq6 S' _ hb l
      have hV2 := val_aeval_and_reflects_zero_of_bounded hV (hn.trans (hs 2)) (hGenAux2 ((growth_le_iterate_succ4 hg (i :=
          2) le_rfl).trans (CanMatch (by norm_num)))) hw
        (Q.presentedSubmodule S' i)
      simp only [Sum.comp_elim] at hV2
      rw [← hV2.1, hb i, scaled_point_val_zero]
  ·
    rintro w ⟨b, hb⟩
    have hw : ∀ p, AlgOfSize2 (G^[2] s) X.τ (w.2 p) := fun p => hEvalEq6 w.1 _ hb (Sum.inl p)
    refine ⟨⟨hN.trans (hs 4), fun p => alg_of_size_mono2 (CanMatch (by norm_num)) (hw p)⟩, ?_⟩
    intro p hp
    have hpos : 0 < Q.wt p := hL.weights.2.2 p hp
    have hdvd : Q.wt p ∣ (Q.W : ℤ) := hL.weights.2.1 p hpos.ne'
    have hle : Q.wt p ≤ Q.W := Int.le_of_dvd (by have := hL.weights.1; omega) hdvd
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.wt p = k := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
    have hkReal : 0 < k := by omega
    have hEqOn : k ≤ G^[2] s := (by omega : k ≤ s).trans (hs 2)
    let ρ := algebraMap X.K (AlgebraicClosure X.K)
    obtain ⟨y, hy, hBoundE2⟩ := exists_root_algOfSize ρ hkReal (hw p)
    have hAuxBound6 : G^[2] s * k ≤ G^[3] s := (add_mul_pow_le_iterate_succ2 hg (i := 2) le_rfl hEqOn).2.1
    have hbound : G^[2] s + G^[2] s * k ≤ G^[4] s := (add_mul_pow_le_iterate_succ2 hg (i := 3) (CanMatch (by norm_num)) hAuxBound6).1
    obtain ⟨a, ha, hRho7⟩ := exists_algebraic_witness (AlgebraicClosure X.K) ρ y (alg_of_size_mono2 hbound hBoundE2)
    refine ⟨a, ha, ?_⟩
    rw [hk, zpow_natCast]
    apply ρ.injective
    rw [map_pow]
    exact (congrArg (· ^ k) hRho7).trans hy

end ArithmeticCore.MilnorWood2.Cone
