/- Reading edition
Proves algebraic closure properties of Witt span bounds, projection identities for product
Witt vectors, a reciprocal polynomial evaluation formula, and growth inequalities to
assemble an effective forward-step bound.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.ExplicitBounds.C.ClearingTeichmullerInverseDenominators
import P.ExplicitBounds.F.FilteredSumsOverPolynomialRoots

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem witt_span_bound_mono_real (hL : WittChartReduction.filtrationLawsStatement) {c c' : ℝ} {a : WittVector p S} (h :
    WittChartReduction.wittWeightAtMost p K n x c a)
    (hc : c ≤ c') : WittChartReduction.wittWeightAtMost p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem levelBound_mono (hL : WittChartReduction.filtrationLawsStatement) {c c' : ℕ} {a : WittVector p S}
    (h : WittChartReduction.wittWeightAtMost p K n x c a)
    (hc : c ≤ c') : WittChartReduction.wittWeightAtMost p K n x c' a :=
  witt_span_bound_mono_real hL h (Nat.cast_le.2 hc)

omit [CharP K p] in
private theorem levelBound_zero (c : ℝ) : WittChartReduction.wittWeightAtMost p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem witt_span_bound_gen (hL : WittChartReduction.filtrationLawsStatement) (l : η) :
    WittChartReduction.wittWeightAtMost p K n x
    ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem levelBound_intCast (hL : WittChartReduction.filtrationLawsStatement) (c : ℕ) (m : ℤ) :
    WittChartReduction.wittWeightAtMost p K n x c (m : WittVector p S) :=
  witt_span_bound_mono_real hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem witt_span_bound_add (hL : WittChartReduction.filtrationLawsStatement) {c : ℕ} {a b : WittVector p S} (ha :
    WittChartReduction.wittWeightAtMost p K n x c a)
    (hb : WittChartReduction.wittWeightAtMost p K n x c b) : WittChartReduction.wittWeightAtMost p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem witt_span_bound_neg (hL : WittChartReduction.filtrationLawsStatement) {c : ℕ} {a : WittVector p S} (ha :
    WittChartReduction.wittWeightAtMost p K n x c a) :
    WittChartReduction.wittWeightAtMost p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem levelBound_mul (hL : WittChartReduction.filtrationLawsStatement) {c c' : ℕ} {a b : WittVector p S}
    (ha : WittChartReduction.wittWeightAtMost p K n x c a)
    (hb : WittChartReduction.wittWeightAtMost p K n x c' b) : WittChartReduction.wittWeightAtMost p K n x (c + c' : ℕ) (a *
        b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem levelBound_sum (hL : WittChartReduction.filtrationLawsStatement) {c : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → WittVector p S)
    (h : ∀ i ∈ s, WittChartReduction.wittWeightAtMost p K n x c (f i)) : WittChartReduction.wittWeightAtMost p K n x c (∑ i ∈
        s, f i) :=
  Finset.sum_induction f (WittChartReduction.wittWeightAtMost p K n x c)
      (fun _ _ => witt_span_bound_add hL) (levelBound_zero _) h

private theorem levelBound_pow (hL : WittChartReduction.filtrationLawsStatement) {c : ℕ} {a : WittVector p S} (ha :
    WittChartReduction.wittWeightAtMost p K n x c a)
    (m : ℕ) :
    WittChartReduction.wittWeightAtMost p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using levelBound_intCast hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact levelBound_mul hL ih ha

private theorem witt_span_bound_eval (hL : WittChartReduction.filtrationLawsStatement) {c D : ℕ} (q : (WittVector p S)[X]) (θ :
    WittVector p S)
    (hq : ∀ m, WittChartReduction.wittWeightAtMost p K n x c (q.coeff m)) (hθ : WittChartReduction.wittWeightAtMost p K n x c
        θ) (hD : q.natDegree ≤ D) :
    WittChartReduction.wittWeightAtMost p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine levelBound_sum hL _ _ fun m hm => levelBound_mono hL
      (levelBound_mul hL (hq m) (levelBound_pow hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

omit [CharP K p] in
private theorem witt_span_bound_teichmuller {c : ℝ} {a : WittVector p S} (h : WittChartReduction.wittWeightAtMost p K n x
    c a) :
    WittChartReduction.wittWeightAtMost p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem witt_constantCoeff_eq_coeff_zero {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem witt_pow_coeff_zero2 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← witt_constantCoeff_eq_coeff_zero, map_pow, witt_constantCoeff_eq_coeff_zero]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev constWittMap : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeff_apply_eq_proj_coeff (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem eq_of_proj_eq {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeff_apply_eq_proj_coeff, coeff_apply_eq_proj_coeff, h]

private theorem proj_diagonal (i : Fin N) (a : WittVector p Ω) : proj i (constWittMap a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_mk_pi (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_eval_map_diagonal (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map constWittMap).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (constWittMap (p := p) (Ω := Ω) (N := N)) = RingHom.id _ :=
      RingHom.ext (proj_diagonal i)
  rw [this, Polynomial.map_id]

private theorem eval_coeff_zero_congr2 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω}
    (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← witt_constantCoeff_eq_coeff_zero a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← witt_constantCoeff_eq_coeff_zero b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem sum_diagonal_mul_pow_coeff_zero {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), constWittMap (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← witt_constantCoeff_eq_coeff_zero, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, witt_constantCoeff_eq_coeff_zero, witt_constantCoeff_eq_coeff_zero,
      WittVector.map_coeff]
  rfl

end Roots

private theorem sum_inv_pow_eq_of_mul_pow {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1),
        c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

section Bounds

private theorem cube_le_growth2 {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (x : ℕ) : (x + 2) ^ 3 ≤
    G x := by
  refine le_trans ?_ (hG.2 x)
  have h3 : 3 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2)
  calc (x + 2) ^ 3 ≤ (a + x + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

private theorem add_two_le_growth3 {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (x : ℕ) : x + 2 ≤ G x :=
  le_trans (Nat.le_self_pow (by norm_num) _) (cube_le_growth2 hG x)

private theorem le_growth_iterate3 {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (i x : ℕ) : x ≤ G^[i] x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (Nat.le_add_right _ 2) (add_two_le_growth3 hG _))

private theorem nested_witt_growth_le_next {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G') {N M k c₂ c₄ : ℕ}
    (h₂ : c₂ ≤ G (N + 2)) (h₄ : c₄ ≤ G (1 + (1 + M * c₂ + M * (N + 2)))) :
    c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G' (N + M + k) := by
  obtain ⟨hG, hG'⟩ := hS
  have hc := cube_le_growth2 hG
  have hx := add_two_le_growth3 hG
  set b := N + M + k with hb
  set y₁ := G b
  set y₂ := G y₁
  set y₃ := G y₂
  set y₄ := G y₃
  have e₁ := hx b
  have e₂ := hx y₁
  have e₃ := hx y₂
  have e₄ := hx y₃
  have hc₂ : c₂ ≤ y₂ := h₂.trans (hG.1 (by omega))
  have ht : 1 + (1 + M * c₂ + M * (N + 2)) ≤ y₃ := by
    have hM : M ≤ y₂ := by omega
    have hN : N + 2 ≤ y₂ := by omega
    have m₁ : M * c₂ ≤ y₂ * y₂ := Nat.mul_le_mul hM hc₂
    have m₂ : M * (N + 2) ≤ y₂ * y₂ := Nat.mul_le_mul hM hN
    have hcY := hc y₂
    nlinarith
  have hc₄ : c₄ ≤ y₄ := h₄.trans (hG.1 ht)
  have hfin : c₄ * k + 1 + (N + 2 + 1) * (c₄ * k + 1) ≤ G y₄ := by
    have hk : k ≤ y₄ := by omega
    have hN : N + 4 ≤ y₄ + 4 := by omega
    have m₁ : c₄ * k ≤ y₄ * y₄ := Nat.mul_le_mul hc₄ hk
    have m₂ : (N + 4) * (c₄ * k + 1) ≤ (y₄ + 4) * (y₄ * y₄ + 1) := Nat.mul_le_mul hN (by omega)
    have hcY := hc y₄
    nlinarith
  have h5 : G y₄ = G^[5] b := rfl
  have hG5LeG9 : G^[5] b ≤ G^[9] b := by
    rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 5 (le_growth_iterate3 hG 4 b)
  rw [h5] at hfin
  exact hfin.trans (hG5LeG9.trans (hG' b))

end Bounds

theorem witt_filtration_forward_step : simpleRootToWeightedRootSum := by
  intro a G G' hS hR N M n k hna hn
  obtain ⟨c₂, hC2Bound, hc₂⟩ := hR N 2 n hna
  obtain ⟨c₄, hC4Bound, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n hna
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), nested_witt_growth_le_next hS hC2Bound hC4Bound,
      Nat.succ_pos _, ?_⟩
  intro p hp K hK hIndexLeZ η ζ Ω hOmegaPos hKSubset x ε Z b R hw hx fibreInterpInt hRBound
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have hDegG : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hvDef⟩ : ∃ v : Fin N → Ω, v = fun i => (WittChartReduction.rootDerivativeProduct ε i).coeff 0 := ⟨_, rfl⟩
  have hvEq : ∀ i, v i = d i * e i := fun i => by
    simp only [hvDef, hd, he, WittChartReduction.rootDerivativeProduct, ← hg, WittVector.mul_coeff_zero]
  have hvNe : ∀ i, v i ≠ 0 := fun i => by rw [hvDef]; exact hw i
  have hdNe : ∀ i, d i ≠ 0 := fun i => by
    have h := hvNe i; rw [hvEq i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := hvNe i; rw [hvEq i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, hu0Def⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, hu0Def]; exact mul_inv_cancel₀ (hvNe i)
  have hWittLemma2 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, WittChartReduction.wittWeightAtMost p K n F ((1 : ℕ) : ℝ) (constWittMap (x l))) →
        ∀ m, WittChartReduction.wittWeightAtMost p K n F ((1 : ℕ) : ℝ) ((g.map constWittMap).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [hDegG] at h
      rw [hm, h1, map_one]
      simpa using levelBound_intCast (K := K)   (n := n) (x := F) WittChartReduction.filtration_laws 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (hDegG ▸ hm), map_zero]; exact levelBound_zero _
  have hWittLemma : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, WittChartReduction.wittWeightAtMost p K n F ((1 : ℕ) : ℝ) (constWittMap (x l))) →
        ∀ m, WittChartReduction.wittWeightAtMost p K n F ((1 : ℕ) : ℝ) (((derivative g).map constWittMap).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : WittChartReduction.wittWeightAtMost p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) :=
        by
      simpa using levelBound_intCast (K := K) (n := n) (x := F) WittChartReduction.filtration_laws 0 (m + 1)
    simpa using levelBound_mul WittChartReduction.filtration_laws (hWittLemma2 F hF (m + 1)) h1
  have hDegMap : (g.map (constWittMap (N := N))).natDegree ≤ N := natDegree_map_le.trans hDegG.le
  have hDegDerivMap : ((derivative g).map (constWittMap (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [hDegG]; exact Nat.sub_le N 1))
  have hWittLemma3 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      WittChartReduction.wittWeightAtMost p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, WittChartReduction.wittWeightAtMost p K n F ((1 : ℕ) : ℝ) (constWittMap (x l))) →
          WittChartReduction.wittWeightAtMost p K n F ((N + 1) * 1 : ℕ)
              (((derivative g).map constWittMap).eval (WittVector.teichmuller p e)) :=
    fun F hFMem hF => witt_span_bound_eval WittChartReduction.filtration_laws _ _ (hWittLemma F hF) hFMem hDegDerivMap
  have hCoeffD : (((derivative g).map constWittMap).eval (WittVector.teichmuller p e)).coeff 0 = d :=
      funext fun i => by
    rw [coeff_apply_eq_proj_coeff, proj_eval_map_diagonal]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact eval_coeff_zero_congr2 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map constWittMap).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, hCoeffD, WittVector.teichmuller_coeff_zero]
    funext i; exact (hvEq i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => constWittMap (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have hTeichEF1 : WittChartReduction.wittWeightAtMost p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      witt_span_bound_gen WittChartReduction.filtration_laws none
  have hDiagXF1 : ∀ l, WittChartReduction.wittWeightAtMost p K n F₁ ((1 : ℕ) : ℝ) (constWittMap (x l)) :=
      fun l => witt_span_bound_gen WittChartReduction.filtration_laws (some l)
  have hTeichU0F2 : WittChartReduction.wittWeightAtMost p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) :=
      witt_span_bound_gen WittChartReduction.filtration_laws none
  have hTeichEF2 : WittChartReduction.wittWeightAtMost p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) :=
      witt_span_bound_gen WittChartReduction.filtration_laws (some none)
  have hDiagXF2 : ∀ l, WittChartReduction.wittWeightAtMost p K n F₂ ((1 : ℕ) : ℝ) (constWittMap (x l)) :=
      fun l => witt_span_bound_gen WittChartReduction.filtration_laws (some (some l))
  have hv₁ : WittChartReduction.wittWeightAtMost p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := witt_span_bound_teichmuller (levelBound_mul WittChartReduction.filtration_laws
        (hWittLemma3 F₁ hTeichEF1 hDiagXF1) hTeichEF1)
    rw [hΛ] at h
    exact levelBound_mono WittChartReduction.filtration_laws h (by omega)
  set prodDu := ((derivative g).map constWittMap).eval
      (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with hIndicator
  have hI : WittChartReduction.wittWeightAtMost p K n F₂ ((N + 2 : ℕ) : ℝ) prodDu :=
    levelBound_mono WittChartReduction.filtration_laws (levelBound_mul WittChartReduction.filtration_laws
        (hWittLemma3 F₂ hTeichEF2 hDiagXF2)
        hTeichU0F2) (by omega)
  have hI0 : prodDu.coeff 0 = fun i => (e i)⁻¹ := by
    rw [hIndicator, WittVector.mul_coeff_zero, hCoeffD, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, hu0Def]
    rw [hvEq i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hdNe i), one_mul]
  set epsWitt : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with hEpsDef2
  have hε0 : epsWitt.coeff 0 = e := by rw [hEpsDef2, WittVector.coeff_mk, he]
  have hCoeffEps : (((derivative g).map constWittMap).eval epsWitt).coeff 0 = d := funext fun i => by
    rw [coeff_apply_eq_proj_coeff, proj_eval_map_diagonal, hEpsDef2, proj_mk_pi, hd]
  have hEpsMem : WittChartReduction.wittWeightAtMost p K n F₂ c₂ epsWitt := by
    refine hc₂ p K _ _ F₂ (g.map constWittMap) epsWitt (e * u₀) hDegMap
      (fun m => levelBound_mono WittChartReduction.filtration_laws (hWittLemma2 F₂ hDiagXF2 m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine eq_of_proj_eq fun i => ?_
      rw [proj_eval_map_diagonal, hEpsDef2, proj_mk_pi, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, hCoeffEps]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, hu0Def]
      rw [hvEq i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hdNe i)]
    · rw [hε0]; exact levelBound_mono WittChartReduction.filtration_laws hTeichEF2 (by norm_num)
    · rw [map_mul]; exact levelBound_mono WittChartReduction.filtration_laws
          (levelBound_mul WittChartReduction.filtration_laws hTeichEF2 hTeichU0F2) (by norm_num)
  set zWitt : ζ → WittVector p (Fin N → Ω) :=
      fun w => WittVector.mk p fun j i => (Z i w).coeff j with hZAux4
  have hCoeffSum : ∀ w, (∑ j : Fin (M + 1), constWittMap (x (b w j)) * prodDu ^ (j : ℕ)).coeff 0 = (zWitt w).coeff 0 :=
      fun w => by
    funext i
    rw [sum_diagonal_mul_pow_coeff_zero, hI0]
    simp only [hZAux4, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (fibreInterpInt i w)
    simp only [map_mul, map_pow, map_sum, witt_constantCoeff_eq_coeff_zero] at hz
    exact sum_inv_pow_eq_of_mul_pow _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, WittChartReduction.wittWeightAtMost p K n F₂ c₄ (zWitt w) := fun w => by
    have hA : WittChartReduction.wittWeightAtMost p K n F₂ (M * c₂ : ℕ) (epsWitt ^ M) := levelBound_pow
        WittChartReduction.filtration_laws hEpsMem M
    have hB : WittChartReduction.wittWeightAtMost p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), constWittMap (x (b w j)) * epsWitt ^ (M - j))) :=
      witt_span_bound_neg WittChartReduction.filtration_laws (levelBound_sum WittChartReduction.filtration_laws _ _
          fun j _ => levelBound_mono WittChartReduction.filtration_laws
        (levelBound_mul WittChartReduction.filtration_laws (hDiagXF2 _) (levelBound_pow WittChartReduction.filtration_laws hEpsMem (M -
            j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : WittChartReduction.wittWeightAtMost p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), constWittMap (x (b w j)) * prodDu ^ (j : ℕ)) :=
      levelBound_sum WittChartReduction.filtration_laws _ _ fun j _ => levelBound_mono WittChartReduction.filtration_laws
        (levelBound_mul WittChartReduction.filtration_laws (hDiagXF2 _) (levelBound_pow WittChartReduction.filtration_laws hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (epsWitt ^ M) * X + C
        (-(∑ j : Fin (M + 1), constWittMap (x (b w j)) * epsWitt ^ (M - j))))
      (zWitt w) ((prodDu ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine witt_span_bound_add WittChartReduction.filtration_laws ?_ ?_
      · split_ifs
        · exact levelBound_mono WittChartReduction.filtration_laws hA ((Nat.le_add_left _ 1).trans
            (Nat.le_add_right _ _))
        · exact levelBound_zero _
      · split_ifs
        · exact levelBound_mono WittChartReduction.filtration_laws hB (Nat.le_add_right _ _)
        · exact levelBound_zero _
    · refine eq_of_proj_eq fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, hEpsDef2, hZAux4, proj_mk_pi,
          proj_diagonal]
      rw [fibreInterpInt i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [witt_pow_coeff_zero2, witt_pow_coeff_zero2, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hCoeffSum w]
      exact levelBound_mono WittChartReduction.filtration_laws (witt_span_bound_teichmuller hΨ)
        (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact levelBound_mono WittChartReduction.filtration_laws (witt_span_bound_teichmuller (levelBound_pow
        WittChartReduction.filtration_laws hI M))
          (Nat.le_add_left _ _)
  have hEvZ : ev K (fun _ : ζ => n) zWitt R = fun i => ev K _ (Z i) R := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ zWitt R) = ev K _ (Z i) R
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem :
      (fun i => ev K _ (Z i) R : Fin N → Ω) ∈ WittChartReduction.evaluatedFiltration p K n F₂
          ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (WittChartReduction.filtration_laws p K n _ _ F₂).2.2.2.2.2.2.2 ζ zWitt c₄ k hZc
        (Submodule.mem_map_of_mem hRBound)
    rw [AlgHom.toLinearMap_apply, hEvZ] at h
    exact (WittChartReduction.filtration_laws p K n _ _ F₂).1 (by push_cast; linarith) h
  have hInterp := WittChartReduction.clear_teichmuller_inverse_weight p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2)
      (c₄ * k + 1) hn hvu hv₁ _ hmem
  have hCoeffRep : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, witt_constantCoeff_eq_coeff_zero]
  have hfin := WittChartReduction.sum_mem_filtration_of_adjoined_root x e hn hCoeffRep hInterp
  have key : ∑ i, (WittChartReduction.rootDerivativeProduct ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i)
      R =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun i => ev K _ (Z i) R : Fin N → Ω) i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul, witt_pow_coeff_zero2, hvDef]
  rw [key]
  exact hfin

end ArithBounds.ProjectiveEstimates.OrderedLevels
