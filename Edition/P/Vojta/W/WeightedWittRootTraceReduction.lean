/- Reading edition
Combines weighted span laws, simple root estimates, Teichmüller inverse clearing, and
filtered root sums to derive the weighted root trace reduction.
-/

module
public import P.Vojta.U.UnramifiedPeriodReductionFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial

section Laws
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private theorem witt_weight_bound_mono (hL : weightedSpanLawsStatement) {c c' : ℝ} {a : WittVector p S} (h : WittWeightBound p K n x c a)
    (hc : c ≤ c') : WittWeightBound p K n x c' a := fun j hj => by
  have hle : c * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ c' * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by gcongr
  exact (hL p K n η S x).1 hle (h j hj)

private theorem weightedSpanBound_mono (hL : weightedSpanLawsStatement) {c c' : ℕ} {a : WittVector p S} (h : WittWeightBound p K n x c a)
    (hc : c ≤ c') : WittWeightBound p K n x c' a :=
  witt_weight_bound_mono hL h (Nat.cast_le.2 hc)

private theorem witt_weight_bound_zero (c : ℝ) : WittWeightBound p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _

private theorem witt_weight_bound_generator (hL : weightedSpanLawsStatement) (l : η) : WittWeightBound p K n x ((1 : ℕ) : ℝ) (x l) := by
  rw [Nat.cast_one]; exact (hL p K n η S x).2.2.2.1 l

private theorem witt_weight_bound_int_cast (hL : weightedSpanLawsStatement) (c : ℕ) (m : ℤ) : WittWeightBound p K n x c (m : WittVector p S) :=
  witt_weight_bound_mono hL ((hL p K n η S x).2.2.2.2.1 m) (Nat.cast_nonneg c)

private theorem weightedSpanBound_add (hL : weightedSpanLawsStatement) {c : ℕ} {a b : WittVector p S} (ha : WittWeightBound p K n x c a)
    (hb : WittWeightBound p K n x c b) : WittWeightBound p K n x c (a + b) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a b ha hb).1

private theorem weightedSpanBound_neg (hL : weightedSpanLawsStatement) {c : ℕ} {a : WittVector p S} (ha : WittWeightBound p K n x c a) :
    WittWeightBound p K n x c (-a) :=
  ((hL p K n η S x).2.2.2.2.2.1 c a a ha ha).2

private theorem witt_weight_bound_mul (hL : weightedSpanLawsStatement) {c c' : ℕ} {a b : WittVector p S} (ha : WittWeightBound p K n x c a)
    (hb : WittWeightBound p K n x c' b) : WittWeightBound p K n x (c + c' : ℕ) (a * b) :=
  (hL p K n η S x).2.2.2.2.2.2.1 c c' a b ha hb

private theorem witt_weight_bound_sum (hL : weightedSpanLawsStatement) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, WittWeightBound p K n x c (f i)) : WittWeightBound p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (WittWeightBound p K n x c) (fun _ _ => weightedSpanBound_add hL) (witt_weight_bound_zero _) h

private theorem witt_weight_bound_pow (hL : weightedSpanLawsStatement) {c : ℕ} {a : WittVector p S} (ha : WittWeightBound p K n x c a) (m : ℕ) :
    WittWeightBound p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using witt_weight_bound_int_cast hL (x := x) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact witt_weight_bound_mul hL ih ha

private theorem witt_weight_bound_eval (hL : weightedSpanLawsStatement) {c D : ℕ} (q : (WittVector p S)[X]) (θ : WittVector p S)
    (hq : ∀ m, WittWeightBound p K n x c (q.coeff m)) (hθ : WittWeightBound p K n x c θ) (hD : q.natDegree ≤ D) :
    WittWeightBound p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine witt_weight_bound_sum hL _ _ fun m hm => weightedSpanBound_mono hL (witt_weight_bound_mul hL (hq m) (witt_weight_bound_pow hL hθ m)) ?_
  have hm' : m + 1 ≤ D + 1 := Finset.mem_range.1 hm
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ hm'

private theorem witt_weight_bound_teichmuller_coeff_zero {c : ℝ} {a : WittVector p S} (h : WittWeightBound p K n x c a) :
    WittWeightBound p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]; exact Submodule.zero_mem _

end Laws

section Roots
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem constantCoeff_eq_coeff_zero {R : Type} [CommRing R] (a : WittVector p R) :
    WittVector.constantCoeff a = a.coeff 0 := rfl

private theorem coeff_zero_pow5 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← constantCoeff_eq_coeff_zero, map_pow, constantCoeff_eq_coeff_zero]

private abbrev proj (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev diagonalMap : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeff_apply_eq_proj (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (proj i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem eq_of_proj_eq {a b : WittVector p (Fin N → Ω)} (h : ∀ i, proj i a = proj i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeff_apply_eq_proj, coeff_apply_eq_proj, h]

private theorem proj_diagonalMap (i : Fin N) (a : WittVector p Ω) : proj i (diagonalMap a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_mk (i : Fin N) (f : Fin N → WittVector p Ω) :
    proj i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem proj_eval_map_diagonal (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    proj i ((q.map diagonalMap).eval t) = q.eval (proj i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (proj (p := p) (Ω := Ω) i).comp (diagonalMap (p := p) (Ω := Ω) (N := N)) = RingHom.id _ := RingHom.ext (proj_diagonalMap i)
  rw [this, Polynomial.map_id]

private theorem eval_coeff_zero_congr2 (q : (WittVector p Ω)[X]) {a b : WittVector p Ω} (h : a.coeff 0 = b.coeff 0) :
    (q.eval a).coeff 0 = (q.eval b).coeff 0 := by
  have ha : (q.eval a).coeff 0 = (q.map WittVector.constantCoeff).eval (a.coeff 0) := by
    rw [eval_map, ← constantCoeff_eq_coeff_zero a, eval₂_at_apply]; rfl
  have hb : (q.eval b).coeff 0 = (q.map WittVector.constantCoeff).eval (b.coeff 0) := by
    rw [eval_map, ← constantCoeff_eq_coeff_zero b, eval₂_at_apply]; rfl
  rw [ha, hb, h]

private theorem coeff_zero_sum_diagonal_mul_pow_apply {M : ℕ} (c : Fin (M + 1) → WittVector p Ω) (I : WittVector p (Fin N → Ω))
    (i : Fin N) : (∑ j : Fin (M + 1), diagonalMap (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← constantCoeff_eq_coeff_zero, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, constantCoeff_eq_coeff_zero, constantCoeff_eq_coeff_zero, WittVector.map_coeff]
  rfl

end Roots

private theorem sum_mul_inv_pow_eq_of_mul_pow_eq {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F) (ht : t ≠ 0)
    (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) : ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

theorem weighted_root_trace_reduction : weightedRootTraceReduction := by
  intro hL hR hC hP N M n k hn
  obtain ⟨c₂, hc₂⟩ := hR N 2 n
  obtain ⟨c₄, hc₄⟩ := hR 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), Nat.succ_pos _, ?_⟩
  intro p hp K hK hIndexLeZ η ζ Ω hOmegaPos hKSubset x ε Z a R y hw hx hFibreInterp hRBound hy
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have hDegG : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hVDef⟩ : ∃ v : Fin N → Ω, v = fun i => (lossWeight ε i).coeff 0 := ⟨_, rfl⟩
  have hVMul : ∀ i, v i = d i * e i := fun i => by
    simp only [hVDef, hd, he, lossWeight, ← hg, WittVector.mul_coeff_zero]
  have hvNe : ∀ i, v i ≠ 0 := fun i => by rw [hVDef]; exact hw i
  have hdNe : ∀ i, d i ≠ 0 := fun i => by
    have h := hvNe i; rw [hVMul i] at h; exact left_ne_zero_of_mul h
  have he0 : ∀ i, e i ≠ 0 := fun i => by
    have h := hvNe i; rw [hVMul i] at h; exact right_ne_zero_of_mul h
  obtain ⟨u₀, hu0Def⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, hu0Def]; exact mul_inv_cancel₀ (hvNe i)
  have hWittLemma2 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, WittWeightBound p K n F ((1 : ℕ) : ℝ) (diagonalMap (x l))) → ∀ m, WittWeightBound p K n F ((1 : ℕ) : ℝ) ((g.map diagonalMap).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · have h1 : g.coeff N = 1 := by have h := hgm.coeff_natDegree; rwa [hDegG] at h
      rw [hm, h1, map_one]
      simpa using witt_weight_bound_int_cast (K := K)   (n := n) (x := F) hL 1 1
    · rw [coeff_eq_zero_of_natDegree_lt (hDegG ▸ hm), map_zero]; exact witt_weight_bound_zero _
  have hWittLemma : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, WittWeightBound p K n F ((1 : ℕ) : ℝ) (diagonalMap (x l))) →
        ∀ m, WittWeightBound p K n F ((1 : ℕ) : ℝ) (((derivative g).map diagonalMap).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : WittWeightBound p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using witt_weight_bound_int_cast (K := K) (n := n) (x := F) hL 0 (m + 1)
    simpa using witt_weight_bound_mul hL (hWittLemma2 F hF (m + 1)) h1
  have hDegMap : (g.map (diagonalMap (N := N))).natDegree ≤ N := natDegree_map_le.trans hDegG.le
  have hDegDerivMap : ((derivative g).map (diagonalMap (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [hDegG]; exact Nat.sub_le N 1))
  have hWittLemma3 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      WittWeightBound p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) → (∀ l, WittWeightBound p K n F ((1 : ℕ) : ℝ) (diagonalMap (x l))) →
        WittWeightBound p K n F ((N + 1) * 1 : ℕ) (((derivative g).map diagonalMap).eval (WittVector.teichmuller p e)) :=
    fun F hFBound hF => witt_weight_bound_eval hL _ _ (hWittLemma F hF) hFBound hDegDerivMap
  have hDerivCoeff : (((derivative g).map diagonalMap).eval (WittVector.teichmuller p e)).coeff 0 = d := funext fun i => by
    rw [coeff_apply_eq_proj, proj_eval_map_diagonal]
    simp only [proj, WittVector.map_teichmuller, hd]
    exact eval_coeff_zero_congr2 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map diagonalMap).eval (WittVector.teichmuller p e) * WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, hDerivCoeff, WittVector.teichmuller_coeff_zero]
    funext i; exact (hVMul i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => diagonalMap (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have hTeichESpan : WittWeightBound p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := witt_weight_bound_generator hL none
  have hDiagonalSpan : ∀ l, WittWeightBound p K n F₁ ((1 : ℕ) : ℝ) (diagonalMap (x l)) := fun l => witt_weight_bound_generator hL (some l)
  have hTeichUSpan : WittWeightBound p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := witt_weight_bound_generator hL none
  have hTeichESpan2 : WittWeightBound p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := witt_weight_bound_generator hL (some none)
  have hDiagonalSpan2 : ∀ l, WittWeightBound p K n F₂ ((1 : ℕ) : ℝ) (diagonalMap (x l)) := fun l => witt_weight_bound_generator hL (some (some l))
  have hv₁ : WittWeightBound p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := witt_weight_bound_teichmuller_coeff_zero (witt_weight_bound_mul hL (hWittLemma3 F₁ hTeichESpan hDiagonalSpan) hTeichESpan)
    rw [hΛ] at h
    exact weightedSpanBound_mono hL h (by omega)
  set prodDu := ((derivative g).map diagonalMap).eval (WittVector.teichmuller p e) * WittVector.teichmuller p u₀ with hIndicator
  have hI : WittWeightBound p K n F₂ ((N + 2 : ℕ) : ℝ) prodDu :=
    weightedSpanBound_mono hL (witt_weight_bound_mul hL (hWittLemma3 F₂ hTeichESpan2 hDiagonalSpan2) hTeichUSpan) (by omega)
  have hI0 : prodDu.coeff 0 = fun i => (e i)⁻¹ := by
    rw [hIndicator, WittVector.mul_coeff_zero, hDerivCoeff, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, hu0Def]
    rw [hVMul i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hdNe i), one_mul]
  set epsWitt : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with hEpsDef2
  have hε0 : epsWitt.coeff 0 = e := by rw [hEpsDef2, WittVector.coeff_mk, he]
  have hCoeffEps : (((derivative g).map diagonalMap).eval epsWitt).coeff 0 = d := funext fun i => by
    rw [coeff_apply_eq_proj, proj_eval_map_diagonal, hEpsDef2, proj_mk, hd]
  have hF2Bound : WittWeightBound p K n F₂ c₂ epsWitt := by
    refine hc₂ p K _ _ F₂ (g.map diagonalMap) epsWitt (e * u₀) hDegMap
      (fun m => weightedSpanBound_mono hL (hWittLemma2 F₂ hDiagonalSpan2 m) (by norm_num)) ?_ ?_ ?_ ?_
    · refine eq_of_proj_eq fun i => ?_
      rw [proj_eval_map_diagonal, hEpsDef2, proj_mk, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, hCoeffEps]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, hu0Def]
      rw [hVMul i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hdNe i)]
    · rw [hε0]; exact weightedSpanBound_mono hL hTeichESpan2 (by norm_num)
    · rw [map_mul]; exact weightedSpanBound_mono hL (witt_weight_bound_mul hL hTeichESpan2 hTeichUSpan) (by norm_num)
  set zWitt : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j with hZAux4
  have hCoeffZeroEq : ∀ w, (∑ j : Fin (M + 1), diagonalMap (x (a w j)) * prodDu ^ (j : ℕ)).coeff 0 = (zWitt w).coeff 0 := fun w => by
    funext i
    rw [coeff_zero_sum_diagonal_mul_pow_apply, hI0]
    simp only [hZAux4, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (hFibreInterp i w)
    simp only [map_mul, map_pow, map_sum, constantCoeff_eq_coeff_zero] at hz
    exact sum_mul_inv_pow_eq_of_mul_pow_eq _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, WittWeightBound p K n F₂ c₄ (zWitt w) := fun w => by
    have hA : WittWeightBound p K n F₂ (M * c₂ : ℕ) (epsWitt ^ M) := witt_weight_bound_pow hL hF2Bound M
    have hB : WittWeightBound p K n F₂ (1 + M * c₂ : ℕ) (-(∑ j : Fin (M + 1), diagonalMap (x (a w j)) * epsWitt ^ (M - j))) :=
      weightedSpanBound_neg hL (witt_weight_bound_sum hL _ _ fun j _ => weightedSpanBound_mono hL
        (witt_weight_bound_mul hL (hDiagonalSpan2 _) (witt_weight_bound_pow hL hF2Bound (M - j)))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : WittWeightBound p K n F₂ (1 + M * (N + 2) : ℕ) (∑ j : Fin (M + 1), diagonalMap (x (a w j)) * prodDu ^ (j : ℕ)) :=
      witt_weight_bound_sum hL _ _ fun j _ => weightedSpanBound_mono hL (witt_weight_bound_mul hL (hDiagonalSpan2 _) (witt_weight_bound_pow hL hI j))
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _)
    refine hc₄ p K _ _ F₂ (C (epsWitt ^ M) * X + C (-(∑ j : Fin (M + 1), diagonalMap (x (a w j)) * epsWitt ^ (M - j))))
      (zWitt w) ((prodDu ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine weightedSpanBound_add hL ?_ ?_
      · split_ifs
        · exact weightedSpanBound_mono hL hA ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _))
        · exact witt_weight_bound_zero _
      · split_ifs
        · exact weightedSpanBound_mono hL hB (Nat.le_add_right _ _)
        · exact witt_weight_bound_zero _
    · refine eq_of_proj_eq fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, hEpsDef2, hZAux4, proj_mk, proj_diagonalMap]
      rw [hFibreInterp i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeff_zero_pow5, coeff_zero_pow5, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hCoeffZeroEq w]
      exact weightedSpanBound_mono hL (witt_weight_bound_teichmuller_coeff_zero hΨ) (Nat.add_le_add_right (Nat.le_add_right 1 _) _)
    · exact weightedSpanBound_mono hL (witt_weight_bound_teichmuller_coeff_zero (witt_weight_bound_pow hL hI M)) (Nat.le_add_left _ _)
  have hEvalEqConstY : ev K (fun _ : ζ => n) zWitt R = fun _ => y := funext fun i => by
    show Pi.evalAlgHom K (fun _ => Ω) i (ev K _ zWitt R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ evalSpace p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := (hL p K n _ _ F₂).2.2.2.2.2.2.2 ζ zWitt c₄ k hZc (Submodule.mem_map_of_mem hRBound)
    rw [AlgHom.toLinearMap_apply, hEvalEqConstY] at h
    exact (hL p K n _ _ F₂).1 (by push_cast; linarith) h
  have hSpanEstimate := hC p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _ hmem
  have hCoeffRep : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, constantCoeff_eq_coeff_zero, he]
    rw [h, coeff_map, hl, constantCoeff_eq_coeff_zero]
  have hfin := hP p K n N η Ω x e _ hn hCoeffRep _ hSpanEstimate
  have h1 : (∑ i, lossWeight ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← constantCoeff_eq_coeff_zero, map_sum]; simp only [map_pow, constantCoeff_eq_coeff_zero, hVDef]
  have key : (∑ i, lossWeight ε i ^ (c₄ * k + 1)).coeff 0 ^ p ^ (n - 1) * y =
      ∑ i, (v ^ ((c₄ * k + 1) * p ^ (n - 1)) * fun _ => y : Fin N → Ω) i := by
    rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]
  rw [key]
  exact hfin

end ArithmeticCore.V.PeriodRepresentation
