/- Reading edition
Proves how wedge vectors scale under coordinate multiples and matrix changes, develops
spans of initial basis vectors with rigidity criteria, and bounds a logarithm sum from
successive ratio estimates.
-/

module
public import P.Roth.S.SubspaceMinimaAndWedgeRigidity

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem wedge_smul {s : ℕ} (u : Fin s → Fin n → K) (c : Fin s → K) :
    wedge2 (fun a => c a • u a) = (∏ a, c a) • wedge2 u := by
  funext I
  simp only [wedge2, Pi.smul_apply, smul_eq_mul]
  exact Matrix.det_mul_row c _

theorem wedge_matrix_comb_eq_det_smul {s : ℕ} (u : Fin s → Fin n → K) (P : Matrix (Fin s) (Fin s) K) :
    wedge2 (fun b => ∑ a, P a b • u a) = P.det • wedge2 u := by
  funext I
  simp only [wedge2, Pi.smul_apply, smul_eq_mul]
  have e : (Matrix.of fun a b => (∑ c, P c b • u c) (fixedCardSubsetEnumeration n s I a)) =
      (Matrix.of fun a b => u b (fixedCardSubsetEnumeration n s I a)) * P := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e, Matrix.det_mul, mul_comm]

theorem selectedFormsWedge_smul {R k : ℕ} (L : Fin R → Fin n → K) (m : Fin R → K) (J : Fin k → Fin R) :
    selectedRowMinors (fun r => m r • L r) J = (∏ a, m (J a)) • selectedRowMinors L J :=
  wedge_smul (fun a => L (J a)) fun a => m (J a)

theorem wedgeVanishingSubspace_smul_forms {R k : ℕ} (L : Fin R → Fin n → K) {m : Fin R → K}
    (hm : ∀ r, m r ≠ 0) (om : Fin (n.choose k) → K) :
    wedgeConstraintSpace (fun r => m r • L r) om = wedgeConstraintSpace L om := by
  have hc : ∀ J : Fin k → Fin R, (∏ a, m (J a)) ≠ 0 := fun J =>
    Finset.prod_ne_zero_iff.mpr fun a _ => hm (J a)
  ext omega2
  show (∀ J : Fin k → Fin R, selectedRowMinors (fun r => m r • L r) J ⬝ᵥ om = 0 →
      selectedRowMinors (fun r => m r • L r) J ⬝ᵥ omega2 = 0) ↔
    ∀ J : Fin k → Fin R, selectedRowMinors L J ⬝ᵥ om = 0 → selectedRowMinors L J ⬝ᵥ omega2 = 0
  simp only [selectedFormsWedge_smul, smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem wedgeVanishingSubspace_smul {R k : ℕ} (L : Fin R → Fin n → K) {c : K} (hc : c ≠ 0)
    (om : Fin (n.choose k) → K) : wedgeConstraintSpace L (c • om) = wedgeConstraintSpace L om := by
  ext omega2
  show (∀ J : Fin k → Fin R, selectedRowMinors L J ⬝ᵥ (c • om) = 0 → selectedRowMinors L J ⬝ᵥ omega2 = 0) ↔
    ∀ J : Fin k → Fin R, selectedRowMinors L J ⬝ᵥ om = 0 → selectedRowMinors L J ⬝ᵥ omega2 = 0
  simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem isRigid_of_wedgeVanishing {R s : ℕ} (L : Fin R → Fin n → K) {T : Submodule K (Fin n → K)}
    (hs : Module.finrank K T = s) {u : Fin s → Fin n → K} (hu : ∀ a, u a ∈ T)
    (hli : LinearIndependent K u) (hbot : T ≠ ⊥) (htop : T ≠ ⊤)
    (hE : wedgeConstraintSpace L (wedge2 u) = Submodule.span K {wedge2 u}) : ImportedIsRigid L T := by
  subst hs
  refine ⟨hbot, htop, ?_⟩
  have hLinIndep : LinearIndependent K (fun a => (⟨u a, hu a⟩ : T)) :=
    LinearIndependent.of_comp T.subtype hli
  let e := basisOfLinearIndependentOfCardEqFinrank' _ hLinIndep (Fintype.card_fin _)
  let e' := Module.finBasisOfFinrankEq K T rfl
  have he : ∀ i, ((e i : T) : Fin n → K) = u i := fun i => by
    simp [e]
  have hcol : submoduleBasisVectors T = fun j => ∑ i, e.toMatrix e' i j • u i := by
    funext j
    calc submoduleBasisVectors T j = ((e' j : T) : Fin n → K) := rfl
      _ = ((∑ i, e.toMatrix e' i j • e i : T) : Fin n → K) := by
          rw [e.sum_toMatrix_smul_self e' j]
      _ = ∑ i, e.toMatrix e' i j • u i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, he]
  have hDetUnit : IsUnit (e.toMatrix e').det := by
    rw [← Module.Basis.det_apply]
    exact e.isUnit_det e'
  rw [hcol, wedge_matrix_comb_eq_det_smul, wedgeVanishingSubspace_smul L hDetUnit.ne_zero, hE,
    Submodule.span_singleton_smul_eq hDetUnit]

theorem span_initialVectors (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K (Set.range (initialRows x k hk)) = transformedFamily x k := by
  unfold transformedFamily initialRows
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.castLE hk a, a.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, congrArg x (Fin.ext rfl)⟩

theorem finrank_transformedFamily {x : Fin n → Fin n → K} (hli : LinearIndependent K x) {k : ℕ}
    (hk : k ≤ n) : Module.finrank K (transformedFamily x k) = k := by
  have h := hli.comp _ (Fin.castLE_injective hk)
  rw [← span_initialVectors x hk, finrank_span_eq_card (b := initialRows x k hk) h, Fintype.card_fin]

theorem transformedFamily_mono (x : Fin n → Fin n → K) {k k' : ℕ} (h : k ≤ k') : transformedFamily x k ≤ transformedFamily x k' :=
  Submodule.span_mono (Set.image_mono fun j (hj : j.val < k) => lt_of_lt_of_le hj h)

theorem transformedFamily_zero (x : Fin n → Fin n → K) : transformedFamily x 0 = ⊥ := by
  simp [transformedFamily]

theorem transformedFamily_top {x : Fin n → Fin n → K} (hli : LinearIndependent K x) : transformedFamily x n = ⊤ := by
  have e : x '' {j : Fin n | j.val < n} = Set.range x := by
    rw [← Set.image_univ]
    congr 1
    ext j
    simp [j.2]
  rw [transformedFamily, e]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

theorem initialVectors_mem_transformedFamily (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) (a : Fin k) :
    initialRows x k hk a ∈ transformedFamily x k := by
  rw [← span_initialVectors x hk]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem isRigid_transformedFamily {R : ℕ} (L : Fin R → Fin n → K) {x : Fin n → Fin n → K}
    (hli : LinearIndependent K x) {k : ℕ} (hk : k < n) (hkPos4 : 1 ≤ k)
    (hE : wedgeConstraintSpace L (wedge2 (initialRows x k hk.le)) =
      Submodule.span K {wedge2 (initialRows x k hk.le)}) : ImportedIsRigid L (transformedFamily x k) := by
  have hfr := finrank_transformedFamily hli hk.le
  refine isRigid_of_wedgeVanishing L hfr (initialVectors_mem_transformedFamily x hk.le)
    (hli.comp _ (Fin.castLE_injective hk.le)) ?_ ?_ hE
  · intro h0
    rw [h0, finrank_bot] at hfr
    omega
  · intro h0
    rw [h0, finrank_top, Module.finrank_fin_fun] at hfr
    omega

theorem sum_log_le_of_gap_bound {n hK6 : ℕ} (lam : Fin n → ℝ) (hLogHeight2 : ∀ j, 0 < lam j)
    (hlm : Monotone lam) (hOneLeK2 : 1 ≤ hK6) (hKLeN : hK6 ≤ n) (hLogKNonneg2 : ∀ h : hK6 - 1 < n, lam ⟨hK6 - 1, h⟩ ≤ 1)
    {q : ℝ} (hqNonneg : 0 ≤ q)
    (hE : ∀ k (hk : k < n), hK6 ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q) :
    ∑ j : Fin n, Real.log (lam j) ≤ q * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have hLogLamLe : ∀ j (hj : j < n), Real.log (lam ⟨j, hj⟩) ≤ (j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : lam ⟨0, hj⟩ ≤ 1 := (hlm (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans (hLogKNonneg2 (by omega))
      simpa using Real.log_nonpos (hLogHeight2 _).le h1
    | succ j ih =>
      intro hj
      by_cases hjk : j + 1 < hK6
      · have h1 : lam ⟨j + 1, hj⟩ ≤ 1 :=
          (hlm (Fin.mk_le_mk.mpr (by omega))).trans (hLogKNonneg2 (by omega))
        have h2 := Real.log_nonpos (hLogHeight2 _).le h1
        have h3 : 0 ≤ ((j + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hqNonneg
        linarith
      · push_neg at hjk
        have h1 := hE (j + 1) hj hjk
        have h2 := ih (by omega)
        rw [Real.log_div (hLogHeight2 _).ne' (hLogHeight2 _).ne'] at h1
        have e : lam ⟨j + 1 - 1, by omega⟩ = lam ⟨j, by omega⟩ := rfl
        rw [e] at h1
        push_cast
        linarith
  have hSumRangeTwice : ∀ N : ℕ, (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : ∑ j : Fin n, Real.log (lam j) ≤ ∑ j : Fin n, ((j : ℕ) : ℝ) * q :=
    Finset.sum_le_sum fun j _ => hLogLamLe j.val j.isLt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n] at h1
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [hSumRangeTwice n]
  rw [h2] at h1
  linarith

theorem auxiliary_constant_bounds (c₃ c7 cs3 exponent11 n R d t g : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) {M : ℝ}
    (hM : M = ((c₃ : ℝ) + c7 + exponent11 + 1) * ((cs3 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((d : ℝ) + 1) *
      ((R : ℝ) ^ n + 1)) :
    0 ≤ M ∧ (cs3 : ℝ) + 1 + R * (n + cs3 + exponent11) ≤ M ∧
      (g : ℝ) * M ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1) * ((c7 : ℝ) * ((cs3 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * ((t : ℝ) + 1) * ((n : ℝ) * (exponent11 + cs3 + 1) + (c₃ : ℝ) * ((cs3 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hOneLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRLePow : (R : ℝ) ≤ (R : ℝ) ^ n := le_self_pow₀ hOneLeR (by omega)
  have h3 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ c7 := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ cs3 := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ exponent11 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hOneLeProd : (1 : ℝ) ≤ ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n])
  have hMEq : M = ((c₃ : ℝ) + c7 + exponent11 + 1) * ((cs3 : ℝ) + 1) *
      (((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1)) := by
    rw [hM]
    ring
  have f : ∀ a : ℝ, 0 ≤ a → a ≤ (c₃ : ℝ) + c7 + exponent11 + 1 → a * ((cs3 : ℝ) + 1) ≤ M := by
    intro a ha hab
    have e2 : a * ((cs3 : ℝ) + 1) ≤ ((c₃ : ℝ) + c7 + exponent11 + 1) * ((cs3 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab (by linarith)
    have hProdLeM : ((c₃ : ℝ) + c7 + exponent11 + 1) * ((cs3 : ℝ) + 1) ≤ M := by
      rw [hMEq]
      exact le_mul_of_one_le_right (by positivity) hOneLeProd
    linarith
  have hC3LeM : ((c₃ : ℝ) + exponent11 + 1) * ((cs3 : ℝ) + 1) ≤ M := f _ (by positivity) (by linarith)
  have hC7LeM : (c7 : ℝ) * ((cs3 : ℝ) + 1) ≤ M := f _ h7 (by linarith)
  have hMNonneg : 0 ≤ M := le_trans (by positivity) hC3LeM
  have hSizeLeM : (cs3 : ℝ) + 1 + R * (n + cs3 + exponent11) ≤ M := by
    have e1 : 0 ≤ ((cs3 : ℝ) + 1) * ((exponent11 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((R : ℝ) + 1) -
        ((cs3 : ℝ) + 1 + R * (n + cs3 + exponent11)) := by
      ring_nf
      positivity
    have g1 : ((exponent11 : ℝ) + 1) * ((cs3 : ℝ) + 1) * ((n : ℝ) + R + 1) ≤
        ((c₃ : ℝ) + c7 + exponent11 + 1) * ((cs3 : ℝ) + 1) * ((n : ℝ) + R + 1) := by
      have h1 : (0 : ℝ) ≤ ((cs3 : ℝ) + 1) * ((n : ℝ) + R + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (exponent11 : ℝ) + 1 ≤ (c₃ : ℝ) + c7 + exponent11 + 1) h1
      linarith
    have g2 : ((R : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) * ((R : ℝ) ^ n + 1) := by positivity
      linarith
    have hMulLe := mul_le_mul g1 g2 (by positivity) (by positivity)
    rw [hM]
    linarith
  have hOneLeEight : (1 : ℝ) ≤ 8 * n ^ 2 * (t + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) (by linarith)
    linarith
  have hMg : M * (g + 1) ≤ 8 * n ^ 2 * (t + 1) * (M * (g + 1)) :=
    le_mul_of_one_le_left (mul_nonneg hMNonneg (by linarith)) hOneLeEight
  have hP0 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M := by positivity
  have hP1 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M * g := by positivity
  refine ⟨hMNonneg, hSizeLeM, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (g : ℝ) ≤ g + 1) hMNonneg
    linarith
  · have e1 := mul_le_mul_of_nonneg_left hC7LeM
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1))
    linarith
  · have hLinearLe : (n : ℝ) * (exponent11 + cs3 + 1) + (c₃ : ℝ) * ((cs3 : ℝ) + 1) ≤
        ((n : ℝ) + 1) * (((c₃ : ℝ) + exponent11 + 1) * ((cs3 : ℝ) + 1)) := by
      have : 0 ≤ ((n : ℝ) + 1) * (((c₃ : ℝ) + exponent11 + 1) * ((cs3 : ℝ) + 1)) -
          ((n : ℝ) * (exponent11 + cs3 + 1) + (c₃ : ℝ) * ((cs3 : ℝ) + 1)) := by
        ring_nf
        positivity
      linarith
    have hMulBound := mul_le_mul_of_nonneg_left hC3LeM (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have hNSuccLe : (n : ℝ) + 1 ≤ 4 * n ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnR two_ne_zero
      linarith
    have hMulRight := mul_le_mul_of_nonneg_right hNSuccLe hMNonneg
    have hChainLe := mul_le_mul_of_nonneg_left (hLinearLe.trans (hMulBound.trans hMulRight))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    linarith

end ArithmeticCore.Roth2.Subspace2
