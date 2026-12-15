/- Reading edition
Combines discrete norm bounds, ultrametric theta product inequalities, and torsion action
hypotheses to obtain a global p-adic theta maximum attained in every two-torsion translate
class.
-/

import P.ExplicitBounds.P.PadicRootsOfUnityAndNormDescent
import P.ExplicitBounds.B.BlockPeriodsAndSymplecticLatticeBases
import P.ExplicitBounds.T.ThetaTranslateNormComparison

namespace ArithBounds.CoordinateBoundParameters

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]
section

def divisionLattice2 (n : Type) (m : ℕ) : AddSubgroup (RationalCoordinatePair n) :=
  (integerLattice2 n).comap (nsmulAddMonoidHom m)

omit [Fintype n] [DecidableEq n] in
theorem division_lattice_mono_of_dvd {m m' : ℕ} (h : m ∣ m') :
    divisionLattice2 n m ≤ divisionLattice2 n m' := fun a ha => by
  obtain ⟨c, rfl⟩ := h
  change (m * c) • a ∈ integerLattice2 n
  rw [mul_comm, mul_smul]
  exact (integerLattice2 n).nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem inv_smul_mem_division_lattice {m r : ℕ} (hr : r ≠ 0) {a : RationalCoordinatePair n}
    (h : a ∈ divisionLattice2 n m) : (r : ℚ)⁻¹ • a ∈ divisionLattice2 n (m * r) := by
  change (m * r) • _ ∈ integerLattice2 n
  rwa [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ (Nat.cast_ne_zero.2 hr)]

omit [DecidableEq n] in
theorem exists_finite_division_representatives {m : ℕ} (hm : m ≠ 0) :
    ∃ F : Set (RationalCoordinatePair n), F.Finite ∧ ∀ a ∈ divisionLattice2 n m, ∃ t ∈ F,
      a - t ∈ integerLattice2 n := by
  let A : Set ℚ := (fun k : ℤ => (k : ℚ) / m) '' Set.Ico 0 m
  have hA : A.Finite := (Set.finite_Ico _ _).image _
  have m0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have k : ∀ x : ℚ, m • x ∈ AddSubgroup.zmultiples (1 : ℚ) →
      ∃ t ∈ A, x - t ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x ⟨z, hz⟩
    refine ⟨_, ⟨z % m, ⟨Int.emod_nonneg _ m0, Int.emod_lt_of_pos _ (by omega)⟩, rfl⟩, z / m, ?_⟩
    have := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv z m)
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hz ⊢
    have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
    field_simp
    linear_combination this + hz
  refine ⟨_, (Set.Finite.pi' fun _ : n => hA).prod (Set.Finite.pi' fun _ : n => hA), fun a ha => ?_⟩
  choose t t1 t2 using fun i => k _ (ha.1 i trivial)
  choose s s1 s2 using fun i => k _ (ha.2 i trivial)
  exact ⟨(t, s), ⟨t1, s1⟩, fun i _ => t2 i, fun i _ => s2 i⟩

omit [DecidableEq n] in
theorem periodic_max_on_division_lattice {m : ℕ} (hm : m ≠ 0) {g : RationalCoordinatePair n →
    ℝ} (hg : ∀ a, ∀ l ∈ integerLattice2 n, g (a + l) = g a) :
    ∃ a ∈ divisionLattice2 n m, ∀ a' ∈ divisionLattice2 n m, g a' ≤ g a := by
  obtain ⟨F, f1, f2⟩ := exists_finite_division_representatives (n := n) hm
  have : (g '' divisionLattice2 n m).Finite := (f1.image g).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨t, t1, t2⟩ := f2 a ha
    exact ⟨t, t1, by rw [← hg t _ t2, add_sub_cancel]⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this ⟨_, 0, zero_mem _, rfl⟩
  exact ⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩

theorem exists_extrema_of_bounded_zpow {A : Type} {ρ m M : ℝ} (hρ : 1 < ρ) (hm : 0 < m)
    {S : Set A} (hS : S.Nonempty)
    {g : A → ℝ} (h : ∀ a ∈ S, m ≤ g a ∧ g a ≤ M ∧ (g a = 0 ∨ ∃ z : ℤ, g a = ρ ^ z)) :
    (∃ a ∈ S, ∀ a' ∈ S, g a' ≤ g a) ∧ ∃ a ∈ S, ∀ a' ∈ S, g a ≤ g a' := by
  obtain ⟨z₁, h₁, -⟩ := exists_mem_Ico_zpow hm hρ
  obtain ⟨z₂, -, h₂⟩ := exists_mem_Ico_zpow (hm.trans_le (le_max_left m M)) hρ
  have : (g '' S).Finite := ((Set.finite_Icc z₁ (z₂ + 1)).image (ρ ^ ·)).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨hEval65, hApplied8, hLower8 | ⟨z, hLower8⟩⟩ := h a ha
    · linarith
    · rw [hLower8] at hEval65 hApplied8
      exact ⟨z, ⟨(zpow_le_zpow_iff_right₀ hρ).1 (h₁.trans hEval65), (zpow_le_zpow_iff_right₀ hρ).1
        (hApplied8.trans ((le_max_right m M).trans h₂.le))⟩, hLower8.symm⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this (hS.image g)
  obtain ⟨_, ⟨b, hb, rfl⟩, k'⟩ := Set.exists_min_image _ id this (hS.image g)
  exact ⟨⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩, b, hb, fun a' h => k' _ ⟨a', h, rfl⟩⟩

omit [DecidableEq n] in
theorem exists_common_translate_maximum {q : ℕ} {f : RationalCoordinatePair n → ℝ} (hfNe : ∀ a,
    0 ≤ f a) (f1 : ∀ a, f (-a) = f a)
    (f2 : ∀ a, ∀ l ∈ integerLattice2 n, f (a + l) = f a)
    (hSizeBound8 : ∀ z c s, s = ((q + 2 : ℕ) : ℚ)⁻¹ • (z + (2 * q + 3) • c) →
      ∃ β ∈ divisionLattice2 n (q + 2),
      f z * f c ^ (2 * q + 3) ≤ f (z - s + β) * f (c - s + β) ^ (2 * q + 3))
    (hVolumeBound : ∀ a b c s, s = b + ((q + 2 : ℕ) : ℚ)⁻¹ • q • c → ∃ β ∈ divisionLattice2 n (q + 2),
      f a * (f a * (f b ^ (q + 2) * f c ^ q)) ≤
        f (a - s + β) * (f (-a - s + β) * (f (b - s + β) ^ (q + 2) * f (c - s + β) ^ q)))
    {j : ℕ} {C : ℝ} (hl : ∀ a, ∀ b ∈ divisionLattice2 n ((q + 2) ^ (j + 1)),
      ∃ b' ∈ divisionLattice2 n ((q + 2) ^ j), 0 < f (a + b') ∧ f (a + b) ≤ C * f (a + b'))
    {N : ℕ} (hN : N ≠ 0) {ρ : ℝ} (hρ : 1 < ρ)
    (hWitness : ∀ i, ∀ a ∈ divisionLattice2 n (N * (q + 2) ^ i), f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z) :
    ∃ M, 0 < M ∧ ∀ a ∈ divisionLattice2 n N, (∀ b ∈ divisionLattice2 n (q + 2), f (a + b) ≤ M) ∧
      ∃ b ∈ divisionLattice2 n (q + 2), f (a + b) = M := by
  set r := q + 2 with hr
  have hRNe : r ≠ 0 := by omega
  have reindexRat : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hRNe
  have p0 : ∀ i, r ^ i ≠ 0 := fun i => pow_ne_zero i hRNe
  let W : ℕ → AddSubgroup (RationalCoordinatePair n) := fun i => divisionLattice2 n (N * r ^ i)
  have mappedPoly : Monotone W :=
    fun i i' h => division_lattice_mono_of_dvd (mul_dvd_mul_left N (pow_dvd_pow r h))
  have LatticeModel : ∀ {i i'}, i ≤ i' → divisionLattice2 n (r ^ i) ≤ W i' := fun h =>
    division_lattice_mono_of_dvd ((pow_dvd_pow r h).mul_left N)
  have L1 : ∀ i, divisionLattice2 n r ≤ divisionLattice2 n (r ^ (i + 1)) :=
    fun i => division_lattice_mono_of_dvd (dvd_pow_self r i.succ_ne_zero)
  have SameWeightHeightLe : ∀ {i a}, a ∈ divisionLattice2 n (r ^ i) →
    (r : ℚ)⁻¹ • a ∈ divisionLattice2 n (r ^ (i + 1)) := fun h => inv_smul_mem_division_lattice hRNe h
  let V := ⨆ i, W i
  have hMemSupIff : ∀ {a}, a ∈ V ↔ ∃ i, a ∈ W i := AddSubgroup.mem_iSup_of_directed mappedPoly.directed_le
  have CanonicalHeights2 : ∀ {i}, divisionLattice2 n (r ^ i) ≤ V := fun {i} => (LatticeModel le_rfl).trans (le_iSup W i)
  have hTLeV2 : divisionLattice2 n r ≤ V := (L1 0).trans CanonicalHeights2
  have hInvSmulMem : ∀ {a}, a ∈ V → (r : ℚ)⁻¹ • a ∈ V := fun h => by
    obtain ⟨i, hi⟩ := hMemSupIff.1 h
    exact hMemSupIff.2 ⟨i + 1, by
      simpa only [W, pow_succ, mul_assoc] using inv_smul_mem_division_lattice hRNe hi⟩
  have hValueZeroOrPow : ∀ a ∈ V, f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z := fun a h => (hMemSupIff.1 h).elim fun i => hWitness i a
  choose B hInW2 hPhiBound16 using fun i a => periodic_max_on_division_lattice (p0 i) (g := fun b =>
    f (a + b))
    fun b l hl => by rw [← add_assoc, f2 _ l hl]
  let φ : ℕ → RationalCoordinatePair n → ℝ := fun i a => f (a + B i a)
  have swapLabel : ∀ a b, ∀ l ∈ integerLattice2 n, f (a + l + b) = f (a + b) := fun a b l hl => by
    rw [add_right_comm, f2 _ l hl]
  have hPeriodic : ∀ i a, ∀ l ∈ integerLattice2 n, φ i (a + l) = φ i a := fun i a l hl => le_antisymm
    ((swapLabel a _ l hl).trans_le (hPhiBound16 i a _ (hInW2 i _)))
    ((swapLabel a _ l hl).symm.trans_le (hPhiBound16 i (a + l) _ (hInW2 i a)))
  obtain ⟨c₀, c1, c2, -⟩ := hl 0 0 (zero_mem _)
  rw [zero_add] at c2
  have up : ∃ K, ∀ a ∈ V, f a ≤ K := by
    refine ⟨max 1 (φ (j + 1) 0 ^ (q + 3) / f c₀ ^ q), fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := hMemSupIff.1 h
    obtain ⟨a, a1, a2⟩ :=
      periodic_max_on_division_lattice (mul_ne_zero hN (p0 (i + j + 1))) f2
    refine (a2 a' (mappedPoly (by omega) hi)).trans (le_max_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_))
    replace h1 := (not_le.1 h1).le
    obtain ⟨β, hBase75, hNormSub3⟩ := hVolumeBound a a c₀ _ rfl
    have t1 := SameWeightHeightLe (nsmul_mem c1 q)
    generalize (r : ℚ)⁻¹ • q • c₀ = t at t1 hNormSub3
    have t2 : t ∈ W (i + j + 1) := LatticeModel (by omega) t1
    have hBetaMem14 : β ∈ W (i + j + 1) := LatticeModel (by omega) (L1 j hBase75)
    have e1 : f (a - (a + t) + β) ≤ φ (j + 1) 0 := by
      convert hPhiBound16 (j + 1) 0 _ (sub_mem (L1 j hBase75) t1) using 2
      abel
    have e2 := a2 _ (add_mem (sub_mem (neg_mem a1) (add_mem a1 t2)) hBetaMem14)
    have e3 := a2 _ (add_mem (sub_mem (LatticeModel (by omega) c1) (add_mem a1 t2)) hBetaMem14)
    have hEstimate12 : f a ^ (q + 1) * (f a ^ 3 * f c₀ ^ q) ≤ f a ^ (q + 1) * φ (j + 1) 0 ^ (q + 3) := by
      calc _ = f a * (f a * (f a ^ r * f c₀ ^ q)) := by rw [hr]; ring
        _ ≤ φ (j + 1) 0 * (f a * (φ (j + 1) 0 ^ r * f a ^ q)) := hNormSub3.trans (mul_le_mul e1
          (mul_le_mul e2 (mul_le_mul (pow_le_pow_left₀ (hfNe _) e1 _) (pow_le_pow_left₀ (hfNe _) e3 _)
            (pow_nonneg (hfNe _) _) (pow_nonneg (hfNe _) _)) (mul_nonneg (pow_nonneg (hfNe _) _)
              (pow_nonneg (hfNe _) _)) (hfNe _)) (mul_nonneg (hfNe _) (mul_nonneg (pow_nonneg (hfNe _) _)
                (pow_nonneg (hfNe _) _))) (hfNe _))
        _ = _ := by rw [hr]; ring
    rw [le_div_iff₀ (pow_pos c2 q)]
    refine le_trans ?_ (le_of_mul_le_mul_left hEstimate12 (pow_pos (by linarith) _))
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h1 three_ne_zero) (pow_pos c2 q).le
  obtain ⟨K, hK⟩ := up
  obtain ⟨⟨c, ⟨hPairRel, finiteness_branch_of_auxiliary_results⟩, slotLabels⟩, -⟩ :=
    exists_extrema_of_bounded_zpow hρ c2 (S := {a | a ∈ V ∧ f c₀ ≤ f a})
    ⟨c₀, CanonicalHeights2 c1, le_rfl⟩ fun a h => ⟨h.2, hK a h.1, hValueZeroOrPow a h.1⟩
  have M0 : 0 < f c := c2.trans_le finiteness_branch_of_auxiliary_results
  have hM : ∀ a ∈ V, f a ≤ f c := fun a h =>
    (le_total (f c₀) (f a)).elim (fun k => slotLabels a ⟨h, k⟩) fun k => k.trans finiteness_branch_of_auxiliary_results
  have I : ∀ i, ∀ a ∈ V, ∀ y ∈ V, φ i (r • (y - a) - (2 * q + 3) • y) * f y ^ (2 * q + 3) ≤
      f c * φ (i + 1) a ^ (2 * q + 3) := fun i a ha y hy => by
    have hCombMem : r • (y - a) - (2 * q + 3) • y ∈ V :=
      sub_mem (nsmul_mem (sub_mem hy ha) _) (nsmul_mem hy _)
    have x1 := hInW2 i (r • (y - a) - (2 * q + 3) • y)
    obtain ⟨β, hBase75, hNormSub3⟩ := hSizeBound8 (r • (y - a) - (2 * q + 3) • y + B i (r • (y - a) - (2 * q + 3) • y)) y
      (y - a + (r : ℚ)⁻¹ • B i (r • (y - a) - (2 * q + 3) • y)) (by
        rw [add_right_comm, sub_add_cancel, smul_add, ← Nat.cast_smul_eq_nsmul ℚ r,
          inv_smul_smul₀ reindexRat])
    refine hNormSub3.trans (mul_le_mul (hM _ (add_mem (sub_mem (add_mem hCombMem (CanonicalHeights2 x1))
      (add_mem (sub_mem hy ha) (CanonicalHeights2 (SameWeightHeightLe x1)))) (hTLeV2 hBase75))) (pow_le_pow_left₀ (hfNe _) ?_ _)
      (pow_nonneg (hfNe _) _) M0.le)
    exact (congrArg f (by abel)).trans_le (hPhiBound16 (i + 1) a _ (sub_mem (L1 i hBase75) (SameWeightHeightLe x1)))
  have hPhiPos : ∀ a, 0 < φ j a := fun a => by
    obtain ⟨b, hEval65, hApplied8, -⟩ := hl a 0 (zero_mem _)
    exact hApplied8.trans_le (hPhiBound16 j a b hEval65)
  have hPhiSuccLe : ∀ a, φ (j + 1) a ≤ max C 1 * φ j a := fun a => by
    obtain ⟨b, hEval65, hApplied8, hLower8⟩ := hl a _ (hInW2 (j + 1) a)
    exact hLower8.trans (mul_le_mul (le_max_left _ _) (hPhiBound16 j a b hEval65) hApplied8.le (by positivity))
  have lo : ∃ m, 0 < m ∧ ∀ a ∈ V, m ≤ φ j a := by
    refine ⟨min 1 (f c₀ ^ (2 * q + 3) / (f c * max C 1 ^ (2 * q + 3))), by positivity,
      fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := hMemSupIff.1 h
    obtain ⟨a, a1, a2⟩ :=
      periodic_max_on_division_lattice (mul_ne_zero hN (p0 (i + j))) (g := fun a =>
      -φ j a)
      fun a l hl => by rw [hPeriodic j a l hl]
    simp only [neg_le_neg_iff] at a2
    refine le_trans (min_le_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_)) (a2 a' (mappedPoly (by omega) hi))
    replace h1 := (not_le.1 h1).le
    have hc0MemW : c₀ ∈ W (i + j) := LatticeModel (by omega) c1
    have e1 := a2 _ (sub_mem (nsmul_mem (sub_mem hc0MemW a1) r) (nsmul_mem hc0MemW (2 * q + 3)))
    have e2 := I j a (le_iSup W _ a1) c₀ (CanonicalHeights2 c1)
    have e3 := hPhiPos a
    have hEstimate12 : φ j a * f c₀ ^ (2 * q + 3) ≤
        φ j a * (φ j a ^ (2 * q + 2) * (f c * max C 1 ^ (2 * q + 3))) :=
      calc _ ≤ _ := mul_le_mul_of_nonneg_right e1 (pow_pos c2 _).le
        _ ≤ _ := e2
        _ ≤ f c * (max C 1 * φ j a) ^ (2 * q + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hfNe _) (hPhiSuccLe a) _) M0.le
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity)]
    exact (le_of_mul_le_mul_left hEstimate12 e3).trans (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one e3.le h1 (by omega)) (by positivity))
  obtain ⟨m, m0, hm⟩ := lo
  have val : ∀ i, ∀ a ∈ V, m ≤ φ (j + i) a ∧ φ (j + i) a ≤ f c ∧
      (φ (j + i) a = 0 ∨ ∃ z : ℤ, φ (j + i) a = ρ ^ z) := fun i a h =>
    ⟨(hm a h).trans (hPhiBound16 _ a _ (division_lattice_mono_of_dvd (pow_dvd_pow r (by omega)) (hInW2 j a))),
      hM _ (add_mem h (CanonicalHeights2 (hInW2 _ _))), hValueZeroOrPow _ (add_mem h (CanonicalHeights2 (hInW2 _ _)))⟩
  choose u u1 hLeMul3 using fun i =>
    (exists_extrema_of_bounded_zpow hρ m0 (S := (V : Set (RationalCoordinatePair n))) ⟨0,
      V.zero_mem⟩ (val i)).2
  obtain ⟨⟨i, -, hi⟩, -⟩ := exists_extrema_of_bounded_zpow hρ m0 (S := Set.univ) ⟨0, trivial⟩
    (g := fun i => φ (j + i) (u i)) fun i _ => val i _ (u1 i)
  have top : ∀ a ∈ V, ∃ x ∈ divisionLattice2 n (r ^ (j + (i + 1))), f (a + x) = f c := fun a h => by
    refine ⟨_, hInW2 _ a, le_antisymm (val (i + 1) a h).2.1 (le_trans ?_ (hLeMul3 (i + 1) a h))⟩
    have e1 := I (j + i) _ (u1 (i + 1)) c hPairRel
    have e2 := (hi (i + 1) trivial).trans (hLeMul3 i _ (sub_mem (nsmul_mem (sub_mem hPairRel (u1 (i + 1))) r)
      (nsmul_mem hPairRel (2 * q + 3))))
    have e3 := m0.trans_le (val (i + 1) _ (u1 (i + 1))).1
    have hEstimate12 := (mul_le_mul_of_nonneg_right e2 (pow_pos M0 (2 * q + 3)).le).trans e1
    change _ ≤ f c * φ (j + (i + 1)) _ ^ _ at hEstimate12
    generalize φ (j + (i + 1)) (u (i + 1)) = μ at e3 hEstimate12
    refine le_of_pow_le_pow_left₀ (n := 2 * q + 2) (by omega) e3.le
      (le_of_mul_le_mul_left ?_ (mul_pos e3 M0))
    exact (by ring : _ = _).trans_le (hEstimate12.trans_eq (by ring))
  have tV := hInvSmulMem (nsmul_mem hPairRel q)
  have step : ∀ a ∈ V, ∀ b ∈ V, f a = f c → f b = f c →
      ∃ β ∈ divisionLattice2 n r, f (a - (b + (r : ℚ)⁻¹ • q • c) + β) = f c :=
        fun a ha b hb e e' => by
    obtain ⟨β, hBase75, hNormSub3⟩ := hVolumeBound a b c _ rfl
    have k : ∀ x ∈ V, f (x - (b + (r : ℚ)⁻¹ • q • c) + β) ≤ f c := fun x hx =>
      hM _ (add_mem (sub_mem hx (add_mem hb tV)) (hTLeV2 hBase75))
    refine ⟨β, hBase75, le_antisymm (k a ha) (le_of_mul_le_mul_right (a := f c * (f c ^ r * f c ^ q))
      ?_ (by positivity))⟩
    rw [e, e'] at hNormSub3
    refine hNormSub3.trans (mul_le_mul_of_nonneg_left (mul_le_mul (k _ (neg_mem ha)) (mul_le_mul
      (pow_le_pow_left₀ (hfNe _) (k b hb) _) (pow_le_pow_left₀ (hfNe _) (k c hPairRel) _)
      (pow_nonneg (hfNe _) _) (by positivity)) (mul_nonneg (pow_nonneg (hfNe _) _)
        (pow_nonneg (hfNe _) _)) M0.le) (hfNe _))
  generalize (r : ℚ)⁻¹ • q • c = t at tV step
  let H : RationalCoordinatePair n → Prop := fun a => a ∈ V ∧ ∃ β ∈ divisionLattice2 n r, f (a + t + β) = f c
  have Ha : ∀ a b, H a → H b → H (a + b) := by
    rintro a b ⟨a1, α, a2, a3⟩ ⟨hBase75, β, hNormSub3, hBetaMem14⟩
    obtain ⟨γ, g1, g2⟩ := step _ (add_mem (add_mem a1 tV) (hTLeV2 a2)) _
      (neg_mem (add_mem (add_mem hBase75 tV) (hTLeV2 hNormSub3))) a3 ((f1 _).trans hBetaMem14)
    refine ⟨add_mem a1 hBase75, α + β + γ, add_mem (add_mem a2 hNormSub3) g1, ?_⟩
    convert g2 using 2
    abel
  have Hn : ∀ a k, H a → H ((k + 1) • a) := fun a k h => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [succ_nsmul]; exact Ha _ _ ih h
  have all : ∀ a ∈ V, H a := fun a h => by
    have : ∀ k, ∃ a' ∈ V, r ^ k • a' = a := fun k => by
      induction k with
      | zero => exact ⟨a, h, by simp⟩
      | succ k ih =>
        obtain ⟨a', hEval65, hApplied8⟩ := ih
        exact ⟨_, hInvSmulMem hEval65, by
          rw [pow_succ, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ reindexRat, hApplied8]⟩
    obtain ⟨a', hEval65, hApplied8⟩ := this (j + (i + 1))
    obtain ⟨x, x1, hxSpec⟩ := top _ (add_mem hEval65 tV)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (p0 (j + (i + 1)))
    obtain ⟨-, β, hBase75, hNormSub3⟩ := Hn (a' + x) k ⟨add_mem hEval65 (CanonicalHeights2 x1), 0, zero_mem _, by
      rw [add_zero, add_right_comm, hxSpec]⟩
    rw [← Nat.succ_eq_add_one, ← hk, smul_add, hApplied8, add_right_comm a, add_right_comm _ _ β,
      f2 _ (_ • x) x1] at hNormSub3
    exact ⟨h, β, hBase75, hNormSub3⟩
  refine ⟨f c, M0, fun a ha => ?_⟩
  have haMemV : a ∈ V := hMemSupIff.2 ⟨0, by simpa [W] using ha⟩
  obtain ⟨-, β, hBase75, hNormSub3⟩ := all _ (sub_mem haMemV tV)
  exact ⟨fun b hb => hM _ (add_mem haMemV (hTLeV2 hb)), β, hBase75, by rwa [sub_add_cancel] at hNormSub3⟩

variable {k : Type} [NormedField k] {r : ℕ} {e : ℚ → k} {θ : RationalCoordinatePair n → k}

theorem norm_theta_phase_eq_one2 (h : RationalThetaLaws r e θ) (s : ℚ) : ‖e s‖ = 1 := by
  have e1 : ‖e 1‖ = 1 := by simp [h.one]
  have e0 : ‖e 0‖ = 1 := by
    have := congrArg norm (h.add 1 0)
    rwa [add_zero, norm_mul, e1, one_mul, eq_comm] at this
  have p : ∀ (m : ℕ) t, ‖e (m * t)‖ = ‖e t‖ ^ m := fun m t => by
    induction m with
    | zero => simpa using e0
    | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, norm_mul, ih, pow_succ]
  have z : ∀ m : ℕ, ‖e m‖ = 1 := fun m => by simpa [e1] using p m 1
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) s.den_ne_zero, ← p, mul_comm, Rat.mul_den_eq_num]
  obtain ⟨m, k | k⟩ := s.num.eq_nat_or_neg <;> rw [k]
  · exact z m
  · have := congrArg norm (h.add (-m) m)
    rw [neg_add_cancel, norm_mul, z, e0, mul_one] at this
    simpa using this.symm

theorem exists_translate_prod_norm_ge [IsUltrametricDist k] (h : RationalThetaLaws r e θ)
    (hr : r ≠ 0) (h₁ : ‖(r : k)‖ = 1) {ι : Type}
    [Fintype ι] (hι : Fintype.card ι = 2 * r) (v : ι → RationalCoordinatePair n) :
    ∃ β ∈ divisionLattice2 n r, ∏ i, ‖θ (v i)‖ ≤ ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + β)‖ := by
  have reindexRat : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have : NeZero r := ⟨hr⟩
  let σ := (Fintype.equivFinOfCardEq hι).symm
  obtain ⟨c, hc⟩ := h.hSixProd
  have e1 := congrArg norm (hc fun i => v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j)
  have e2 : ∑ i, (v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j) = -∑ j, v j := by
    rw [Finset.sum_sub_distrib, σ.sum_comp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ reindexRat, two_smul]
    abel
  obtain ⟨b, hb⟩ := Finite.exists_max fun b : BoundedCoordinatePair n r =>
    ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + boundedToRationalPair b)‖
  refine ⟨boundedToRationalPair b, ⟨fun i _ => ⟨(b.1 i : ℕ), ?_⟩, fun i _ => ⟨(b.2 i : ℕ), ?_⟩⟩, ?_⟩
  · simp [boundedToRationalPair, mul_div_cancel₀ _ reindexRat]
  · simp [boundedToRationalPair, mul_div_cancel₀ _ reindexRat]
  simp only [e2, smul_neg, sub_neg_eq_add, sub_add_cancel, norm_mul, norm_pow, h₁, one_pow, one_mul,
    norm_prod] at e1
  rw [← σ.prod_comp, e1]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b' _ => ?_
  rw [norm_mul, norm_theta_phase_eq_one2 h, one_mul, norm_prod]
  exact (σ.prod_comp fun i => ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + boundedToRationalPair b')‖).trans_le
    (hb b')

end

theorem RationalThetaLaws.exists_global_theta_norm_maximum {k : Type} [NormedField k]
    [IsUltrametricDist k] {r : ℕ} {e : ℚ → k}
    {θ : RationalCoordinatePair n → k} (h : RationalThetaLaws r e θ) (hr : 2 ≤ r) (h₁ : ‖(r : k)‖ = 1)
      (h₂ : HasThetaTranslateNormBound r θ)
    (h₃ : ∀ N : ℕ, N ≠ 0 → ∃ ρ : ℝ, 1 < ρ ∧ ∀ a j, (N * r ^ j) • a ∈ integerLattice2 n →
      θ a = 0 ∨ ∃ z : ℤ, ‖θ a‖ = ρ ^ z) :
    ∃ a₀, θ a₀ ≠ 0 ∧ ∀ a, ‖θ a‖ ≤ ‖θ a₀‖ ∧ ∃ b, r • b ∈ integerLattice2 n ∧
      ‖θ (a + b)‖ = ‖θ a₀‖ := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  obtain ⟨j, C, hl⟩ := h₂
  have reindexRat : ((q + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have f2 : ∀ a, ∀ l ∈ integerLattice2 n, ‖θ (a + l)‖ = ‖θ a‖ := fun a l hl => by
    rw [h.hPeriodic18 a l hl, norm_mul, norm_theta_phase_eq_one2 h, one_mul]
  have key : ∀ N : ℕ, N ≠ 0 → ∃ M, 0 < M ∧ ∀ a ∈ divisionLattice2 n N,
    (∀ b ∈ divisionLattice2 n (q + 2), ‖θ (a + b)‖ ≤ M) ∧
      ∃ b ∈ divisionLattice2 n (q + 2), ‖θ (a + b)‖ = M := fun N hN => by
    obtain ⟨ρ, hρ, hWitness⟩ := h₃ N hN
    refine exists_common_translate_maximum (f := fun a => ‖θ a‖) (fun _ =>
      norm_nonneg _) (fun a => by rw [h.even]) f2 ?_ ?_
      (j := j) (C := C) (fun a b hb => (hl a b hb).imp fun _ k =>
        ⟨k.1, norm_pos_iff.2 k.2.1, k.2.2⟩) hN hρ
      fun i a ha => (hWitness a i ha).imp_left norm_eq_zero.2
    · rintro z c _ rfl
      simpa only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
        exists_translate_prod_norm_ge h (by omega) h₁ (ι := Option (Fin (2 * q + 3))) (by
          simp; ring) fun o => o.elim z fun _ => c
    · rintro a b c _ rfl
      have := exists_translate_prod_norm_ge h (by
        omega) h₁ (ι := Option (Option (Fin (q + 2) ⊕ Fin q))) (by simp; ring)
        fun o => o.elim a fun o => o.elim (-a) (Sum.elim (fun _ => b) fun _ => c)
      simp only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum_type,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h.even, add_neg_cancel_left] at this
      rwa [smul_add, ← Nat.cast_smul_eq_nsmul ℚ (q + 2), inv_smul_smul₀ reindexRat] at this
  obtain ⟨M, M0, hM⟩ := key 1 one_ne_zero
  obtain ⟨hEval65, a₀, hApplied8, hLower8⟩ := hM 0 (zero_mem _)
  simp only [zero_add] at hEval65 hLower8
  refine ⟨a₀, norm_pos_iff.1 (hLower8 ▸ M0), fun a => ?_⟩
  obtain ⟨N, hN, ha⟩ : ∃ N : ℕ, N ≠ 0 ∧ a ∈ divisionLattice2 n N := by
    have : ∀ (x : ℚ) (N : ℕ), x.den ∣ N → N • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
      rintro x _ ⟨c, rfl⟩
      exact ⟨c * x.num, by simp [← Rat.mul_den_eq_num]; ring⟩
    exact ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _), fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)⟩
  obtain ⟨M', -, hM'⟩ := key N hN
  obtain ⟨hZeroProp, b, hbMem, hbLe⟩ := hM' 0 (zero_mem _)
  simp only [zero_add] at hZeroProp hbLe
  obtain rfl : M' = ‖θ a₀‖ := le_antisymm (hbLe ▸ hLower8 ▸ hEval65 b hbMem) (hZeroProp _ hApplied8)
  exact ⟨by simpa using (hM' a ha).1 0 (zero_mem _), (hM' a ha).2⟩

end ArithBounds.CoordinateBoundParameters

section

open ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgebraicIntermediateField} [NumberField M] {E : ℚ →
    RationalAlgebraicClosure} {θ : RationalCoordinatePair n → RationalAlgebraicClosure}
  {Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)} {e : RationalAlgebraicClosure →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RationalCoordinatePair n)} {R : Finset (RationalCoordinatePair n)} {F : RealCoordinatePair n → ℂ}

def FixesTorsion2 (Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n))
    (g : absoluteFixingGroup M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem exists_theta_lift_fixing_divisors (h : ArithmeticThetaData E θ Φ) (g : absoluteFixingGroup M) {N : ℕ}
    (hN : N ≠ 0) : ∃ U, respectsThetaAndPairingOnTorsion E θ g.1 N U ∧
    (∀ a : RationalCoordinatePair n, N • a ∈ integerLattice2 n → Φ g a = U a) ∧
      ∀ A, A ∣ N → FixesTorsion2 Φ g A → ∀ a, A • a ∈ integerLattice2 n →
        U a - a ∈ integerLattice2 n := by
  obtain ⟨U, u1, hLeMul3⟩ := h.law g N hN
  refine ⟨U, u1, hLeMul3, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← hLeMul3 a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem smul_mem_lattice_of_dvd {A B : ℕ} (h : A ∣ B) {a : RationalCoordinatePair n}
    (ha : A • a ∈ integerLattice2 n) : B • a ∈ integerLattice2 n :=
  division_lattice_mono_of_dvd h ha

theorem theta_fixed_of_fixes_twice_square (h : ArithmeticThetaData E θ Φ) {g : absoluteFixingGroup M} {m : ℕ}
    (hm : m ≠ 0) (f : FixesTorsion2 Φ g (2 * m ^ 2))
    {a : RationalCoordinatePair n} (ha : m • a ∈ integerLattice2 n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, hLeU⟩ := exists_theta_lift_fixing_divisors h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, one_le_y, y2, hCubeAux⟩ := exists_lattice_shift_trivial_phase2 (h.hThetaRel2 2 le_rfl) hm (hLeU _ dvd_rfl f) ha
  rw [(u1.2 a (smul_mem_lattice_of_dvd ⟨2 * m, by ring⟩ ha)).1, y2,
    (h.hThetaRel2 2 le_rfl).hPeriodic18 _ _ one_le_y, hCubeAux, one_mul]

theorem fixes_torsion_mul_two_pow2 {g : absoluteFixingGroup M} {A : ℕ} (hA : A ≠ 0) (h₁ : FixesTorsion2 Φ g A)
    (h₂ : ∀ j, FixesTorsion2 Φ g (2 ^ j)) (j : ℕ) : FixesTorsion2 Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := exists_coprime_mul_pow_dvd (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem exists_number_field_fixing_torsion2 (h : ArithmeticThetaData E θ Φ) {A : ℕ} (hA : A ≠ 0) :
    ∃ (K : AlgebraicIntermediateField) (_ : NumberField K) (le : M ≤ K),
    ∀ g : absoluteFixingGroup K, FixesTorsion2 Φ (transfer15 le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set RationalAlgebraicClosure)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set RationalAlgebraicClosure), ⟨⟩, le_sup_left, fun g =>
    hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem exists_padic_theta_max_at_two_torsion (h : ArithmeticThetaData E θ Φ)
    (k : ComplexThetaRealization e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : RationalAlgebraicClosure →+* PadicAlgCl l) (u : ∀ g : absoluteFixingGroup M, IsResiduePowerAction ι 1 g.1 → ∀ j,
      FixesTorsion2 Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ integerLattice2 n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ integerLattice2 n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, hMax2⟩ :=
    (theta_laws_map (h.hThetaRel2 2 le_rfl) ι).exists_global_theta_norm_maximum le_rfl
    (padic_norm_nat_eq_one_of_not_dvd2 h2)
    (theta_translate_norm_bound_of_model k.sg le_rfl e k.hFourier ι) fun N hPos13 => by
      obtain ⟨K, _, le, hK⟩ := exists_number_field_fixing_torsion2 h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, rho4, hρ⟩ := exists_padic_norm_base ι K
      refine ⟨ρ, rho4, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := IndexSet.inertia_fixed_norm_descent K l ι (θ a) fun g hg =>
        theta_fixed_of_fixes_twice_square h (g := transfer15 le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact fixes_torsion_mul_two_pow2 (by positivity) (hK g) (u _ hg) _) ha
      by_cases w0 : w = 0
      · left
        simpa [w0] using hw
      · exact Or.inr (hw ▸ hρ w w0)
  obtain ⟨b, hBase75, hNormSub3⟩ := (hMax2 0).2
  rw [zero_add] at hNormSub3
  refine ⟨b, hBase75, fun d => z0 (norm_eq_zero.1 (by rw [← hNormSub3, d, map_zero, norm_zero])), ?_⟩
  rwa [hNormSub3]

end ArithBounds.CoordinateBoundParameters

end
