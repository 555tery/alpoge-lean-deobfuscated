/- Reading edition
Bounds differences of Witt polynomial evaluations and iterates the resulting contraction
to construct approximate fixed points with controlled coefficient filtrations and residual
weights.
-/

import P.ExplicitBounds.W.WittPerturbationWeightFiltration

noncomputable section

namespace ArithBounds.WittPerturbations
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section trivialFiltration
variable (S : Type) [CommRing S]

private def trivialFiltration : WittAuxiliary.Filtration2 S where
  F x := if 0 ≤ x then ⊤ else ⊥
  one := by simp
  mul {x y a b} ha hb := by
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · simp [add_nonneg hx hy]
      · simp only [hy, ite_false, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]
        exact zero_mem _
    · simp only [hx, ite_false, AddSubgroup.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _

variable {S}

private theorem mem_trivial_filtration_iff {x : ℤ} {a : S} : a ∈ (trivialFiltration S).F x ↔ 0 ≤ x ∨ a = 0 := by
  change a ∈ (if 0 ≤ x then ⊤ else ⊥ : AddSubgroup S) ↔ _
  split_ifs with h <;> simp [h]

private theorem trivial_filtration_mono : Monotone (trivialFiltration S).F := fun _ _ h _ ha =>
  mem_trivial_filtration_iff.2 ((mem_trivial_filtration_iff.1 ha).imp_left h.trans')

private theorem trivial_filtration_degree_zero {p m : ℕ} (a : WittVector p S) : WittAuxiliary.HasWittDegreeBound
    (trivialFiltration S) 0 m a :=
  fun _ _ => mem_trivial_filtration_iff.2 (Or.inl (by simp))

end trivialFiltration

section FilteredWittVectors
variable {p : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R] {F : WittAuxiliary.Filtration2 R} {m : ℕ}

private theorem witt_degree_bound_finsupp_prod_pow (z : σ → WittVector p R) (γ : σ → ℤ)
    (hz : ∀ v, WittAuxiliary.HasWittDegreeBound F (γ v) m (z v)) (d : σ →₀ ℕ) :
    WittAuxiliary.HasWittDegreeBound F (Finsupp.weight γ d) m (d.prod fun v e => z v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WittAuxiliary.HasWittDegreeBound.one2 : WittAuxiliary.HasWittDegreeBound F 0 m (1 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul]
    exact ((hz v).pow k).mul ih

private theorem degree_bound_sub_pow {z z' : WittVector p R} {γ δ : ℤ} (hz : WittAuxiliary.HasWittDegreeBound F γ m z)
    (hz' : WittAuxiliary.HasWittDegreeBound F γ m z') (hd : WittAuxiliary.HasWittDegreeBound F (δ + γ) m (z - z')) (k : ℕ) :
    WittAuxiliary.HasWittDegreeBound F (δ + k * γ) m (z ^ k - z' ^ k) := by
  rcases k with _ | k
  · simpa using (WittAuxiliary.HasWittDegreeBound.topPath : WittAuxiliary.HasWittDegreeBound F δ m (0 : WittVector p R))
  rw [← geom_sum₂_mul]
  refine ((WittAuxiliary.HasWittDegreeBound.sum2 (γ := k * γ) fun i hi => ?_).mul hd).of_eq2 (by push_cast; ring)
  have hi : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ((hz.pow i).mul (hz'.pow (k + 1 - 1 - i))).of_eq2 ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub hi]
  ring

private theorem degree_bound_sub_monomial (z z' : σ → WittVector p R) (γ : σ → ℤ) (δ : ℤ)
    (hz : ∀ v, WittAuxiliary.HasWittDegreeBound F (γ v) m (z v)) (hz' : ∀ v, WittAuxiliary.HasWittDegreeBound F (γ v) m (z' v))
    (hd : ∀ v, WittAuxiliary.HasWittDegreeBound F (δ + γ v) m (z v - z' v)) (d : σ →₀ ℕ) :
    WittAuxiliary.HasWittDegreeBound F (δ + Finsupp.weight γ d) m
      ((d.prod fun v e => z v ^ e) - d.prod fun v e => z' v ^ e) := by
  induction d using Finsupp.induction with
  | zero => simpa using (WittAuxiliary.HasWittDegreeBound.topPath : WittAuxiliary.HasWittDegreeBound F δ m (0 : WittVector p R))
  | single_add v k b _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun v e => z v ^ e) (pow_zero _),
      Finsupp.prod_single_index (h := fun v e => z' v ^ e) (pow_zero _), map_add,
      Finsupp.weight_single, nsmul_eq_mul,
      show ∀ a a' c c' : WittVector p R, a * c - a' * c' = a * (c - c') + (a - a') * c' from
        fun _ _ _ _ => by ring]
    exact ((((hz v).pow k).mul ih).of_eq2 (by ring)).add
      (((degree_bound_sub_pow (hz v) (hz' v) (hd v) k).mul (witt_degree_bound_finsupp_prod_pow z' γ hz' b)).of_eq2 (by ring))

end FilteredWittVectors

section weights

private theorem index_weight_mul_eq_perturbation {p : ℕ} [Fact p.Prime] {κ : Type} {m : ℕ}
    (J : WittMultiIndex fun _ : κ => m + 1) :
    indexWeight p 1 J * (p : ℝ) ^ m = Finsupp.weight (wittCoordWeight3 p) J := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine mul_left_cancel₀ hp ?_
  rw [← index_weight_mul_pow_eq (m + 1) J]
  ring

private theorem weight_sum_elim_constants {ν κ : Type} [Fintype ν] [Fintype κ] (a b : ℤ) (d : ν ⊕ κ →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ : ν => a) fun _ : κ => b) d =
      a * ∑ l, (d (.inl l) : ℤ) + b * ∑ k, (d (.inr k) : ℤ) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, mul_comm]

private theorem one_le_sum_of_ne_zero {ι : Type} [Fintype ι] {f : ι → ℕ} {i : ι} (h : f i ≠ 0) :
    1 ≤ ∑ i, (f i : ℤ) := by
  have := Finset.single_le_sum (fun j _ => Int.natCast_nonneg (f j)) (Finset.mem_univ i)
  omega

end weights

section points
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

variable (p) in
private abbrev scaledWittFiltration {ι : Type} {dep : ι → ℕ} (Φ : WittAuxiliary.Filtration2 S) (k : ℤ) :
    WittAuxiliary.Filtration2 (CoordPolynomial S dep) :=
  coeffFiltration Φ (k • Finsupp.weight (wittCoordWeight3 p))

private theorem witt_degree_bound_map_const {σ : Type} {Φ : WittAuxiliary.Filtration2 S} (w : (σ →₀ ℕ) →+ ℤ) {γ : ℤ} {m : ℕ}
    {a : WittVector p S} (ha : WittAuxiliary.HasWittDegreeBound Φ γ m a) :
    WittAuxiliary.HasWittDegreeBound (coeffFiltration Φ w) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) := fun j hj => by
  rw [WittVector.map_coeff]
  exact const_mem_coeff_filtration w (ha j hj)

private theorem witt_variables_degree_bound_neg {ι : Type} {dep : ι → ℕ} (Φ : WittAuxiliary.Filtration2 S) (k : ℤ) (m : ℕ) (l : ι) :
    WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p Φ k) (-k) m (wittVariables p dep S l) :=
  witt_variables_degree_bound_of_X_mem _ l m fun v _ => X_mem_coeff_filtration v (by simp [Finsupp.weight_single, wittCoordWeight3])

end points

section iteration
variable {p : ℕ} [Fact p.Prime] {S ν κ : Type} [CommRing S] [Fintype ν] [Finite κ] {m : ℕ}
  {N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)}

private theorem eval_preserves_filtered_degree_bounds {Φ : WittAuxiliary.Filtration2 S} (hΦ : Monotone Φ.F) {c : ℕ}
    (hN : ∀ i a, WittAuxiliary.HasWittDegreeBound Φ c m ((N i).coeff a))
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η : CoordinateFamily p ν (CoordPolynomial S fun _ : κ => m + 1)}
    (hc : ∀ i, WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p Φ (2 * c)) (-c) m (η i))
    (h1 : ∀ i, WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1) (-1) m (η i)) (i : ν) :
    WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p Φ (2 * c)) (-c) m
        (eval₂ (WittVector.map C) (Sum.elim η (wittVariables p _ S)) (N i)) ∧
      WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1) (-1) m
        (eval₂ (WittVector.map C) (Sum.elim η (wittVariables p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  have key (d : ν ⊕ κ →₀ ℕ) (hd : d ∈ (N i).support) :
      2 ≤ ∑ l, (d (.inl l) : ℤ) + 2 * ∑ k, (d (.inr k) : ℤ) ∧
        1 ≤ ∑ l, (d (.inl l) : ℤ) + ∑ k, (d (.inr k) : ℤ) := by
    have hA : 0 ≤ ∑ l, (d (.inl l) : ℤ) := by positivity
    have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
    rcases hsupp i d hd with ⟨k, hk⟩ | h
    · constructor <;> linarith [one_le_sum_of_ne_zero (f := fun k => d (.inr k)) hk]
    · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
      constructor <;> linarith
  rw [eval₂_eq]
  constructor <;> refine WittAuxiliary.HasWittDegreeBound.sum2 fun d hd => ?_
  · have hz (v : ν ⊕ κ) : WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p Φ (2 * c))
        (Sum.elim (fun _ : ν => -(c : ℤ)) (fun _ : κ => -(2 * c : ℤ)) v) m
        (Sum.elim η (wittVariables p _ S) v) := by
      rcases v with l | l
      · exact hc l
      · exact witt_variables_degree_bound_neg Φ _ m l
    refine ((witt_degree_bound_map_const _ (hN i d)).mul (witt_degree_bound_finsupp_prod_pow _ _ hz d)).mono
        (coeff_filtration_mono hΦ _) ?_
    rw [weight_sum_elim_constants]
    nlinarith [mul_le_mul_of_nonneg_left (key d hd).1 (Int.natCast_nonneg c)]
  · have hz (v : ν ⊕ κ) : WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1)
        (Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m (Sum.elim η (wittVariables p _ S) v) := by
      rcases v with l | l
      · exact h1 l
      · exact witt_variables_degree_bound_neg (trivialFiltration S) 1 m l
    refine ((witt_degree_bound_map_const _ (trivial_filtration_degree_zero ((N i).coeff d))).mul
        (witt_degree_bound_finsupp_prod_pow _ _ hz d)).mono
      (coeff_filtration_mono trivial_filtration_mono _) ?_
    rw [weight_sum_elim_constants]
    linarith [(key d hd).2]

private theorem eval_difference_improves_weight
    (hsupp : ∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l))
    {η η' : CoordinateFamily p ν (CoordPolynomial S fun _ : κ => m + 1)} {r : ℤ}
    (hη : ∀ i, WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1) (-1) m (η i))
    (hEtaPrimeBound : ∀ i, WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1) (-1) m (η' i))
    (hd : ∀ i, WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1) (-r - 1) m (η i - η' i)) (i : ν) :
    WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1) (-r - 2) m
      (eval₂ (WittVector.map C) (Sum.elim η (wittVariables p _ S)) (N i) -
        eval₂ (WittVector.map C) (Sum.elim η' (wittVariables p _ S)) (N i)) := by
  have := Fintype.ofFinite κ
  rw [eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun d hd' => ?_
  rw [← mul_sub]
  by_cases hA : ∀ l, d (.inl l) = 0
  · have he : (∏ v ∈ d.support, Sum.elim η (wittVariables p _ S) v ^ d v) =
        ∏ v ∈ d.support, Sum.elim η' (wittVariables p _ S) v ^ d v := by
      refine Finset.prod_congr rfl fun v hVMem => ?_
      rcases v with l | l
      · exact absurd (hA l) (Finsupp.mem_support_iff.mp hVMem)
      · rfl
    rw [he, sub_self, mul_zero]
    exact WittAuxiliary.HasWittDegreeBound.topPath
  push Not at hA
  obtain ⟨l, hl⟩ := hA
  have hz (ζ : CoordinateFamily p ν (CoordPolynomial S fun _ : κ => m + 1))
      (hζ : ∀ i, WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1) (-1) m (ζ i)) (v : ν ⊕ κ) :
      WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1) (Sum.elim (fun _ : ν =>
          (-1 : ℤ)) (fun _ : κ => -1) v) m
        (Sum.elim ζ (wittVariables p _ S) v) := by
    rcases v with l | l
    · exact hζ l
    · exact witt_variables_degree_bound_neg (trivialFiltration S) 1 m l
  have hAtIndex (v : ν ⊕ κ) : WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1)
      (-r + Sum.elim (fun _ : ν => (-1 : ℤ)) (fun _ : κ => -1) v) m
      (Sum.elim η (wittVariables p _ S) v - Sum.elim η' (wittVariables p _ S) v) := by
    rcases v with l | l
    · exact (hd l).of_eq2 (by simp only [Sum.elim_inl]; ring)
    · simp only [Sum.elim_inr, sub_self]
      exact WittAuxiliary.HasWittDegreeBound.topPath
  refine ((witt_degree_bound_map_const _ (trivial_filtration_degree_zero ((N i).coeff d))).mul (degree_bound_sub_monomial _ _
      _ _ (hz η hη) (hz η' hEtaPrimeBound) hAtIndex d)).mono (coeff_filtration_mono trivial_filtration_mono _) ?_
  have hB : 0 ≤ ∑ k, (d (.inr k) : ℤ) := by positivity
  have h1 := one_le_sum_of_ne_zero (f := fun l => d (.inl l)) hl
  rw [weight_sum_elim_constants]
  rcases hsupp i d hd' with ⟨k, hk⟩ | h
  · linarith [one_le_sum_of_ne_zero (f := fun k => d (.inr k)) hk]
  · have h2 : (2 : ℤ) ≤ ∑ l, (d (.inl l) : ℤ) := by exact_mod_cast h
    linarith

end iteration

theorem filtered_witt_approximate_fixed_point : FilteredApproximateFixedPoint := by
  intro p _ S ν κ _ _ _ _ Φ m c t N hΦ hN hsupp
  obtain ⟨η, hEtaZero, hη⟩ : ∃ η : ℕ → CoordinateFamily p ν (CoordPolynomial S fun _ : κ => m + 1), η 0 = 0 ∧
      ∀ r i, η (r + 1) i = eval₂ (WittVector.map C) (Sum.elim (η r) (wittVariables p _ S)) (N i) :=
    ⟨fun r => (fun η i => eval₂ (WittVector.map C) (Sum.elim η (wittVariables p _ S)) (N i))^[r] 0, rfl,
      fun r i => congrFun (Function.iterate_succ_apply' _ _ _) i⟩
  have good (r : ℕ) (i : ν) :
      WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p Φ (2 * c)) (-c) m (η r i) ∧
        WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1) (-1) m (η r i) := by
    induction r generalizing i with
    | zero => simpa [hEtaZero] using ⟨WittAuxiliary.HasWittDegreeBound.topPath, WittAuxiliary.HasWittDegreeBound.topPath⟩
    | succ r ih =>
      rw [hη]
      exact eval_preserves_filtered_degree_bounds hΦ hN hsupp (fun i => (ih i).1) (fun i => (ih i).2) i
  have diff (r : ℕ) (i : ν) :
      WittAuxiliary.HasWittDegreeBound (scaledWittFiltration p (trivialFiltration S) 1) (-r - 1) m (η (r + 1) i - η r i) := by
    induction r generalizing i with
    | zero => simpa [hEtaZero] using (good 1 i).2
    | succ r ih =>
      rw [hη (r + 1) i, hη r i]
      exact (eval_difference_improves_weight hsupp (fun i => (good (r + 1) i).2) (fun i => (good r i).2) ih i).of_eq2
        (by push_cast; ring)
  have hPPowPos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  refine ⟨η (t * p ^ m), fun i j hj => ⟨?_, fun J => ?_, ?_⟩⟩
  · rw [weightAtLeast, mem_restrictSupport_iff]
    intro J hIndexJ
    rcases mem_trivial_filtration_iff.1 (mem_coeff_filtration_iff2.1 ((good _ i).2 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, div_le_iff₀ hPPowPos, index_weight_mul_eq_perturbation]
      have h1 : (p : ℤ) ^ j ≤ Finsupp.weight (wittCoordWeight3 p) J := by simpa using h0
      exact_mod_cast h1
    · exact absurd h0 (mem_support_iff.mp hIndexJ)
  · refine hΦ ?_ (mem_coeff_filtration_iff2.1 ((good _ i).1 j hj) J)
    rw [AddMonoidHom.smul_apply, smul_eq_mul, perturbation_weight_eq_sum_slot_degree]
    have h0 : (0 : ℤ) ≤ c * p ^ j := by positivity
    linarith
  · have e : eval₂ (WittVector.map C) (Sum.elim (η (t * p ^ m)) (wittVariables p _ S)) (N i) =
        η (t * p ^ m + 1) i := by
      rw [hη]
    rw [e, ← neg_sub, weightAtLeast, mem_restrictSupport_iff]
    intro J hIndexJ
    rcases mem_trivial_filtration_iff.1 (mem_coeff_filtration_iff2.1 ((diff (t * p ^ m) i).neg2 j hj) J) with h0 | h0
    · rw [Set.mem_ofPred_eq, ← mul_le_mul_iff_of_pos_right hPPowPos, index_weight_mul_eq_perturbation]
      have h1 : (1 : ℤ) ≤ (p : ℤ) ^ j :=
        one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
      have h2 : ((t * p ^ m : ℕ) : ℤ) + 1 ≤ (((t * p ^ m : ℕ) : ℤ) + 1) * (p : ℤ) ^ j :=
        le_mul_of_one_le_right (by positivity) h1
      have h3 : ((t * p ^ m : ℕ) : ℤ) ≤ Finsupp.weight (wittCoordWeight3 p) J := by
        simp only [one_smul] at h0
        linarith
      push_cast at h3
      exact_mod_cast h3
    · exact absurd h0 (mem_support_iff.mp hIndexJ)

end ArithBounds.WittPerturbations
