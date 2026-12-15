/- Reading edition
Bounds degrees and coefficient sizes under polynomial substitution, shearing, weighted
sums and determinants, and identifies the possible entries of a Sylvester matrix.
-/

module
public import P.Consequences.I.IntegralPointCountingInputs
public import P.Arithmetic.B.BoundedShearAndLeadingCoefficient

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open MvPolynomial ArithmeticCore.UniformSelection.PolyNorms ArithmeticCore.UniformSelection.PolyNorms.QuantitativeMatrixDescent

namespace BoundedShearElimination

theorem eval_shear_eq_aeval_cons {Ω : Type} [CommRing Ω] {m : ℕ} (c : Fin m → ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (u : Fin m → Ω) (t : Ω) :
    (shearMatrix c P).eval₂ (aeval u).toRingHom t = aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) P := by
  have h : (Polynomial.eval₂RingHom (aeval u).toRingHom t).comp (shearPolynomial2 c) =
      (aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun k => ?_) fun j => ?_
    · simp
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [shear_hom_apply, shear_X_zero]
      · simp [shear_hom_apply, shear_X_succ, mul_comm]
  exact RingHom.congr_fun h P

theorem sized_iff_degree_and_size_le {σ : Type} (g : ℕ) (h : ℝ) (P : MvPolynomial σ ℤ) :
    Sized2 g h P ↔ P.totalDegree ≤ g ∧ (coeffNatAbsSum5 P : ℝ) ≤ Real.exp h := by
  unfold Sized2 coeffNatAbsSum5
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

theorem size_aeval_le {σ τ : Type} (w : σ → MvPolynomial τ ℤ) {B d : ℕ} (hB : 1 ≤ B)
    (hw : ∀ k, coeffNatAbsSum5 (w k) ≤ B) (P : MvPolynomial σ ℤ) (hP : P.totalDegree ≤ d) :
    coeffNatAbsSum5 (aeval w P) ≤ coeffNatAbsSum5 P * B ^ d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_l1_norm_sum_le _ _).trans ?_
  rw [coeffNatAbsSum5, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul (by rw [C_apply, coeff_l1_norm_monomial]) ?_)
  refine (coeff_l1_norm_prod_le _ _).trans ?_
  calc ∏ k ∈ a.support, coeffNatAbsSum5 (w k ^ a k) ≤ ∏ k ∈ a.support, B ^ a k :=
        Finset.prod_le_prod fun k _ => (coeff_l1_norm_pow_le _ _).trans (Nat.pow_le_pow_left (hw k) _)
    _ = B ^ (a.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ d := Nat.pow_le_pow_right hB ((le_totalDegree ha).trans hP)

theorem finSuccEquiv_coeff_bounds {s : ℕ} (f : MvPolynomial (Fin (s + 1)) ℤ) (k : ℕ) :
    ((finSuccEquiv ℤ s f).coeff k).totalDegree ≤ f.totalDegree ∧
      coeffNatAbsSum5 ((finSuccEquiv ℤ s f).coeff k) ≤ coeffNatAbsSum5 f := by
  classical
  refine ⟨?_, ?_⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le f k h)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold coeffNatAbsSum5
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'

theorem shear_degree_and_coeff_bounds {m g : ℕ} (c : Fin m → ℕ) (hc : ∀ i, c i ≤ g) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (hP : P.totalDegree ≤ g) : (shearMatrix c P).natDegree ≤ g ∧ ∀ j, ((shearMatrix c P).coeff j).totalDegree ≤ g ∧
      coeffNatAbsSum5 ((shearMatrix c P).coeff j) ≤ coeffNatAbsSum5 P * (g + 1) ^ g := by
  have hIndexWeightEq := (total_degree_aeval_linear_le _ (total_degree_shear_subst_le_one c) P).trans hP
  have hw : ∀ j, coeffNatAbsSum5 (Fin.cases (X 0) (fun i => X i.succ + C (c i : ℤ) * X 0) j :
      MvPolynomial (Fin (m + 1)) ℤ) ≤ g + 1 := by
    refine Fin.cases ?_ (fun i => ?_)
    · simp only [Fin.cases_zero]
      rw [coeff_l1_norm_X3]
      omega
    · simp only [Fin.cases_succ]
      refine (coeff_l1_norm_add_le _ _).trans ?_
      rw [coeff_l1_norm_X3, C_mul_X_eq_monomial, coeff_l1_norm_monomial, Int.natAbs_natCast]
      have := hc i
      omega
  refine ⟨?_, fun j => ⟨(finSuccEquiv_coeff_bounds _ j).1.trans hIndexWeightEq, (finSuccEquiv_coeff_bounds _ j).2.trans
    (size_aeval_le _ (by omega) hw P hP)⟩⟩
  rw [shearMatrix, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ 0).trans hIndexWeightEq

theorem det_degree_and_size_bounds {σ : Type} {n D : ℕ} {A : ℝ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hM : ∀ i j, (M i j).totalDegree ≤ D ∧ (coeffNatAbsSum5 (M i j) : ℝ) ≤ A) :
    M.det.totalDegree ≤ n * D ∧ (coeffNatAbsSum5 M.det : ℝ) ≤ n.factorial * A ^ n := by
  have hs : ∀ (v : ℤˣ) (x : MvPolynomial σ ℤ), (v • x).totalDegree = x.totalDegree ∧ coeffNatAbsSum5 (v • x) = coeffNatAbsSum5 x := by
    intro v x
    rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp [coeff_l1_norm_neg, totalDegree_neg]
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_), ?_⟩
  · rw [(hs _ _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (p i) i).totalDegree ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => (hM _ _).1
      _ = n * D := by simp
  · have h1 : (coeffNatAbsSum5 (∑ p : Equiv.Perm (Fin n), Equiv.Perm.sign p • ∏ i, M (p i) i) : ℝ) ≤
        ∑ p : Equiv.Perm (Fin n), ((∏ i, coeffNatAbsSum5 (M (p i) i) : ℕ) : ℝ) := by
      exact_mod_cast (coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by
        rw [(hs _ _).2]; exact coeff_l1_norm_prod_le _ _)
    refine h1.trans ?_
    calc ∑ p : Equiv.Perm (Fin n), ((∏ i, coeffNatAbsSum5 (M (p i) i) : ℕ) : ℝ) ≤ ∑ _p : Equiv.Perm (Fin n), A ^ n :=
          Finset.sum_le_sum fun p _ => by
            push_cast
            calc ∏ i, (coeffNatAbsSum5 (M (p i) i) : ℝ) ≤ ∏ _i : Fin n, A :=
                  Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hM _ _).2
              _ = A ^ n := by simp
      _ = n.factorial * A ^ n := by simp [Fintype.card_perm]

theorem sylvester_entry_coeff_or_zero {R : Type} [CommRing R] (f q : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
    ∃ k, Polynomial.sylvester f q m n i j = f.coeff k ∨ Polynomial.sylvester f q m n i j = q.coeff k ∨
      Polynomial.sylvester f q m n i j = 0 := by
  unfold Polynomial.sylvester
  simp only [Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left]
    split_ifs
    · exact ⟨_, Or.inr (Or.inl rfl)⟩
    · exact ⟨0, Or.inr (Or.inr rfl)⟩
  · simp only [Fin.addCases_right]
    split_ifs
    · exact ⟨_, Or.inl rfl⟩
    · exact ⟨0, Or.inr (Or.inr rfl)⟩

theorem basic_companion {G G' : ℕ → ℕ} (hL : ArithmeticCore.V.Vojta.Lift G G') (g : ℕ) : (g + 1) ^ g ≤ G' g ∧ 2 * g * g ≤ G' g ∧
    2 * g ≤ G' g ∧ (2 * g).factorial * ((g + 1) * (g * g + 1) ^ g * (g + 1) ^ g) ^ (2 * g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[2] g := hG.le_growth_iterate 2 g
  have h1 : 1 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_iterate g)
  have a1 : g + 1 ≤ G^[3] g := hG.val_add_le h0 h1
  have a2 : 2 * g ≤ G^[3] g := hG.val_prod_le_add h2 h0
  have a3 : g * g ≤ G^[3] g := hG.val_prod_le_add h0 h0
  have b1 : (g + 1) ^ g ≤ G^[4] g := hG.twice_pow_le a1 (hG.up h0 (by norm_num))
  have b2 : g * g + 1 ≤ G^[4] g := hG.val_add_le a3 (hG.up h1 (by norm_num))
  have first_index_card_le_two_pow_T : 2 * g * g ≤ G^[4] g := hG.val_prod_le_add a2 (hG.up h0 (by norm_num))
  have first_construction_cost_le_size : (2 * g).factorial ≤ G^[4] g := hG.factorial_le_growth a2
  have c1 : (g * g + 1) ^ g ≤ G^[5] g := hG.twice_pow_le b2 (hG.up h0 (by norm_num))
  have d1 : (g + 1) * (g * g + 1) ^ g ≤ G^[6] g := hG.val_prod_le_add (hG.up a1 (by norm_num)) c1
  have e1 : (g + 1) * (g * g + 1) ^ g * (g + 1) ^ g ≤ G^[7] g := hG.val_prod_le_add d1 (hG.up b1 (by norm_num))
  have f1 : ((g + 1) * (g * g + 1) ^ g * (g + 1) ^ g) ^ (2 * g) ≤ G^[8] g := hG.twice_pow_le e1 (hG.up a2 (by norm_num))
  have g1 := hG.val_prod_le_add (hG.up first_construction_cost_le_size (by norm_num)) f1
  exact ⟨hL.le b1 (by norm_num), hL.le first_index_card_le_two_pow_T (by norm_num), hL.le a2 (by norm_num), hL.le g1 (by norm_num)⟩

theorem weighted_sum_degree_and_size_bounds {m g : ℕ} {h : ℝ} (φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ) (hφ : ∀ k, Sized2 g h (φ k))
    {l : ℕ} (hl : l ≤ g * g) : (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k).totalDegree ≤ g ∧
      (coeffNatAbsSum5 (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) ≤ g * (g * g + 1) ^ g * Real.exp h := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_), ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact ((sized_iff_degree_and_size_le _ _ _).1 (hφ k)).1
  · have hk : ∀ k : Fin g, coeffNatAbsSum5 (C ((l : ℤ) ^ (k : ℕ)) * φ k) ≤ (g * g + 1) ^ g * coeffNatAbsSum5 (φ k) := fun k => by
      refine (coeff_l1_norm_mul_le _ _).trans (Nat.mul_le_mul_right _ ?_)
      rw [C_apply, coeff_l1_norm_monomial, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
    have hsum : (coeffNatAbsSum5 (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) ≤
        ∑ k : Fin g, (((g * g + 1) ^ g * coeffNatAbsSum5 (φ k) : ℕ) : ℝ) := by
      exact_mod_cast (coeff_l1_norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hk k)
    refine hsum.trans ?_
    calc ∑ k : Fin g, (((g * g + 1) ^ g * coeffNatAbsSum5 (φ k) : ℕ) : ℝ) ≤ ∑ _k : Fin g, ((g * g + 1) ^ g * Real.exp h : ℝ) :=
          Finset.sum_le_sum fun k _ => by
            push_cast
            exact mul_le_mul_of_nonneg_left ((sized_iff_degree_and_size_le _ _ _).1 (hφ k)).2 (by positivity)
      _ = g * (g * g + 1) ^ g * Real.exp h := by simp [mul_assoc]

end BoundedShearElimination

open BoundedShearElimination in
theorem elimination_bounds_of_lift : ∀ (G G' : ℕ → ℕ), ArithmeticCore.V.Vojta.Lift G G' → BoundedShearElimination G' := by
  intro G G' hG g m h I hm hh hI hNonzero
  classical
  obtain ⟨f₀, hfZeroMem3, hf₀⟩ := hNonzero
  have hIndexWeightEq : ∀ f ∈ I, f.totalDegree ≤ g := fun f hf => ((sized_iff_degree_and_size_le _ _ _).1 (hI f hf)).1
  obtain ⟨c, a, hc, ha, hlead⟩ := exists_bounded_shear_constant_lead f₀ hf₀
  have hcg : ∀ i, c i ≤ g := fun i => (hc i).trans (hIndexWeightEq f₀ hfZeroMem3)
  obtain ⟨L1, L2, hCoordBounds, LocalUniformization⟩ := basic_companion hG g
  set K : ℕ := (g + 1) * (g * g + 1) ^ g * (g + 1) ^ g with hK
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hExp : 1 ≤ Real.exp h := Real.one_le_exp hh
  set F := shearMatrix c f₀ with hF
  have hFs := shear_degree_and_coeff_bounds c hcg f₀ (hIndexWeightEq f₀ hfZeroMem3)
  have hFc : ∀ j, (F.coeff j).totalDegree ≤ g ∧ (coeffNatAbsSum5 (F.coeff j) : ℝ) ≤ (g + 1) ^ g * Real.exp h := fun j => by
    refine ⟨(hFs.2 j).1, ?_⟩
    have h1 : (coeffNatAbsSum5 (F.coeff j) : ℝ) ≤ (coeffNatAbsSum5 f₀ : ℝ) * (g + 1) ^ g := by exact_mod_cast (hFs.2 j).2
    have h2 := ((sized_iff_degree_and_size_le _ _ _).1 (hI f₀ hfZeroMem3)).2
    nlinarith [pow_pos (show (0 : ℝ) < g + 1 by positivity) g]
  let H : (Fin g → MvPolynomial (Fin (m + 1)) ℤ) → ℕ → Polynomial (MvPolynomial (Fin m) ℤ) :=
    fun φ l => shearMatrix c (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k)
  have hHs : ∀ φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ, (∀ k, φ k ∈ I) → ∀ l ≤ g * g, (H φ l).natDegree ≤ g ∧
      ∀ j, ((H φ l).coeff j).totalDegree ≤ g ∧ (coeffNatAbsSum5 ((H φ l).coeff j) : ℝ) ≤ K * Real.exp h := by
    intro φ hφ l hl
    obtain ⟨hQLower, hQBound⟩ := weighted_sum_degree_and_size_bounds φ (fun k => hI _ (hφ k)) hl
    have hs := shear_degree_and_coeff_bounds c hcg _ hQLower
    refine ⟨hs.1, fun j => ⟨(hs.2 j).1, ?_⟩⟩
    have h1 : (coeffNatAbsSum5 ((H φ l).coeff j) : ℝ) ≤ (coeffNatAbsSum5 (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) * (g + 1) ^ g := by
      exact_mod_cast (hs.2 j).2
    have h2 : (g : ℝ) * (g * g + 1) ^ g * Real.exp h * (g + 1) ^ g ≤ K * Real.exp h := by
      rw [hK]
      push_cast
      have : (g : ℝ) ≤ g + 1 := by linarith
      have hp : (0 : ℝ) ≤ (g * g + 1) ^ g * (g + 1) ^ g * Real.exp h := by positivity
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_right hQBound (by positivity)).trans h2)
  let I' : Set (MvPolynomial (Fin m) ℤ) := {R | ∃ φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ, (∀ k, φ k ∈ I) ∧
    ∃ l ≤ g * g, R = Polynomial.resultant F (H φ l) F.natDegree g}
  refine ⟨c, F, a, I', hcg, ha, hlead, hFs.1, fun j => ?_, ?_, fun Ω _ _ u => ⟨?_, fun hOmegaPos hu => ?_⟩⟩
  ·
    rw [sized_iff_degree_and_size_le]
    refine ⟨(hFc j).1, (hFc j).2.trans ?_⟩
    rw [Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ((g + 1) ^ g : ℝ) ≤ G' g := by exact_mod_cast L1
    exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  ·
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    rw [sized_iff_degree_and_size_le]
    have hA : (0 : ℝ) ≤ K * Real.exp h := by positivity
    have hSylvesterBound := det_degree_and_size_bounds (Polynomial.sylvester F (H φ l) F.natDegree g) (D := g) (A := K * Real.exp h)
      fun i j => by
        obtain ⟨k, hk | hk | hk⟩ := sylvester_entry_coeff_or_zero F (H φ l) F.natDegree g i j <;> rw [hk]
        · refine ⟨(hFc k).1, (hFc k).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
          rw [hK]
          push_cast
          have h1 : (1 : ℝ) ≤ (g + 1) * (g * g + 1) ^ g := one_le_mul_of_one_le_of_one_le (by linarith)
            (one_le_pow₀ (by nlinarith))
          nlinarith [pow_pos (show (0 : ℝ) < g + 1 by positivity) g]
        · exact (hHs φ hφ l hl).2 k
        · exact ⟨by simp, by simpa [coeff_l1_norm_zero] using hA⟩
    have hn : F.natDegree ≤ g := hFs.1
    refine ⟨hSylvesterBound.1.trans (le_trans (by nlinarith) L2), ?_⟩
    have hHeightPos3 : (1 : ℝ) ≤ K * Real.exp h := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hK1) hExp
    calc (coeffNatAbsSum5 (Polynomial.resultant F (H φ l) F.natDegree g) : ℝ)
        ≤ (F.natDegree + g).factorial * (K * Real.exp h) ^ (F.natDegree + g) := hSylvesterBound.2
      _ ≤ (2 * g).factorial * (K * Real.exp h) ^ (2 * g) := by
          refine mul_le_mul (by exact_mod_cast Nat.factorial_le (by omega)) (pow_le_pow_right₀ hHeightPos3 (by omega))
            (by positivity) (by positivity)
      _ = ((2 * g).factorial * K ^ (2 * g) : ℕ) * Real.exp (2 * g * h) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ Real.exp (G' g) * Real.exp (G' g * h) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
          · have : (((2 * g).factorial * K ^ (2 * g) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast LocalUniformization
            exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
          · have : ((2 * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hCoordBounds
            push_cast at this
            nlinarith
      _ = Real.exp (G' g * (1 + h)) := by rw [← Real.exp_add]; ring_nf
  ·
    intro t ht
    have hF0 : F.eval₂ (aeval u).toRingHom t = 0 := by
      rw [hF, eval_shear_eq_aeval_cons]
      exact ht f₀ hfZeroMem3
    refine ⟨?_, hF0⟩
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    have hnd : F.natDegree ≠ 0 := by
      intro h0
      have hc0 : F.coeff 0 = C a := by rw [← hlead, Polynomial.leadingCoeff, h0]
      have : F.eval₂ (aeval u).toRingHom t = (a : Ω) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C, hc0]
        simp
      exact ha (by exact_mod_cast this.symm.trans hF0)
    have hHeightBound2 : (H φ l).eval₂ (aeval u).toRingHom t = 0 := by
      simp only [H]
      rw [eval_shear_eq_aeval_cons, map_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [map_mul, ht (φ k) (hφ k), mul_zero]
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (m := F.natDegree) (n := g)
      (F.map (aeval u).toRingHom) ((H φ l).map (aeval u).toRingHom) Polynomial.natDegree_map_le
      (Polynomial.natDegree_map_le.trans (hHs φ hφ l hl).1) (Or.inl hnd)
    have hRealization := congrArg (Polynomial.eval t) hpq
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval_map, hF0,
      hHeightBound2, Polynomial.eval_C, Polynomial.resultant_map_map] at hRealization
    simpa using hRealization.symm
  ·
    by_contra hno
    have hψ : ∀ t : Ω, ∃ f ∈ I, aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) f ≠ 0 := by
      intro t
      by_contra h'
      exact hno ⟨t, fun f hf => not_not.1 fun hNonzero => h' ⟨f, hf, hNonzero⟩⟩
    choose ψ hAux31 hPsiNonneg using hψ
    set evalHom2 := (aeval u : MvPolynomial (Fin m) ℤ →ₐ[ℤ] Ω).toRingHom with hKer4
    have hlc : evalHom2 F.leadingCoeff ≠ 0 := by
      rw [hlead]
      simpa [evalHom2] using ha
    have hFMapDegree : (F.map evalHom2).natDegree = F.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc
    have hFMapNe : F.map evalHom2 ≠ 0 := fun h0 => hlc (by
      have := Polynomial.coeff_map (p := F) evalHom2 F.natDegree
      rw [h0, Polynomial.coeff_zero] at this
      exact this.symm)
    set S := (F.map evalHom2).roots.toFinset with hS
    have hSAux6 : S.card ≤ g := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hFMapDegree ▸ hFs.1))
    let φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ := fun k =>
      if hk : (k : ℕ) < S.card then ψ (S.equivFin.symm ⟨k, hk⟩) else f₀
    have hIdealAux2 : ∀ k, φ k ∈ I := fun k => by
      simp only [φ]
      split_ifs
      exacts [hAux31 _, hfZeroMem3]
    have hAux : ∀ t ∈ S, ∃ k : Fin g, aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) (φ k) ≠ 0 := by
      intro t ht
      refine ⟨⟨S.equivFin ⟨t, ht⟩, (S.equivFin ⟨t, ht⟩).2.trans_le hSAux6⟩, ?_⟩
      simp only [φ, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact hPsiNonneg t
    let V : Ω → Polynomial Ω := fun t => ∑ k : Fin g,
      Polynomial.C (aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) (φ k)) * Polynomial.X ^ (k : ℕ)
    have hV : ∀ (t : Ω) (l : ℕ), (H φ l).eval₂ evalHom2 t = (V t).eval (l : Ω) := by
      intro t l
      simp only [H, V, evalHom2]
      rw [eval_shear_eq_aeval_cons, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, aeval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      congr 1
      simp
    have hVNontrivial : ∀ t ∈ S, V t ≠ 0 := by
      intro t ht hV0
      obtain ⟨k, hk⟩ := hAux t ht
      apply hk
      have := congrArg (fun p => Polynomial.coeff p (k : ℕ)) hV0
      simp only [V, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm])
        (fun h => absurd (Finset.mem_univ k) h)] at this
      simpa using this
    have hDiffWeight : ∀ t ∈ S, (V t).natDegree ≤ g := fun t ht =>
      ((Polynomial.natDegree_lt_iff_degree_lt (hVNontrivial t ht)).2 (Polynomial.degree_sum_fin_lt _)).le
    let B : Finset Ω := S.biUnion fun t => (V t).roots.toFinset
    have hB : B.card ≤ g * g := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ t ∈ S, (V t).roots.toFinset.card ≤ ∑ _t ∈ S, g := Finset.sum_le_sum fun t ht =>
            (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hDiffWeight t ht))
        _ = S.card * g := by simp
        _ ≤ g * g := Nat.mul_le_mul_right _ hSAux6
    let Λ : Finset Ω := (Finset.range (g * g + 1)).image fun l : ℕ => (l : Ω)
    have hΛ : Λ.card = g * g + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    obtain ⟨x, hLambdaAux6, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := Λ) (by omega)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hLambdaAux6
    have hl' : l ≤ g * g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hR := hu _ ⟨φ, hIdealAux2, l, hl', rfl⟩
    have hR' : Polynomial.resultant (F.map evalHom2) ((H φ l).map evalHom2) (F.map evalHom2).natDegree g = 0 := by
      rw [hFMapDegree, Polynomial.resultant_map_map]
      exact hR
    rw [Polynomial.resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_map_le.trans (hHs φ hIdealAux2 l hl').1)
      (IsAlgClosed.splits _)] at hR'
    rcases mul_eq_zero.1 hR' with h1 | h1
    · exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 hFMapNe) h1
    · obtain ⟨t, ht, hZeroTerm⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h1)
      rw [Polynomial.eval_map, hV] at hZeroTerm
      have htS : t ∈ S := Multiset.mem_toFinset.2 ht
      exact hxB (Finset.mem_biUnion.2 ⟨t, htS, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hVNontrivial t htS)).2 hZeroTerm)⟩)

end ArithmeticResults.IntegralPointCounting
