/- Reading edition
Defines total degree plus absolute coefficient sum bounds for integer multivariate
polynomials and proves closure under sums, products, powers, determinants and
homogenization, with a marked-degree comparison.
-/

module
public import P.AbelianHeights.A.AtlasCoordinatesAndStageEquations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

section AuxiliaryBounds8

variable {σ : Type*}

def coeffNorm10 (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

def CoeffBounded (D B : ℕ) (p : MvPolynomial σ ℤ) : Prop := p.totalDegree ≤ D ∧ coeffNorm10 p ≤ B

theorem coeffAbsSum_eq_sum_of_subset3 {p : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : coeffNorm10 p = ∑ m ∈ s, (p.coeff m).natAbs := by
  unfold coeffNorm10
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

theorem natAbs_coeff_le_coeffAbsSum (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ coeffNorm10 p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => (p.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, Int.natAbs_zero]
    exact Nat.zero_le _

@[simp] theorem coeffAbsSum_zero2 : coeffNorm10 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffNorm10]

theorem coeffAbsSum_monomial4 (m : σ →₀ ℕ) (c : ℤ) :
    coeffNorm10 (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffNorm10]
  · simp [coeffNorm10, support_monomial, hc]

theorem coeff_norm_add_le12 (p q : MvPolynomial σ ℤ) :
    coeffNorm10 (p + q) ≤ coeffNorm10 p + coeffNorm10 q := by
  classical
  rw [coeffAbsSum_eq_sum_of_subset3 (s := p.support ∪ q.support) support_add,
    coeffAbsSum_eq_sum_of_subset3 (s := p.support ∪ q.support) Finset.subset_union_left,
    coeffAbsSum_eq_sum_of_subset3 (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

@[simp] theorem coeffAbsSum_neg2 (p : MvPolynomial σ ℤ) : coeffNorm10 (-p) = coeffNorm10 p := by
  simp [coeffNorm10, support_neg]

theorem coeff_norm_sum_le12 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm10 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm10 (f i) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (coeff_norm_add_le12 _ _).trans (Nat.add_le_add_left ih _)

theorem coeffAbsSum_mul_le6 (p q : MvPolynomial σ ℤ) :
    coeffNorm10 (p * q) ≤ coeffNorm10 p * coeffNorm10 q := by
  classical
  have hp := p.as_sum
  have hq := q.as_sum
  calc coeffNorm10 (p * q)
      = coeffNorm10 ((∑ i ∈ p.support, monomial i (p.coeff i)) *
          ∑ j ∈ q.support, monomial j (q.coeff j)) := by rw [← hp, ← hq]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support,
          coeffNorm10 (monomial i (p.coeff i) * monomial j (q.coeff j)) := by
        rw [Finset.sum_mul_sum]
        exact (coeff_norm_sum_le12 _ _).trans (Finset.sum_le_sum fun i _ => coeff_norm_sum_le12 _ _)
    _ = ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i).natAbs * (q.coeff j).natAbs := by
        simp [coeffAbsSum_monomial4, Int.natAbs_mul]
    _ = coeffNorm10 p * coeffNorm10 q := by rw [coeffNorm10, coeffNorm10, Finset.sum_mul_sum]

theorem card_support_le_total_degree_succ_pow2 [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  calc p.support.card
      ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => ⇑m) (fun m hm => ?_)
          (fun m _ m' _ h => DFunLike.coe_injective h)
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        dsimp only
        have h2 := le_totalDegree (Finset.mem_coe.mp hm)
        have h1 : m i ≤ m.sum fun _ e => e := by
          by_cases hi : i ∈ m.support
          · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]
            exact Nat.zero_le _
        omega
    _ = (p.totalDegree + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

end AuxiliaryBounds8

namespace CoeffBounded

variable {σ : Type*} {D D' B B' : ℕ} {p q : MvPolynomial σ ℤ}

theorem mono (h : CoeffBounded D B p) (hD : D ≤ D') (hB : B ≤ B') : CoeffBounded D' B' p :=
  ⟨h.1.trans hD, h.2.trans hB⟩

theorem abs_coeff_le (h : CoeffBounded D B p) (m : σ →₀ ℕ) : |p.coeff m| ≤ B := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (natAbs_coeff_le_coeffAbsSum p m).trans h.2

theorem topPath (D B : ℕ) : CoeffBounded D B (0 : MvPolynomial σ ℤ) := by
  exact ⟨by simp, by simp⟩

theorem one2 (D : ℕ) : CoeffBounded D 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply, coeffAbsSum_monomial4]
  rfl

theorem intCast2 (D : ℕ) (c : ℤ) : CoeffBounded D c.natAbs (c : MvPolynomial σ ℤ) := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) c]
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, coeffAbsSum_monomial4]

theorem X (i : σ) : CoeffBounded 1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  have : (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 := rfl
  rw [this, coeffAbsSum_monomial4]
  rfl

theorem add (hp : CoeffBounded D B p) (hq : CoeffBounded D' B' q) :
    CoeffBounded (max D D') (B + B') (p + q) := by
  exact ⟨(totalDegree_add _ _).trans (max_le_max hp.1 hq.1),
    (coeff_norm_add_le12 _ _).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem neg2 (hp : CoeffBounded D B p) : CoeffBounded D B (-p) := by
  exact ⟨by rw [totalDegree_neg]; exact hp.1, by rw [coeffAbsSum_neg2]; exact hp.2⟩

theorem sub2 (hp : CoeffBounded D B p) (hq : CoeffBounded D' B' q) :
    CoeffBounded (max D D') (B + B') (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg2

theorem mul (hp : CoeffBounded D B p) (hq : CoeffBounded D' B' q) :
    CoeffBounded (D + D') (B * B') (p * q) := by
  exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.1),
    (coeffAbsSum_mul_le6 _ _).trans (Nat.mul_le_mul hp.2 hq.2)⟩

theorem pow (hp : CoeffBounded D B p) (n : ℕ) : CoeffBounded (n * D) (B ^ n) (p ^ n) := by
  induction n with
  | zero => simpa using one2 (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hp

theorem sum2 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, CoeffBounded D B (f i)) : CoeffBounded D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using topPath (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem abelianProd {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, CoeffBounded D B (f i)) :
    CoeffBounded (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one2 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

theorem det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, CoeffBounded D B (M i j)) :
    CoeffBounded (Fintype.card n * D) ((Fintype.card n).factorial * B ^ Fintype.card n) M.det := by
  rw [Matrix.det_apply']
  have hPointwise : ∀ s : Equiv.Perm n, CoeffBounded (Fintype.card n * D) (B ^ Fintype.card n)
      (((Equiv.Perm.sign s : ℤ) : MvPolynomial σ ℤ) * ∏ i, M (s i) i) := by
    intro s
    have h1 := (intCast2 (σ := σ) 0 (Equiv.Perm.sign s : ℤ)).mul
      (abelianProd Finset.univ (fun i => M (s i) i) fun i _ => h (s i) i)
    simpa [Int.units_natAbs] using h1
  have h2 := sum2 Finset.univ _ fun s _ => hPointwise s
  simpa [Fintype.card_perm] using h2

theorem of_coeff_bounds [Fintype σ] (hD : p.totalDegree ≤ D) (hB : ∀ m, |p.coeff m| ≤ B) :
    CoeffBounded D ((D + 1) ^ Fintype.card σ * B) p := by
  refine ⟨hD, ?_⟩
  calc coeffNorm10 p ≤ ∑ _m ∈ p.support, B := Finset.sum_le_sum fun m _ => by
          have := hB m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
    _ = p.support.card * B := by simp
    _ ≤ (p.totalDegree + 1) ^ Fintype.card σ * B := Nat.mul_le_mul_right _ (card_support_le_total_degree_succ_pow2 p)
    _ ≤ (D + 1) ^ Fintype.card σ * B :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end CoeffBounded

section Lemmas7

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem markedDegree_le_degree (m : ι →₀ ℕ) : markedDegree T m ≤ m.sum fun _ e => e := by
  unfold markedDegree Finsupp.sum
  exact Finset.sum_le_sum fun i _ => by dsimp only; split_ifs <;> omega

theorem maxMarkedDegree_le_totalDegree (E : MvPolynomial ι ℤ) :
    maxMarkedDegree T E ≤ E.totalDegree := by
  unfold maxMarkedDegree
  exact Finset.sup_le fun m hm => (markedDegree_le_degree T m).trans (le_totalDegree hm)

theorem CoeffBounded.homogenizeTo {D B : ℕ} {E : MvPolynomial ι ℤ} (h : CoeffBounded D B E) (n : ι) (K : ℕ) :
    CoeffBounded (D + K) B (homogenizeTo T n K E) := by
  refine ⟨?_, ?_⟩
  · unfold ArithmeticCore.AbelianHeights2.homogenizeTo
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index rfl]
    have h1 := le_totalDegree hm
    have h2 := h.1
    have h3 : (m.sum fun _ => id) = m.sum fun _ e => e := rfl
    have h4 : id (K - markedDegree T m) = K - markedDegree T m := rfl
    omega
  · unfold ArithmeticCore.AbelianHeights2.homogenizeTo
    refine (coeff_norm_sum_le12 _ _).trans ?_
    simp only [coeffAbsSum_monomial4]
    exact h.2

theorem CoeffBounded.homogenize14 {D B : ℕ} {E : MvPolynomial ι ℤ} (h : CoeffBounded D B E) (n : ι) :
    CoeffBounded (2 * D) B (homogenize14 T n E) := by
  have h1 := h.homogenizeTo T n (maxMarkedDegree T E)
  have h2 := maxMarkedDegree_le_totalDegree T E
  have h3 := h.1
  exact h1.mono (by omega) le_rfl

end Lemmas7

end ArithmeticCore.AbelianHeights2
