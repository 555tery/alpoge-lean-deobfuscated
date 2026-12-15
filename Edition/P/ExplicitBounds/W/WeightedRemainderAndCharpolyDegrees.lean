/- Reading edition
Shows that reduction modulo a suitably weighted monic polynomial preserves weighted degree
bounds and applies matrix characteristic polynomial estimates to bound coefficient
degrees.
-/

import P.ExplicitBounds.M.MultiplicationCharacteristicPolynomial
import P.ExplicitBounds.A.AdjoinRootNormBaseChange

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

variable {R : Type} [CommRing R]

private def weightedDegreeAtMost (d : ℕ) (p : R[X][X]) (e : ℤ) : Prop :=
  ∀ b, p.coeff b ≠ 0 → ((p.coeff b).natDegree : ℤ) + d * b ≤ e

private lemma weightedDegreeAtMost.mono {d : ℕ} {p : R[X][X]} {e e' : ℤ} (h : weightedDegreeAtMost d p e) (he : e ≤ e') :
    weightedDegreeAtMost d p e' := fun b hb => (h b hb).trans he

private lemma weighted_degree_zero (d : ℕ) (e : ℤ) : weightedDegreeAtMost d (0 : R[X][X]) e := fun b hb => by
  simp at hb

private lemma weightedDegreeAtMost.add {d : ℕ} {p q : R[X][X]} {e : ℤ} (hp : weightedDegreeAtMost d p e) (hq :
    weightedDegreeAtMost d q e) :
    weightedDegreeAtMost d (p + q) e := by
  intro b hb
  rw [coeff_add] at hb ⊢
  by_cases h1 : p.coeff b = 0
  · rw [h1, zero_add] at hb ⊢
    exact hq b hb
  by_cases h2 : q.coeff b = 0
  · rw [h2, add_zero] at hb ⊢
    exact hp b hb
  have hPb := hp b h1
  have h2' := hq b h2
  rcases le_max_iff.mp (natDegree_add_le (p.coeff b) (q.coeff b)) with h | h
  · have : ((p.coeff b + q.coeff b).natDegree : ℤ) ≤ (p.coeff b).natDegree := by exact_mod_cast h
    linarith
  · have : ((p.coeff b + q.coeff b).natDegree : ℤ) ≤ (q.coeff b).natDegree := by exact_mod_cast h
    linarith

private lemma weightedDegreeAtMost.neg2 {d : ℕ} {p : R[X][X]} {e : ℤ} (hp : weightedDegreeAtMost d p e) :
    weightedDegreeAtMost d (-p) e := by
  intro b hb
  rw [coeff_neg, neg_ne_zero] at hb
  rw [coeff_neg, natDegree_neg]
  exact hp b hb

private lemma weightedDegreeAtMost.sub2 {d : ℕ} {p q : R[X][X]} {e : ℤ} (hp : weightedDegreeAtMost d p e) (hq :
    weightedDegreeAtMost d q e) :
    weightedDegreeAtMost d (p - q) e := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg2

private lemma nat_degree_sum_le_int {ι : Type*} (s : Finset ι) (f : ι → R[X]) (n : ℤ) (h0 : 0 ≤ n)
    (h : ∀ i ∈ s, ((f i).natDegree : ℤ) ≤ n) : ((∑ i ∈ s, f i).natDegree : ℤ) ≤ n := by
  have := natDegree_sum_le_of_forall_le s f (n := n.toNat) fun i hi => by
    have := h i hi
    omega
  omega

private lemma weightedDegreeAtMost.mul {d : ℕ} {p q : R[X][X]} {e f : ℤ} (hp : weightedDegreeAtMost d p e) (hq :
    weightedDegreeAtMost d q f) :
    weightedDegreeAtMost d (p * q) (e + f) := by
  intro b hb
  rw [coeff_mul] at hb ⊢
  obtain ⟨x, hx, hSummandNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  have hxb := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hx1 := hp _ (left_ne_zero_of_mul hSummandNeZero)
  have hx2 := hq _ (right_ne_zero_of_mul hSummandNeZero)
  have hdx : (d : ℤ) * b = d * x.1 + d * x.2 := by rw [← hxb]; push_cast; ring
  have hpos : 0 ≤ e + f - d * b := by
    have := (p.coeff x.1).natDegree.cast_nonneg (α := ℤ)
    have := (q.coeff x.2).natDegree.cast_nonneg (α := ℤ)
    linarith
  have key := nat_degree_sum_le_int (Finset.HasAntidiagonal.antidiagonal b)
    (fun y : ℕ × ℕ => p.coeff y.1 * q.coeff y.2) (e + f - d * b) hpos fun y hy => by
    have hyb := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
    by_cases h : p.coeff y.1 * q.coeff y.2 = 0
    · rw [h, natDegree_zero]
      exact_mod_cast hpos
    · have hy1 := hp _ (left_ne_zero_of_mul h)
      have hy2 := hq _ (right_ne_zero_of_mul h)
      have hdy : (d : ℤ) * b = d * y.1 + d * y.2 := by rw [← hyb]; push_cast; ring
      have hm : ((p.coeff y.1 * q.coeff y.2).natDegree : ℤ) ≤
          (p.coeff y.1).natDegree + (q.coeff y.2).natDegree := by
        exact_mod_cast natDegree_mul_le
      linarith
  linarith

private lemma weighted_degree_C2 (d : ℕ) (c : R[X]) (e : ℤ) (h : c ≠ 0 → (c.natDegree : ℤ) ≤ e) :
    weightedDegreeAtMost d (C c) e := by
  intro b hb
  rw [coeff_C] at hb ⊢
  split_ifs at hb ⊢ with hNonneg6
  · subst hNonneg6
    simpa using h hb
  · exact absurd rfl hb

private lemma weighted_degree_X_pow (d n : ℕ) : weightedDegreeAtMost d ((X : R[X][X]) ^ n) (d * n) := by
  intro b hb
  rw [coeff_X_pow] at hb ⊢
  split_ifs at hb ⊢ with hOneLe12
  · subst hOneLe12
    simp
  · exact absurd rfl hb

private lemma weighted_degree_X2 (d : ℕ) : weightedDegreeAtMost d (X : R[X][X]) d := by
  simpa using weighted_degree_X_pow (R := R) d 1

private lemma weighted_degree_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (e : ℤ)
    (h : ∀ i ∈ s, weightedDegreeAtMost d (f i) e) : weightedDegreeAtMost d (∑ i ∈ s, f i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_degree_zero d e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma weighted_degree_prod2 {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (e : ι → ℤ)
    (h : ∀ i ∈ s, weightedDegreeAtMost d (f i) (e i)) : weightedDegreeAtMost d (∏ i ∈ s, f i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using weighted_degree_X_pow (R := R) d 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma weightedDegreeAtMost.units_smul2 {d : ℕ} {p : R[X][X]} {e : ℤ} (hp : weightedDegreeAtMost d p e) (u : ℤˣ) :
    weightedDegreeAtMost d (u • p) e := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hp
  · simpa using hp.neg2

private lemma weighted_degree_of_coeff_bounds {g : R[X][X]} {δ : ℕ}
    (hCoeffDeg3 : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)) : weightedDegreeAtMost δ g (δ * g.natDegree) := by
  intro i hi
  have hIndexLeDegree : i ≤ g.natDegree := le_natDegree_of_ne_zero hi
  have h := hCoeffDeg3 i
  have : ((δ * (g.natDegree - i) : ℕ) : ℤ) = δ * g.natDegree - δ * i := by
    push_cast [Nat.cast_sub hIndexLeDegree]
    ring
  have h' : ((g.coeff i).natDegree : ℤ) ≤ ((δ * (g.natDegree - i) : ℕ) : ℤ) := by exact_mod_cast h
  linarith

private lemma weightedDegreeAtMost.mod_by_monic_of_degree_le {g q : R[X][X]} (hg : g.Monic) {δ : ℕ} {E : ℤ}
    (hgBound3 : weightedDegreeAtMost δ g (δ * g.natDegree)) (hq : weightedDegreeAtMost δ q E) (hDegLe13 : q.natDegree ≤ g.natDegree) :
    weightedDegreeAtMost δ (q %ₘ g) E := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) hb
  set c := q.coeff g.natDegree
  have hSubDegreeLt : degree (q - C c * g) < degree g := by
    rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
    intro n hn
    have hn' : g.natDegree ≤ n := by exact_mod_cast hn
    rw [coeff_sub, coeff_C_mul]
    rcases hn'.eq_or_lt with h | h
    · subst h
      rw [hg.coeff_natDegree, mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hDegLe13.trans_lt h), coeff_eq_zero_of_natDegree_lt h, mul_zero,
        sub_zero]
  have hr : q %ₘ g = q - C c * g := by
    have h1 : (q - C c * g) %ₘ g = q - C c * g := (modByMonic_eq_self_iff hg).2 hSubDegreeLt
    have h2 : (q - C c * g) %ₘ g = q %ₘ g := modByMonic_eq_of_dvd_sub hg ⟨-C c, by ring⟩
    rw [← h2, h1]
  rw [hr]
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul, sub_zero]
    exact hq
  refine hq.sub2 ?_
  have := hq _ hc
  exact ((weighted_degree_C2 δ c c.natDegree fun _ => le_rfl).mul hgBound3).mono (by linarith)

private lemma weighted_degree_X_pow_mod_by_monic {g : R[X][X]} (hg : g.Monic) {δ : ℕ}
    (hgBound3 : weightedDegreeAtMost δ g (δ * g.natDegree)) (b : ℕ) : weightedDegreeAtMost δ ((X : R[X][X]) ^ b %ₘ g) (δ * b) := by
  induction b with
  | zero =>
    exact weightedDegreeAtMost.mod_by_monic_of_degree_le hg hgBound3 (weighted_degree_X_pow δ 0) (by simp)
  | succ b ih =>
    have hdvd : (X : R[X][X]) ^ (b + 1) %ₘ g = (X * (X ^ b %ₘ g)) %ₘ g := by
      refine modByMonic_eq_of_dvd_sub hg ⟨X * (X ^ b /ₘ g), ?_⟩
      linear_combination (-X) * modByMonic_add_div ((X : R[X][X]) ^ b) g
    rw [hdvd]
    have hN : (X * (X ^ b %ₘ g)).natDegree ≤ g.natDegree := by
      by_cases g1 : g = 1
      · simp [g1]
      have hlt := natDegree_modByMonic_lt ((X : R[X][X]) ^ b) hg g1
      have := natDegree_mul_le (p := (X : R[X][X])) (q := X ^ b %ₘ g)
      have := natDegree_X_le (R := R[X])
      omega
    exact weightedDegreeAtMost.mod_by_monic_of_degree_le hg hgBound3
      (((weighted_degree_X2 δ).mul ih).mono (by push_cast; ring_nf; rfl)) hN

private lemma weightedDegreeAtMost.mod_by_monic {g p : R[X][X]} (hg : g.Monic) {δ : ℕ} {E : ℤ}
    (hgBound3 : weightedDegreeAtMost δ g (δ * g.natDegree)) (hp : weightedDegreeAtMost δ p E) : weightedDegreeAtMost δ (p %ₘ g) E := by
  have hsum : p %ₘ g = ∑ i ∈ p.support, C (p.coeff i) * ((X : R[X][X]) ^ i %ₘ g) := by
    change modByMonicHom g p = _
    conv_lhs => rw [← p.sum_C_mul_X_pow_eq]
    rw [Polynomial.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [C_mul', map_smul, modByMonicHom_apply, ← C_mul']
  rw [hsum]
  refine weighted_degree_sum _ _ _ fun i _ => ?_
  by_cases hc : p.coeff i = 0
  · rw [hc, C_0, zero_mul]
    exact weighted_degree_zero δ E
  have := hp i hc
  exact ((weighted_degree_C2 δ _ _ fun _ => le_rfl).mul (weighted_degree_X_pow_mod_by_monic hg hgBound3 i)).mono this

private lemma weighted_degree_charpoly {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R[X]) (s : ℕ)
    (w : n → ℤ) (hM : ∀ l k, M l k ≠ 0 → ((M l k).natDegree : ℤ) + w l ≤ s + w k) :
    weightedDegreeAtMost s M.charpoly (s * Fintype.card n) := by
  have hentry : ∀ l k, weightedDegreeAtMost s (Matrix.charmatrix M l k) (s + w k - w l) := by
    intro l k
    by_cases hlk : l = k
    · subst hlk
      rw [Matrix.charmatrix_apply_eq]
      refine ((weighted_degree_X2 s).mono (by simp)).sub2 (weighted_degree_C2 s _ _ fun h => ?_)
      have := hM l l h
      linarith
    · rw [Matrix.charmatrix_apply_ne _ _ _ hlk]
      refine (weighted_degree_C2 s _ _ fun h => ?_).neg2
      have := hM l k h
      linarith
  rw [Matrix.charpoly, Matrix.det_apply]
  refine weighted_degree_sum _ _ _ fun σ _ => ?_
  refine ((weighted_degree_prod2 _ _ _ fun i _ => hentry (σ i) i).mono (le_of_eq ?_)).units_smul2 _
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ w]
  simp [Finset.card_univ, mul_comm]

theorem mul_charpoly_coeff_degree_le (g A : R[X][X]) (hg : g.Monic) (δ m : ℕ)
    (hCoeffDeg3 : ∀ i, (g.coeff i).natDegree ≤ δ * (g.natDegree - i)) (hA : A.natDegree ≤ m)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ m) (j : ℕ) :
    ((mulCharpoly g A hg).coeff j).natDegree ≤ (m + δ * m) * (g.natDegree - j) := by
  have hgBound3 := weighted_degree_of_coeff_bounds hCoeffDeg3
  have hScaledBound : weightedDegreeAtMost δ A (m + δ * m) := by
    intro i hi
    have h1 : i ≤ m := (le_natDegree_of_ne_zero hi).trans hA
    have h2 := hA' i
    have : (δ : ℤ) * i ≤ δ * m := by exact_mod_cast Nat.mul_le_mul_left δ h1
    have : ((A.coeff i).natDegree : ℤ) ≤ m := by exact_mod_cast h2
    linarith
  have hW := weighted_degree_charpoly
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hg).basis (AdjoinRoot.mk g A)) (m + δ * m)
    (fun l => (δ : ℤ) * (l : ℕ)) fun l k h => by
      rw [left_mul_matrix_adjoin_root_entry] at h ⊢
      have := weightedDegreeAtMost.mod_by_monic hg hgBound3 (hScaledBound.mul (weighted_degree_X_pow δ k)) l h
      push_cast
      linarith
  rw [Fintype.card_fin] at hW
  replace hW : weightedDegreeAtMost (m + δ * m) (mulCharpoly g A hg) ((m + δ * m : ℕ) * g.natDegree) := hW
  by_cases hc : (mulCharpoly g A hg).coeff j = 0
  · simp [hc]
  have key := hW j hc
  set wt := m + δ * m
  rcases le_total j g.natDegree with hj | hj
  · have : ((wt * (g.natDegree - j) : ℕ) : ℤ) = wt * g.natDegree - wt * j := by
      push_cast [Nat.cast_sub hj]
      ring
    have : (((mulCharpoly g A hg).coeff j).natDegree : ℤ) ≤ ((wt * (g.natDegree - j) : ℕ) : ℤ) := by
      linarith
    exact_mod_cast this
  · rw [Nat.sub_eq_zero_of_le hj, mul_zero]
    have : (wt : ℤ) * g.natDegree ≤ wt * j := by exact_mod_cast Nat.mul_le_mul_left wt hj
    have : (((mulCharpoly g A hg).coeff j).natDegree : ℤ) ≤ 0 := by linarith
    exact_mod_cast this

end ArithBounds.FunctionFieldReduction
