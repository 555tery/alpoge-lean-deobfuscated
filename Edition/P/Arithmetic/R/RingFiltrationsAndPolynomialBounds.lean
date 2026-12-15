/- Reading edition
Defines filtrations on commutative rings, polynomial rings, and localizations, then bounds
polynomial operations and multiplication matrices in a power basis.
-/

module
public import P.Arithmetic.P.PowerBasisTraceAndCharacteristicPolynomial
public import P.Arithmetic.U.UniformArithmeticBoundTransfers
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc
open Polynomial

structure SizeFiltration (B : Type) [CommRing B] where
  F : ℕ → B → Prop
  mono : ∀ {a b x}, F a x → a ≤ b → F b x
  one : F 0 1
  neg : ∀ {a x}, F a x → F a (-x)
  mul : ∀ {a b x y}, F a x → F b y → F (a + b) (x * y)
  sum : ∀ {ι : Type} (s : Finset ι) (x : ι → B) {a c : ℕ}, s.card ≤ 2 ^ c → (∀ i ∈ s, F a (x i)) → F (a + c) (∑ i ∈ s, x i)

namespace SizeFiltration
variable {B : Type} [CommRing B] (Φ : SizeFiltration B) {a b : ℕ} {x y : B}

theorem topPath (a : ℕ) : Φ.F a 0 := by
  simpa using Φ.sum (∅ : Finset Unit) (fun _ => 0) (a := a) (c := 0) (by simp) (by simp)

theorem one' (a : ℕ) : Φ.F a 1 := Φ.mono Φ.one a.zero_le

theorem val_sum_le_log_card {ι : Type} (s : Finset ι) (x : ι → B) {c : ℕ} (hs : s.card ≤ c + 1) (h : ∀ i ∈ s, Φ.F a (x i)) :
    Φ.F (a + c) (∑ i ∈ s, x i) := Φ.sum s x (hs.trans Nat.lt_two_pow_self) h

theorem sub2 (hx : Φ.F a x) (hy : Φ.F a y) : Φ.F (a + 1) (x - y) := by
  have := Φ.val_sum_le_log_card (c := 1) (a := a) Finset.univ ![x, -y] (by simp) fun i _ => by
    fin_cases i
    exacts [hx, Φ.neg hy]
  simpa [sub_eq_add_neg] using this

theorem abelianProd {ι : Type} (s : Finset ι) (x : ι → B) {c : ℕ} (hs : s.card ≤ c) (h : ∀ i ∈ s, Φ.F a (x i)) :
    Φ.F (c * a) (∏ i ∈ s, x i) := by
  classical
  refine Φ.mono ?_ (Nat.mul_le_mul_right a hs)
  clear hs
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact Φ.mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pow (hx : Φ.F a x) {k c : ℕ} (hk : k ≤ c) : Φ.F (c * a) (x ^ k) := by
  simpa using Φ.abelianProd (Finset.range k) (fun _ => x) (by simpa using hk) fun _ _ => hx

theorem nat_cast_add_one (k : ℕ) : Φ.F k ((k : B) + 1) := by
  simpa using Φ.val_sum_le_log_card (c := k) (Finset.range (k + 1)) (fun _ => 1) (by simp) fun _ _ => Φ.one

theorem det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n B) {d : ℕ} (hd : Fintype.card n ≤ d)
    (h : ∀ i j, Φ.F a (M i j)) : Φ.F (d * a + d * d) M.det := by
  rw [Matrix.det_apply]
  refine Φ.sum _ _ ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm, pow_mul]
    exact (Nat.factorial_le hd).trans (d.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le d))
  · have := Φ.abelianProd Finset.univ (fun i => M (σ i) i) hd fun i _ => h _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
    · rwa [one_smul]
    · rw [Units.neg_smul, one_smul]
      exact Φ.neg this

theorem coeff_mul_mem_filtration {q r : B[X]} {s t : ℕ} (hd : q.natDegree ≤ a) (hq : ∀ k, Φ.F s (q.coeff k)) (hr : ∀ k, Φ.F t (r.coeff k))
    (k : ℕ) : Φ.F (s + t + a) ((q * r).coeff k) := by
  rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd), Finset.sum_mul, finset_sum_coeff]
  refine Φ.val_sum_le_log_card _ _ (by simp) fun i _ => ?_
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  refine Φ.mul (hq i) ?_
  split_ifs
  exacts [hr _, Φ.topPath _]

def doubleCoverPoly : SizeFiltration B[X] where
  F a q := q.natDegree ≤ a ∧ ∀ k, Φ.F (a * a) (q.coeff k)
  mono h hab := ⟨h.1.trans hab, fun k => Φ.mono (h.2 k) (Nat.mul_le_mul hab hab)⟩
  one := ⟨by simp, fun k => by
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, Φ.topPath _]⟩
  neg h := ⟨(natDegree_neg _).trans_le h.1, fun k => by
    rw [coeff_neg]
    exact Φ.neg (h.2 k)⟩
  mul {a b q r} hq hr := ⟨natDegree_mul_le.trans (Nat.add_le_add hq.1 hr.1), fun k => by
    rcases le_total a b with h | h
    · exact Φ.mono (Φ.coeff_mul_mem_filtration hq.1 hq.2 hr.2 k) (by nlinarith [Nat.le_mul_self a, Nat.mul_le_mul_left a h])
    · rw [mul_comm q]
      exact Φ.mono (Φ.coeff_mul_mem_filtration hr.1 hr.2 hq.2 k) (by nlinarith [Nat.le_mul_self b, Nat.mul_le_mul_left b h])⟩
  sum s q a c hs h := ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1.trans (Nat.le_add_right _ _), fun k => by
    rw [finset_sum_coeff]
    exact Φ.mono (Φ.sum s _ hs fun i hi => (h i hi).2 k) (by nlinarith [Nat.le_mul_self c, Nat.zero_le (a * c)])⟩

variable {q r m : B[X]}

theorem poly_const_of_square_bound (hx : Φ.F (a * a) x) : Φ.doubleCoverPoly.F a (C x) := ⟨by simp, fun k => by
  rw [coeff_C]
  split_ifs
  exacts [hx, Φ.topPath _]⟩

theorem poly_const (hx : Φ.F a x) : Φ.doubleCoverPoly.F a (C x) := Φ.poly_const_of_square_bound (Φ.mono hx (Nat.le_mul_self a))

theorem poly_X : Φ.doubleCoverPoly.F 1 (X : B[X]) := ⟨natDegree_X_le, fun k => by
  rw [coeff_X]
  split_ifs
  exacts [Φ.one' _, Φ.topPath _]⟩

theorem poly_comp (hq : Φ.doubleCoverPoly.F a q) (hr : Φ.doubleCoverPoly.F b r) : Φ.doubleCoverPoly.F (a + a * b + a) (q.comp r) := by
  rw [comp, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hq.1)]
  exact Φ.doubleCoverPoly.val_sum_le_log_card _ _ (by simp) fun i hi =>
    Φ.doubleCoverPoly.mul (Φ.poly_const_of_square_bound (hq.2 i)) (Φ.doubleCoverPoly.pow hr (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))

theorem poly_derivative (hq : Φ.doubleCoverPoly.F a q) : Φ.doubleCoverPoly.F (a + 1) (derivative q) := by
  refine ⟨(natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [coeff_derivative]
  rcases le_or_gt k a with h | h
  · exact Φ.mono (Φ.mul (hq.2 _) (Φ.nat_cast_add_one k)) (by nlinarith)
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact Φ.topPath _

theorem poly_divX (hq : Φ.doubleCoverPoly.F a q) : Φ.doubleCoverPoly.F a (divX q) :=
  ⟨natDegree_divX_le.trans hq.1, fun k => by
    rw [coeff_divX]
    exact hq.2 _⟩

theorem coeff_mod_by_monic_bound (hm : m.Monic) {e : ℕ} (he : ∀ k, Φ.F e (m.coeff k)) (j : ℕ) :
    ∀ (q : B[X]) (s : ℕ), (∀ k, m.natDegree + j ≤ k → q.coeff k = 0) → (∀ k, Φ.F s (q.coeff k)) →
      ∀ k, Φ.F (s + j * (e + 1)) ((q %ₘ m).coeff k) := by
  induction j with
  | zero =>
    intro q s h0 hq k
    rcases subsingleton_or_nontrivial B with _ | _
    · rw [Subsingleton.elim ((q %ₘ m).coeff k) 0]
      exact Φ.topPath _
    · rw [(modByMonic_eq_self_iff hm).2 (by rwa [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero])]
      exact Φ.mono (hq k) (Nat.le_add_right _ _)
  | succ j ih =>
    intro q s h0 hq k
    rw [modByMonic_eq_of_dvd_sub hm (p₂ := q - C (q.coeff (m.natDegree + j)) * (m * X ^ j))
      (by rw [sub_sub_cancel]; exact (dvd_mul_right m _).mul_left _)]
    refine Φ.mono (ih _ (s + e + 1) (fun i hi => ?_) (fun i => ?_) k) (le_of_eq (by ring))
    · rw [coeff_sub, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega)]
      rcases hi.eq_or_lt with rfl | h
      · rw [Nat.add_sub_cancel, hm.coeff_natDegree, mul_one, sub_self]
      · rw [h0 i (by omega), coeff_eq_zero_of_natDegree_lt (p := m) (by omega), mul_zero, sub_zero]
    · rw [coeff_sub, coeff_C_mul, coeff_mul_X_pow']
      refine Φ.sub2 (Φ.mono (hq i) (Nat.le_add_right _ _)) (Φ.mul (hq _) ?_)
      split_ifs
      exacts [he _, Φ.topPath _]

def powerMatrixEntryBound (b : ℕ) : ℕ := b * b + b * (b * b + 1)
def powerMatrixInvariantBound (b : ℕ) : ℕ := b * (powerMatrixEntryBound b + 1 + 1) + b * b + (powerMatrixEntryBound b + b)

theorem power_matrix_entry_bound (hm : m.Monic) (h₁ : Φ.doubleCoverPoly.F b m) (h₂ : Φ.doubleCoverPoly.F b q) (i j) :
    Φ.F (powerMatrixEntryBound b) (adjoinRootMulMatrix hm q i j) := by
  have e : adjoinRootMulMatrix hm q i j = ((q * X ^ (j : ℕ)) %ₘ m).coeff i := by
    rw [adjoinRootMulMatrix, Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X,
      ← AdjoinRoot.modByMonicHom_mk hm, map_mul (AdjoinRoot.mk m), map_pow (AdjoinRoot.mk m)]
    rfl
  have hj : (j : ℕ) < m.natDegree := j.2
  rw [e]
  refine Φ.coeff_mod_by_monic_bound hm h₁.2 b _ _ (fun k hk => ?_) (fun k => ?_) _ <;> rw [coeff_mul_X_pow']
  · rw [if_pos (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by have := h₂.1; omega)
  · split_ifs
    exacts [h₂.2 _, Φ.topPath _]

theorem trace_adjoin_root_mul_matrix_mem_filtration (hm : m.Monic) (h₁ : Φ.doubleCoverPoly.F b m) (h₂ : Φ.doubleCoverPoly.F b q) : Φ.F (powerMatrixInvariantBound b) (adjoinRootMulMatrix hm q).trace :=
  Φ.mono (Φ.val_sum_le_log_card (c := b) _ _ ((Fintype.card_fin _).trans_le (h₁.1.trans b.le_succ))
    fun i _ => Φ.power_matrix_entry_bound hm h₁ h₂ i i) (Nat.le_add_left _ _)

theorem power_matrix_charpoly_bound (hm : m.Monic) (h₁ : Φ.doubleCoverPoly.F b m) (h₂ : Φ.doubleCoverPoly.F b q) :
    Φ.doubleCoverPoly.F (powerMatrixInvariantBound b) (adjoinRootMulMatrix hm q).charpoly := by
  refine Φ.doubleCoverPoly.mono (Φ.doubleCoverPoly.det _ ((Fintype.card_fin _).trans_le h₁.1) fun i j => ?_) (Nat.le_add_right _ _)
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply]
  refine Φ.doubleCoverPoly.sub2 ?_ (Φ.doubleCoverPoly.mono (Φ.poly_const (Φ.power_matrix_entry_bound hm h₁ h₂ i j)) (Nat.le_succ _))
  split_ifs
  exacts [Φ.doubleCoverPoly.mono Φ.poly_X (Nat.le_add_left _ _), Φ.doubleCoverPoly.topPath _]

variable {D : B} {e : ℕ}

def localizationAway2 (hD : Φ.F e D) : SizeFiltration (Localization.Away D) where
  F a x := ∃ y, Φ.F (a * (e + 1)) y ∧ algebraMap B _ (D ^ a) * x = algebraMap B _ y
  mono := by
    rintro a b x ⟨y, hy, h⟩ hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact ⟨D ^ c * y, Φ.mono (Φ.mul (Φ.pow hD le_rfl) hy) (by nlinarith),
      by rw [map_mul, ← h, ← mul_assoc, ← map_mul, ← pow_add, add_comm]⟩
  one := ⟨1, Φ.one' _, by simp⟩
  neg := by
    rintro a x ⟨y, hy, h⟩
    exact ⟨-y, Φ.neg hy, by rw [mul_neg, h, map_neg]⟩
  mul := by
    rintro a b x x' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    exact ⟨y * y', Φ.mono (Φ.mul hy hy') (le_of_eq (by ring)),
      by rw [pow_add, map_mul, map_mul, ← h, ← h', mul_mul_mul_comm]⟩
  sum := by
    intro ι s x a c hs h
    choose! y hy h using h
    refine ⟨D ^ c * ∑ i ∈ s, y i, Φ.mono (Φ.mul (Φ.pow hD le_rfl) (Φ.sum s y hs hy)) (le_of_eq (by ring)), ?_⟩
    rw [add_comm, pow_add, map_mul, map_mul, mul_assoc, Finset.mul_sum, map_sum, Finset.sum_congr rfl h]

theorem localization_algebra_map (hD : Φ.F e D) (hx : Φ.F a x) : (Φ.localizationAway2 hD).F a (algebraMap B _ x) :=
  ⟨D ^ a * x, Φ.mul (Φ.pow hD le_rfl) hx, (map_mul _ _ _).symm⟩

theorem poly_map_localization (hD : Φ.F e D) (hq : Φ.doubleCoverPoly.F a q) : (Φ.localizationAway2 hD).doubleCoverPoly.F a (q.map (algebraMap B _)) :=
  ⟨natDegree_map_le.trans hq.1, fun k => by
    rw [coeff_map]
    exact Φ.localization_algebra_map hD (hq.2 k)⟩

theorem localization_inverse_of_factor (hD : Φ.F e D) (h : D = x * y) (hy : Φ.F e y) :
    (Φ.localizationAway2 hD).F 1 (Ring.inverse (algebraMap B (Localization.Away D) x)) := by
  have e₁ : algebraMap B (Localization.Away D) D = algebraMap B _ y * algebraMap B _ x := by
    rw [← map_mul, mul_comm, ← h]
  have hu : IsUnit (algebraMap B (Localization.Away D) x) :=
    isUnit_of_mul_isUnit_right (e₁ ▸ IsLocalization.Away.algebraMap_isUnit D)
  exact ⟨y, Φ.mono hy (by omega), by rw [pow_one, e₁, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]⟩

end SizeFiltration

open PolyNorms in
def intMvPolynomialFiltration (σ : Type) : SizeFiltration (MvPolynomial σ ℤ) where
  F a P := Height4.Bounded2 a P
  mono h hab := ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩
  one := ⟨by simp, coeff_l1_norm_one.le⟩
  neg h := ⟨(MvPolynomial.totalDegree_neg _).trans_le h.1, (coeff_l1_norm_neg _).trans_le h.2⟩
  mul h h' := ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h.1 h'.1),
    (coeff_l1_norm_mul_le _ _).trans ((Nat.mul_le_mul h.2 h'.2).trans_eq (pow_add _ _ _).symm)⟩
  sum s x a c hs h := ⟨MvPolynomial.totalDegree_finsetSum_le fun i hi => (h i hi).1.trans (Nat.le_add_right _ _),
    (coeff_l1_norm_sum_le s x).trans ((Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).2).trans
      ((Nat.mul_le_mul_right _ hs).trans_eq (by rw [pow_add, mul_comm])))⟩

theorem poly_bound_of_int_mv_poly_bound {σ : Type} {a : ℕ} {q : (MvPolynomial σ ℤ)[X]} (h : Height4.BoundedCoeffPoly a q) : (intMvPolynomialFiltration σ).doubleCoverPoly.F a q :=
  ⟨h.1, fun k => (intMvPolynomialFiltration σ).mono (h.2 k) (Nat.le_mul_self a)⟩

end ArithmeticCore.UniformSelection.Loc
