/- Reading edition
Introduces integer structure constants of the divided operators, proves symmetry and
slot-degree compatibility, and characterizes exponential polynomials by each operator
acting as multiplication by a coefficient.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.Reduction12
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {A : Type} [CommRing A]

variable (p) in
def degree_scaleCols_le (I J L : WittMultiIndex dep) : ℤ := (D p ℤ J (monomial L 1)).coeff I

theorem coeff_D_monomial_cast (I J L : WittMultiIndex dep) : (D p A J (monomial L 1)).coeff I = (degree_scaleCols_le p I J L : A) := by
  have h := diff_map (p := p) (Int.castRingHom A) J (monomial L (1 : ℤ))
  rw [map_monomial, map_one] at h
  rw [h, coeff_map]
  rfl

theorem slotDegree_eq_of_structConst_ne [DecidableEq ι] {I J L : WittMultiIndex dep} (h : degree_scaleCols_le p I J L ≠
    0) : slotDegree p L = slotDegree p I + slotDegree p J := by
  obtain ⟨b, hb, hw⟩ := slot_degree_of_mem_diff_support (p := p) (mem_support_iff.mpr h)
  have : b = L := by simpa [support_monomial] using hb
  rwa [this] at hw

theorem structConst_comm (I J L : WittMultiIndex dep) : degree_scaleCols_le p I J L = degree_scaleCols_le p J I L := by
  unfold degree_scaleCols_le
  rw [← constant_coeff_diff (p := p) I, ← constant_coeff_diff (p := p) J, ← Module.End.mul_apply, ← Module.End.mul_apply,
    (diff_commute I J).eq]

theorem coeff_D_eq_sum (I J : WittMultiIndex dep) (Q : CoordPolynomial A dep) {s : Finset (WittMultiIndex dep)} (hs : Q.support ⊆ s) :
    (D p A J Q).coeff I = ∑ L ∈ s, degree_scaleCols_le p I J L • Q.coeff L := by
  have hQ : Q = ∑ L ∈ s, Q.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero]]
    exact Finset.sum_congr rfl fun L _ => by rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hQ]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, coeff_smul, coeff_D_monomial_cast, smul_eq_mul, zsmul_eq_mul, mul_comm]

section points
variable {S : Type} [CommRing S] [Algebra A S]

omit [Fact p.Prime] in
theorem ev_eq_sum_monomials (z : CoordinateFamily p ι S) (Q : CoordPolynomial A dep) {s : Finset (WittMultiIndex dep)}
    (hs : Q.support ⊆ s) :
    ev A dep z Q = ∑ I ∈ s, Q.coeff I • ev A dep z (monomial I 1) := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.sum_subset hs fun L _ hL => by rw [notMem_support_iff.mp hL, map_zero], map_sum]
  exact Finset.sum_congr rfl fun L _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem ev_map_monomial {B : Type} [CommRing B] [Algebra B S] (y : CoordinateFamily p ι A) (I : WittMultiIndex dep) :
    ev B dep (CoordinateFamily.map (algebraMap A S) y) (monomial I 1) = algebraMap A S (ev A dep y (monomial I 1)) := by
  simp [ev, aeval_monomial, CoordinateFamily.map, map_finsuppProd]

theorem ev_zero (Q : CoordPolynomial A dep) : ev A dep (0 : CoordinateFamily p ι S) Q = algebraMap A S (constantCoeff Q) := by
  have h := ev_map_eq (Algebra.ofId A S) (0 : CoordinateFamily p ι A) Q
  have h0 : CoordinateFamily.map (Algebra.ofId A S : A →+* S) (0 : CoordinateFamily p ι A) = 0 := by
    funext l
    exact map_zero _
  rw [h0, ev_zero_eq_constant_coeff] at h
  exact h.symm

theorem D_eq_C_mul_of_exponential {T : CoordPolynomial A dep}
    (h : ∀ x y : CoordinateFamily p ι (CoordPolynomial (CoordPolynomial A dep) dep), ev A dep (x + y) T =
        ev A dep x T * ev A dep y T) (I : WittMultiIndex dep) :
    D p A I T = C (T.coeff I) * T := by
  have h1 : ev A dep (CoordinateFamily.map (C : CoordPolynomial A dep →+* CoordPolynomial (CoordPolynomial A dep) dep)
      (wittVariables p dep A)) T = C T := by
    have := ev_map_eq (IsScalarTower.toAlgHom A (CoordPolynomial A dep) (CoordPolynomial (CoordPolynomial A dep) dep))
        (wittVariables p dep A) T
    rw [ev_witt_variables] at this
    exact this.symm
  have h2 : ev A dep (wittVariables p dep (CoordPolynomial A dep)) T = MvPolynomial.map C T := by
    have : ev A dep (wittVariables p dep (CoordPolynomial A dep)) = mapAlgHom (Algebra.ofId A (CoordPolynomial A dep)) := by
      refine algHom_ext fun v => ?_
      rw [ev_X]
      simp [wittVariables, v.2]
      rfl
    rw [this]
    rfl
  rw [diff_eq_coeff_addition_pullback, wittAdditionPullback, h, h1, h2, coeff_C_mul, coeff_map, mul_comm]

theorem exponential_of_D_eq {T : CoordPolynomial A dep} (h : ∀ I, D p A I T = C (T.coeff I) * T) (x y : CoordinateFamily p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  classical
  rw [ev_add_taylor x y T (s := (wittAdditionPullback p dep A T).support ∪ T.support) Finset.subset_union_left,
    ev_eq_sum_monomials y T (s := (wittAdditionPullback p dep A T).support ∪ T.support) Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, ← smul_eq_C_mul, map_smul, smul_mul_assoc, mul_smul_comm]

end points

theorem mul_mem_of_span_mul {K E : Type} [CommRing K] [Ring E] [Algebra K E] {s s' : Set E} {M : Submodule K E}
    (h : ∀ a ∈ s, ∀ b ∈ s', a * b ∈ M) {x y : E} (hx : x ∈ Submodule.span K s) (hy : y ∈ Submodule.span K s') :
    x * y ∈ M := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_le.mpr ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

theorem structConst_sum_mem [DecidableEq ι] {K E : Type} [CommRing K] [AddCommGroup E] [Module K E] {M : Submodule K E}
    (I J : WittMultiIndex dep) (s : Finset (WittMultiIndex dep)) {t : WittMultiIndex dep → E} (h : ∀ L,
        slotDegree p L = slotDegree p I + slotDegree p J → t L ∈ M) :
    ∑ L ∈ s, degree_scaleCols_le p I J L • t L ∈ M := by
  refine M.sum_mem fun L _ => ?_
  by_cases h0 : degree_scaleCols_le p I J L = 0
  · rw [h0, zero_smul]
    exact M.zero_mem
  · exact zsmul_mem (h L (slotDegree_eq_of_structConst_ne h0)) _

end AuxiliaryTheory.CoordinateModels.WittPolynomials.Reduction12
