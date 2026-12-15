/- Reading edition
Embeds polynomials in shallower Witt variables into deeper ones via Frobenius powers,
proves compatibility with evaluation, operators and elimination ideals, and recovers
exact-weight preimages under divisibility hypotheses.
-/

module
public import P.CoordinateModels.W.WeightedWittEliminationIdeals
public import P.CoordinateModels.M.MonomialPowerSubstitution

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.PolynomialElimination
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep depPrime : ι → ℕ} {K : Type} [Field K]

def genericFiberProjection (h : ∀ l, depPrime l ≤ dep l) (v : CoordIndex depPrime) : CoordIndex dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem embedCoord_injective (h : ∀ l, depPrime l ≤ dep l) : Function.Injective (genericFiberProjection h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : CoordIndex dep => w.1) huv)

variable (p) in
def liftExponent (h : ∀ l, depPrime l ≤ dep l) : WittMultiIndex depPrime →+ WittMultiIndex dep :=
  up (genericFiberProjection h) fun v => p ^ (dep v.1.1 - depPrime v.1.1)

theorem liftExponent_injective (h : ∀ l, depPrime l ≤ dep l) : Function.Injective (liftExponent p h) :=
  up_injective (embedCoord_injective h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem indexWeight_liftExponent (h : ∀ l, depPrime l ≤ dep l) (a : WittMultiIndex depPrime) :
    indexWeight p 1 (liftExponent p h a) = indexWeight p 1 a := by
  refine weight_up (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - depPrime v.1.1) * (p : ℝ) ^ depPrime v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, coordWeight, genericFiberProjection, Nat.cast_pow]
  rw [hd]
  field_simp

def map_const_bot (h0 : ∀ l, 1 ≤ dep l) (l : ι) : CoordIndex dep := ⟨(l, 0), h0 l⟩

theorem indexWeight_up_base (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    indexWeight p 1 (up (map_const_bot h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (weight_up (w := 1) (fun l => ?_) a).trans ?_
  · have hd : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (h0 l)]
    simp only [Pi.one_apply, one_mul, coordWeight, map_const_bot, Nat.cast_pow]
    rw [hd, zero_add, pow_one]
    field_simp
  · simp [Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
theorem decrement_depth_props [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega

theorem iterateFrobenius_add {S : Type} [CommRing S] (i : ι → ℕ) (x y : CoordinateFamily p ι S) :
    CoordinateFamily.iterateFrobenius2 i (x + y) = CoordinateFamily.iterateFrobenius2 i x + CoordinateFamily.iterateFrobenius2 i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem witt_variable_coeff_of_lt {A : Type} [CommRing A] (v : CoordIndex dep) : (wittVariables p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [wittVariables, WittVector.coeff_mk, v.2, dite_true]
  rfl

variable {h : ∀ l, depPrime l ≤ dep l} {φ : CoordPolynomial K depPrime →ₐ[K] CoordPolynomial K dep}

theorem ev_map_algHom (hφ : ∀ v, φ (X v) = X (genericFiberProjection h v) ^ p ^ (dep v.1.1 - depPrime v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : CoordinateFamily p ι S) (Q : CoordPolynomial K depPrime) :
    ev K dep z (φ Q) = ev K depPrime (CoordinateFamily.iterateFrobenius2 (fun l => dep l - depPrime l) z) Q := by
  have : (ev K dep z).comp φ = ev K depPrime (CoordinateFamily.iterateFrobenius2 (fun l => dep l - depPrime l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, ev_X, ev_X, CoordinateFamily.iterateFrobenius2, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem ev_C_wittVariables (R : CoordPolynomial K dep) :
    ev K dep (CoordinateFamily.map (C : CoordPolynomial K dep →+* CoordPolynomial (CoordPolynomial K dep) dep)
        (wittVariables p dep K)) R = C R := by
  have := ev_map_eq (IsScalarTower.toAlgHom K (CoordPolynomial K dep) (CoordPolynomial (CoordPolynomial K dep) dep))
      (wittVariables p dep K) R
  rw [ev_witt_variables] at this
  exact this.symm

theorem additionPullback_map_eq_sum [CharP K p] (hφ : ∀ v, φ (X v) = X (genericFiberProjection h v) ^ p ^ (dep v.1.1 -
    depPrime v.1.1)) (Q : CoordPolynomial K depPrime)
    {s : Finset (WittMultiIndex depPrime)} (hs : (wittAdditionPullback p depPrime K Q).support ⊆ s) :
    wittAdditionPullback p dep K (φ Q) = ∑ I ∈ s, monomial (liftExponent p h I) (φ (D p K I Q)) := by
  rw [wittAdditionPullback, ev_map_algHom hφ, iterateFrobenius_add, ev_add_taylor _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K depPrime (CoordinateFamily.iterateFrobenius2 (fun l => dep l - depPrime l) (wittVariables p dep
      (CoordPolynomial K dep))) (monomial I 1) =
      monomial (liftExponent p h I) 1 := by
    refine map_monomial_one_of_map_X_pow (fun v => ?_) I
    rw [ev_X, CoordinateFamily.iterateFrobenius2, WittVector.iterate_frobenius_coeff, ← witt_variable_coeff_of_lt (p :=
        p) (genericFiberProjection h v)]
    rfl
  rw [hm, ← ev_map_algHom hφ, ev_C_wittVariables, C_mul_monomial, mul_one]

theorem map_D_comm [CharP K p] (hφ : ∀ v, φ (X v) = X (genericFiberProjection h v) ^ p ^ (dep v.1.1 -
    depPrime v.1.1)) (I : WittMultiIndex depPrime)
    (Q : CoordPolynomial K depPrime) : φ (D p K I Q) = D p K (liftExponent p h I) (φ Q) := by
  classical
  rw [diff_eq_coeff_addition_pullback (liftExponent p h I), additionPullback_map_eq_sum hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ hJ
  rw [coeff_monomial, ite_eq_right ((liftExponent_injective h).ne hJ)]

theorem map_mem_eliminationSpace [CharP K p] (hφ : ∀ v, φ (X v) = X (genericFiberProjection h v) ^ p ^ (dep v.1.1 -
    depPrime v.1.1)) {c : ℝ}
    {Q R : CoordPolynomial K depPrime} (hR : R ∈ derivativeIdeal p c Q) : φ R ∈ derivativeIdeal p c (φ Q) := by
  have hle : derivativeIdeal p c Q ≤ (derivativeIdeal p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_D_comm hφ]
    exact D_mem_eliminationSpace (by rwa [indexWeight_liftExponent]) _
  exact hle hR

theorem exists_preimage_exactWeight [Finite ι] (hφ : ∀ v, φ (X v) = X (genericFiberProjection h v) ^ p ^ (dep v.1.1 - depPrime v.1.1))
    {R : CoordPolynomial K dep} {γ : ℝ} (hγ : R ∈ exactWeight p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : CoordIndex dep, depPrime w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : CoordIndex dep, p ^ (dep w.1.1 - depPrime w.1.1) ∣ b w) :
    ∃ Q ∈ exactWeight p depPrime K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := exists_preimage_of_support_in_range hφ (R := R) fun b hb =>
    exists_up_of_ne_zero (embedCoord_injective h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (genericFiberProjection h v)
  refine ⟨Q, mem_exactWeight_iff.2 fun a ha => ?_, hQ⟩
  rw [← indexWeight_liftExponent h]
  exact mem_exactWeight_iff.1 hγ _ (hs a ha)

end AuxiliaryTheory.CoordinateModels.WittPolynomials.PolynomialElimination
