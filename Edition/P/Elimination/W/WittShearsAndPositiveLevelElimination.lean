/- Reading edition
Proves that Witt derivatives preserve downward-closed coordinate support, constructs a
complementary shear, and iterates coordinate removal to obtain bounded ideal powers
supported at level zero.
-/

import P.Elimination.W.WittEliminationReductionFramework
import P.CoordinateModels.W.WittAdditionCarryTerms
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WeightedWittEliminationIdeals

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback

private abbrev supportedCoeffSubalgebra (K : Type) [Field K] {r n : ℕ} (S : Set (CoordIndex (constantDepth r n))) :
    Subalgebra K (CoordPolynomial (CoordPolynomial K (constantDepth r n)) (constantDepth r n)) :=
  (MvPolynomial.mapAlgHom (σ := CoordIndex (constantDepth r n)) (supported K S).val).range

private theorem witt_addition_X_mem_supported_coeffs (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ}
    {S : Set (CoordIndex (constantDepth r n))}
    (hS : IsLevelDownwardClosed S) {u : CoordIndex (constantDepth r n)} (hu : u ∈ S) :
    wittAdditionPullback p (constantDepth r n) K (X u) ∈ supportedCoeffSubalgebra K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ supportedCoeffSubalgebra K S := fun t ht =>
    ⟨C ⟨X t, X_mem_supported2 ht⟩, by simp⟩
  have hX : ∀ t, (X t : CoordPolynomial (CoordPolynomial K (constantDepth r n)) (constantDepth r n)) ∈ supportedCoeffSubalgebra K S :=
      fun t => ⟨X t, by simp⟩
  have hc : floorMismatchSet p K u ∈ supportedCoeffSubalgebra K S :=
    carryTerm_mem_subring u (supportedCoeffSubalgebra K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : wittAdditionPullback p (constantDepth r n) K (X u) = floorMismatchSet p K u + C (X u) + X u := by rw [floorMismatchSet]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem derivativePreservesClosedSupport : DerivativePreservesSupport := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (supportedCoeffSubalgebra K S).comap (wittAdditionPullback p (constantDepth r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact witt_addition_X_mem_supported_coeffs p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = wittAdditionPullback p (constantDepth r n) K F := hG
  change ((wittAdditionPullback p (constantDepth r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem coeff_kill_compl {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial,
          coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have hNonzero : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [hNonzero]
  | add G H hG hH => simp [hG, hH]

private theorem weight_map_domain2 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem weight_eq_sum_coordinate_weights (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (a : WittMultiIndex dep) :
    weight (fun v : CoordIndex dep => p ^ v.1.2) a = ∑ l, slotDegree p a l := by
  simp only [slotDegree, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem weight_add_of_slot_degree_add (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {a b c : WittMultiIndex dep}
    (h : slotDegree p b = slotDegree p a + slotDegree p c) :
    weight (fun v : CoordIndex dep => p ^ v.1.2) b =
      weight (fun v : CoordIndex dep => p ^ v.1.2) a + weight (fun v : CoordIndex dep => p ^ v.1.2) c := by
  rw [weight_eq_sum_coordinate_weights, weight_eq_sum_coordinate_weights, weight_eq_sum_coordinate_weights, h, ← Finset.sum_add_distrib]
  rfl

private theorem coord_weight_le_slot_degree (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : WittMultiIndex dep}
    {u : CoordIndex dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ slotDegree p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : CoordIndex dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [slotDegree] using h

private theorem coordinate_weight_single (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : CoordIndex dep) (l : ι) :
    slotDegree p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [slotDegree, weight_single]

private theorem slot_degree_derivative_X {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type}
    [Field K]
    {I a : WittMultiIndex dep} {v : CoordIndex dep} (ha : a ∈ (D p K I (X v)).support) :
    slotDegree p (Finsupp.single v 1) = slotDegree p a + slotDegree p I := by
  obtain ⟨b, hb, e⟩ := slot_degree_of_mem_diff_support ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def complementWittShear (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (CoordIndex dep)) :
    CoordPolynomial K dep →ₐ[K] MvPolynomial {v // v ∉ S} (CoordPolynomial K dep) :=
  ((killCompl (R := CoordPolynomial K dep) Subtype.val_injective).restrictScalars K).comp (wittAdditionPullback p dep K)

private theorem coeff_complement_witt_shear {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (CoordIndex dep)) (Q : CoordPolynomial K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (complementWittShear p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  coeff_kill_compl _ _ _

theorem translationOnComplement : ComplementDerivativeShear := by
  intro p _ K _ r n S hS
  classical
  refine ⟨complementWittShear p K S, ⟨fun v hWitness => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩,
      coeff_complement_witt_shear S⟩
  · have hVMem : v ∈ S := by
      by_contra h
      exact hWitness ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeff_complement_witt_shear, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, D_zero]
      rfl
    · by_contra hNonzero
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hNonzero
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (slot_degree_derivative_X (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := coord_weight_le_slot_degree p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [coordinate_weight_single, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v hVMem u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_complement_witt_shear] at hβ
    rw [← weight_map_domain2]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (diff_single_X_triangular (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (CoordPolynomial K (constantDepth r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weight_add_of_slot_degree_add p (slot_degree_derivative_X (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constant_coeff_diff, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : CoordIndex (constantDepth r n) => p ^ v.1.2)
          (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeff_complement_witt_shear] at ha
    obtain ⟨b, hb, e⟩ := slot_degree_of_mem_diff_support ha
    rw [← weight_map_domain2, ← weight_add_of_slot_degree_add p e]
    exact hQ b hb

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem supported_diff_of_exponent_zero {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem prime_mul_lowest_weight_le_higher {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : CoordIndex (constantDepth r n)} (hWitness : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * coordWeight p v ≤ coordWeight p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [coordWeight, constantDepth, hWitness, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem coord_weight_le_index_weight {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : CoordIndex (constantDepth r n)} {a : WittMultiIndex (constantDepth r n)}
    (ha : a y ≠ 0) : coordWeight p y ≤ indexWeight p 1 a := by
  have h := multiIndexWeight_add (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, PolynomialElimination.multiIndexWeight_single] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := PolynomialElimination.unit_index_weight_nonneg (p := p) (a.erase y)
  have h3 := coord_weight_pos (p := p) y
  nlinarith

theorem removeHigherCoordinate : CoordinateRemovalCriterion := by
  intro hShiftDerivation dvd two ext pow hSum hAuxiliary hPreparation p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ hUpper8 he hp hInf
  classical
  by_contra hnot
  let M : Submonoid (CoordPolynomial K (constantDepth r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (derivativeIdeal p (c + 2 * δ) Q : Set (CoordPolynomial K (constantDepth r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx hRightMem => hnot ⟨x, hx, hRightMem.2, hRightMem.1⟩
  obtain ⟨q, hq, hLeQ, hQDisjoint⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 hQDisjoint hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, hRBound, hRS, hRProp, hRExtra⟩ := pow p K r m S Q c γ δ e hS hQ hδ hUpper8 he hInf
  have hRelR : DerivativesInIdeal p q (ρ * δ) R := by
    refine hSum p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ hRProp
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact hLeQ
  have hRWeight : R ∈ weightAtMost p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have hFactorialProdLe : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have hFactorialProdCastLe : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast hFactorialProdLe
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hRExtra a ha).trans hFactorialProdCastLe
  obtain ⟨F, hIrred, hFDvdR, hFProp⟩ := hAuxiliary p K r (m + 1) q R (ρ * δ) hq hRBound hRWeight hRelR
  have hF0 : F ≠ 0 := hIrred.ne_zero
  have hFSupported : F ∈ supported K S := dvd _ K S F R hRBound hRS hFDvdR
  have hNonzero : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2
      (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hFMemQ : F ∈ q := by
    obtain ⟨a, ha⟩ := hNonzero
    have h := hFProp a ha 0 (by
      rw [PolynomialElimination.indexWeight_zero]
      exact div_nonneg (PolynomialElimination.unit_index_weight_nonneg a) hp0.le)
    rwa [D_zero, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F hFMemQ (supported_diff_of_exponent_zero hFSupported h))
  obtain ⟨v, hVSpec, hVExtra⟩ := hPreparation p K r (m + 1) F hIrred
  set G := D p K (Finsupp.single v 1) F with hG
  have hSingleWeight : indexWeight p 1 (Finsupp.single v 1) = coordWeight p v := by
    rw [PolynomialElimination.multiIndexWeight_single, Nat.cast_one, one_mul]
  have hGMemQ : G ∈ q := by
    refine hFProp a ha _ ?_
    rw [hSingleWeight, le_div_iff₀ hp0, mul_comm]
    exact (prime_mul_lowest_weight_le_higher hVSpec hy).trans (coord_weight_le_index_weight hay)
  have hGSupported : G ∈ supported K S := hShiftDerivation p K r (m + 1) S hS _ F hFSupported
  have hFNotDvdG : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' hNonzero (indexWeight p 1)
    have hFWeightSup : F ∈ weightAtMost p _ K 1 (F.support.sup' hNonzero (indexWeight p 1)) :=
      mem_weightAtMost_iff.2 fun b hb => Finset.le_sup' (indexWeight p 1) hb
    have hSingleEstimate := deriv_mem_weightedDegLe (Finsupp.single v 1) hFWeightSup
    have hHNeZero2 : H ≠ 0 := by
      rintro rfl
      exact hVExtra (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hHNeZero2)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * coordWeight p u) F H a₁ ha₁ b hb).2
    change indexWeight p 1 a₁ + indexWeight p 1 b ≤ indexWeight p 1 d at hle
    rw [← hH] at hd
    have hDWeight := mem_weightAtMost_iff.1 hSingleEstimate d hd
    rw [hSingleWeight, ht] at hDWeight
    have := PolynomialElimination.unit_index_weight_nonneg (p := p) b
    have := coord_weight_pos (p := p) v
    linarith
  obtain ⟨H, hHMemSpan, hHNeZero2, hHSpec2⟩ := two _ K S y F G hIrred hFSupported hGSupported hFNotDvdG
  have hHMemQ : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hFMemQ, hGMemQ⟩)) hHMemSpan
  exact hHNeZero2 (hout H hHMemQ hHSpec2)

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private def positiveLevelCoordEquiv (r m : ℕ) :
    ({v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}ᶜ : Set (CoordIndex (constantDepth r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [constantDepth] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [constantDepth]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, hWitness⟩ := v
    have h₂ : j ≠ 0 := hWitness
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem ncard_positive_level_coords (r m : ℕ) :
    ({v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}ᶜ : Set (CoordIndex (constantDepth r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (positiveLevelCoordEquiv r m), Nat.card_prod, Nat.card_fin,
      Nat.card_fin]

private theorem lowest_coords_downward_closed (r m : ℕ) : IsLevelDownwardClosed {v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0} := by
  intro v hWitness u _ hu
  simp only [Set.mem_ofPred_eq] at hWitness ⊢
  omega

private theorem downward_closed_remove_max_level {r m : ℕ} {S : Set (CoordIndex (constantDepth r (m + 1)))} (hS : IsLevelDownwardClosed S)
    {y : CoordIndex (constantDepth r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) :
        IsLevelDownwardClosed (S \ {y}) := by
  intro v hWitness u hu₁ hu₂
  refine ⟨hS v hWitness.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨hWitness.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact hWitness.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem eliminate_remaining_higher_coords (hDrop : RemovePositiveLevelCoordinate) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : CoordPolynomial K (constantDepth r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ weightAtMost p _ K 1 γ)
        (hδ : 0 < δ)
    (hUpper8 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (CoordIndex (constantDepth r (m + 1)))) (c : ℝ), IsLevelDownwardClosed S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → HasSupportedNonzero (derivativeIdeal p c Q) S →
      HasSupportedNonzero (derivativeIdeal p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ hDropUniv
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using hDropUniv
  | succ n ih =>
    intro S c hS hsub hn hc hDropUniv
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have hNonzero : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2)
        (hfin.toFinset_nonempty.mpr hNonzero)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have hHeightLeY : ∀ v ∈ S \ {v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v hWitness =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr hWitness)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega))
          (Nat.pow_le_pow_right he0 (by omega))) hp
    have hDropApplied := hDrop p K r m S y Q c γ δ e hS hy0 hγ hδ hUpper8 he hpk hDropUniv
    have hCardCompl := Set.ncard_add_ncard_compl S
    have hCardComplErase := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have hCardPos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (downward_closed_remove_max_level hS hy0 hHeightLeY)
      (fun v hWitness => ⟨hsub hWitness, by rintro rfl; exact hy0 hWitness⟩) hn' (by omega) hDropApplied
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem reduceToLevelZero : BasePowerOfCoordinateRemoval := by
  intro hInd hDrop p _ K _ _ _ r m Q γ δ e hQ hγ hδ hUpper8 he hp
  have hstart : HasSupportedNonzero (derivativeIdeal p 0 Q) (Set.univ : Set (CoordIndex (constantDepth r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [indexWeight], by rw [D_zero]; rfl⟩,
        hQ, by simp [MvPolynomial.supported_univ]⟩
  have hDropUniv := eliminate_remaining_higher_coords hDrop p K r m Q γ δ e hγ hδ hUpper8 he hp (r * m) Set.univ 0
      (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, ncard_positive_level_coords]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, hdeg⟩ :=
    hInd p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e
        (lowest_coords_downward_closed r m) hγ hδ hUpper8 he hDropUniv
  rw [ncard_positive_level_coords] at hdeg
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, hdeg⟩

end ArithmeticCore.PolynomialElimination

end

end
