import RationalAbc.Elimination.ClosedSupportDerivative
import RationalAbc.Elimination.RelationInterface
import RationalAbc.Certificates.Derivative

/-!
# Translation restricted to the complement of a closed coordinate set

Project 11, P.M36572. Original mathematics: Alpöge–Anonymous–Claude.
Restrict the expansion variables to the complement of S. Coordinates in
S are fixed, the leading term of every complementary coordinate is its
own variable, and every remaining outer term has strictly lower weight.
The joint weight bound is inherited from the slot-degree identity.

The original proof is adapted to existing standalone derivative lemmas,
the shared relation interface, and Mathlib's coefficient-of-killCompl lemma.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · lines 22–26
def TranslationOnComplement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (WittCoordIdx (constantDepth r n))), ClosedCoordinateSupport S →
    ∃ τ : WittCoordinatePolynomial K (constantDepth r n) →ₐ[K] MvPolynomial {v // v ∉ S} (WittCoordinatePolynomial K (constantDepth r n)),
      TriangularShift (fun v => p ^ v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = wittDerivative p K (β.mapDomain Subtype.val) Q

-- Project 11 · P.M44118 · lines 168–169 · adapted
private theorem constantCoeff_derivative {p : ℕ} [Fact p.Prime] {ι : Type}
    {dep : ι → ℕ} {K : Type} [Field K] (I : WittMultiIndex dep)
    (Q : WittCoordinatePolynomial K dep) :
    constantCoeff (wittDerivative p K I Q) = Q.coeff I := by
  let f : WittCoordinatePolynomial K dep →ₐ[K] K := aeval (fun _ => 0)
  have hf : f.toRingHom = constantCoeff := by
    ext R
    simp [f, aeval_zero']
  let g : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep →ₐ[K]
      WittCoordinatePolynomial K dep := (mapAlgHom f).restrictScalars K
  have hg : g.comp (expandAtSum p dep K) = AlgHom.id K _ := by
    apply algHom_ext
    intro v
    rw [AlgHom.comp_apply, expand_X]
    change MvPolynomial.map f.toRingHom _ = X v
    rw [← WittVector.map_coeff, map_add, WittVector.map_map]
    have hzero : WittVector.map ((C : K →+* WittCoordinatePolynomial K dep).comp f.toRingHom) (wittVariables p dep K v.1.1) = 0 := by
      ext j
      rw [WittVector.map_coeff, RingHom.comp_apply, WittVector.zero_coeff]
      by_cases hj : j < dep v.1.1
      · rw [Coord.coeff_lt_depth hj, hf, constantCoeff_X, map_zero]
      · simp [wittVariables, hj]
    have hvar : WittVector.map (MvPolynomial.map f.toRingHom)
        (wittVariables p dep (WittCoordinatePolynomial K dep) v.1.1) =
        wittVariables p dep K v.1.1 := by
      ext j
      rw [WittVector.map_coeff]
      by_cases hj : j < dep v.1.1
      · rw [Coord.coeff_lt_depth hj, Coord.coeff_lt_depth hj, map_X]
      · simp [wittVariables, hj]
    -- The map on the outer polynomial sends C(r) to C(f(r)).
    have hmap : (MvPolynomial.map f.toRingHom).comp
        (C : WittCoordinatePolynomial K dep →+*
          WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) =
        (C : K →+* WittCoordinatePolynomial K dep).comp f.toRingHom := by
      ext R
      simp
    rw [hmap, hzero, hvar, zero_add, Coord.coeff_index]
  have hQ := DFunLike.congr_fun hg Q
  change MvPolynomial.map f.toRingHom (expandAtSum p dep K Q) = Q at hQ
  have h := congrArg (fun R : WittCoordinatePolynomial K dep => R.coeff I) hQ
  rw [coeff_map, hf] at h
  exact h

-- Project 11 · P.M44118 · lines 294–302 · adapted
private theorem derivative_same_variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]
    {dep : ι → ℕ} {K : Type} [Field K] (v : WittCoordIdx dep) :
    wittDerivative p K (Finsupp.single v 1) (X v) = 1 := by
  rw [wittDerivative_eq_coeff, expand_linear_coeff, carry_linear_coeff_zero (fun h => lt_irrefl _ h.2)]
  simp

-- Project 11 · P.M36572 · line 26 · adapted
private theorem weight_mapDomain {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

-- Project 11 · P.M36572 · line 31 · adapted
private theorem totalWeight_eq_sum_slotDegree (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (a : WittMultiIndex dep) :
    weight (fun v : WittCoordIdx dep => p ^ v.1.2) a = ∑ l, slotDegree p a l := by
  simp only [slotDegree, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

-- Project 11 · P.M36572 · line 38 · adapted
private theorem totalWeight_of_slotDegree_add (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {a b c : WittMultiIndex dep}
    (h : slotDegree p b = slotDegree p a + slotDegree p c) :
    weight (fun v : WittCoordIdx dep => p ^ v.1.2) b =
      weight (fun v : WittCoordIdx dep => p ^ v.1.2) a + weight (fun v : WittCoordIdx dep => p ^ v.1.2) c := by
  rw [totalWeight_eq_sum_slotDegree, totalWeight_eq_sum_slotDegree, totalWeight_eq_sum_slotDegree, h, ← Finset.sum_add_distrib]
  rfl

-- Project 11 · P.M36572 · line 45 · adapted
private theorem pow_le_slotDegree (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : WittMultiIndex dep} {u : WittCoordIdx dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ slotDegree p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : WittCoordIdx dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [slotDegree] using h

-- Project 11 · P.M36572 · line 50 · adapted
private theorem slotDegree_single_variable (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : WittCoordIdx dep) (l : ι) :
    slotDegree p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [slotDegree, weight_single]

-- Project 11 · P.M36572 · line 54 · adapted
private theorem slotDegree_of_variable_derivative {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
    {I a : WittMultiIndex dep} {v : WittCoordIdx dep} (ha : a ∈ (wittDerivative p K I (X v)).support) :
    slotDegree p (Finsupp.single v 1) = slotDegree p a + slotDegree p I := by
  obtain ⟨b, hb, e⟩ := support_derivative ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

-- Project 11 · P.M36572 · line 61 · adapted
private def translateOnComplement (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} (S : Set (WittCoordIdx dep)) :
    WittCoordinatePolynomial K dep →ₐ[K] MvPolynomial {v // v ∉ S} (WittCoordinatePolynomial K dep) :=
  ((killCompl (R := WittCoordinatePolynomial K dep) Subtype.val_injective).restrictScalars K).comp (expandAtSum p dep K)

-- Project 11 · P.M36572 · line 65 · adapted
private theorem coeff_translateOnComplement {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (WittCoordIdx dep)) (Q : WittCoordinatePolynomial K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (translateOnComplement p K S Q).coeff β = wittDerivative p K (β.mapDomain Subtype.val) Q :=
  MvPolynomial.coeff_killCompl _

-- Project 11 · P.M36572 · line 70 · adapted
theorem translation_on_complement : TranslationOnComplement := by
  intro p _ K _ r n S hS
  classical
  refine ⟨translateOnComplement p K S, ⟨fun v hOutsideRange => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, coeff_translateOnComplement S⟩
  · have hvS : v ∈ S := by
      by_contra h
      exact hOutsideRange ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeff_translateOnComplement, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, derivative_zero]
      rfl
    · by_contra hNonzero
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hNonzero
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (slotDegree_of_variable_derivative (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := pow_le_slotDegree p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [slotDegree_single_variable, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v hvS u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_translateOnComplement] at hβ
    rw [← weight_mapDomain]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, derivative_same_variable (p := p) (K := K) v.1, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (WittCoordinatePolynomial K (constantDepth r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := totalWeight_of_slotDegree_add p (slotDegree_of_variable_derivative (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constantCoeff_derivative, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : WittCoordIdx (constantDepth r n) => p ^ v.1.2) (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeff_translateOnComplement] at ha
    obtain ⟨b, hb, e⟩ := support_derivative ha
    rw [← weight_mapDomain, ← totalWeight_of_slotDegree_add p e]
    exact hQ b hb

end RationalAbcReading.Elimination
