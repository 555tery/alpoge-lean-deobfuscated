/- Reading edition
Develops slot degrees, graded subsemirings of polynomials, power gradings, the submonoid
of exponential polynomials, and shows linear coefficients of exponential polynomials are
Frobenius powers that are nilpotent.
-/

module
public import P.CoordinateModels.W.WittExponentialCoefficientIdentities

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedExponentials
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def coord3 (l : ι) (k : ℕ) (h : k < dep l) : CoordIndex dep := ⟨(l, k), h⟩

theorem slot_degree_zero : slotDegree p (0 : WittMultiIndex dep) = 0 := funext fun _ => map_zero _

theorem slot_degree_add (I J : WittMultiIndex dep) : slotDegree p (I + J) = slotDegree p I + slotDegree p J :=
    funext fun _ => map_add _ _ _

theorem slotDegree_nsmul (n : ℕ) (I : WittMultiIndex dep) : slotDegree p (n • I) = n • slotDegree p I := funext fun _ => map_nsmul _ _ _

theorem slot_degree_single (v : CoordIndex dep) (s : ℕ) : slotDegree p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l
  rw [slotDegree, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h]
  · simp [h, Ne.symm h]

theorem slotDegree_single_coord (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    slotDegree p (Finsupp.single (coord3 l k h) s) = Pi.single l (s * p ^ k) :=
  slot_degree_single _ _

theorem exists_one_le_slotDegree (hp : 0 < p) {I : WittMultiIndex dep} (hI : I ≠ 0) : ∃ l, 1 ≤ slotDegree p I l := by
  obtain ⟨v, hCoordNe⟩ := Finsupp.ne_iff.1 hI
  have e : I - Finsupp.single v 1 + Finsupp.single v 1 = I :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hCoordNe))
  refine ⟨v.1.1, ?_⟩
  rw [← e, slot_degree_add, slot_degree_single, Pi.add_apply, Pi.single_eq_same, one_mul]
  exact le_add_left (Nat.pow_pos hp)

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def EquivariantBasisChanges (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (CoordPolynomial A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (slotDegree p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rw [coeff_one]
    split_ifs with h
    · rw [← h, slot_degree_zero]; exact SetLike.one_mem_graded Φ
    · exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, slot_degree_add]
    exact SetLike.mul_mem_graded (hP _) (hQ _)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem monomial_mem_gradedSubsemiring {J : WittMultiIndex dep} {a : A} (ha : a ∈ Φ (slotDegree p J)) :
    monomial J a ∈ EquivariantBasisChanges p dep Φ := fun I => by
  rw [coeff_monomial]
  split_ifs with h
  · exact h ▸ ha
  · exact zero_mem _

end iso

def powerGrading (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem powerGrading_gradedMonoid (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (powerGrading w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, by simp, by simp⟩
  mul_mem := fun w w' x y hx hy => by
    have := AddSubmonoid.mul_mem_mul hx hy
    rw [powerGrading, powerGrading, AddSubmonoid.closure_mul_closure] at this
    refine AddSubmonoid.closure_mono ?_ this
    rintro _ ⟨_, ⟨s, rfl, rfl⟩, _, ⟨t, rfl, rfl⟩, rfl⟩
    exact ⟨s + t, (add_smul _ _ _).symm, (pow_add _ _ _).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (powerGrading w₀ ν) := powerGrading_gradedMonoid w₀ ν

omit [DecidableEq ι] in
theorem exists_eq_mul_pow_of_mem_powerGrading {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A} (hx : x ∈ powerGrading w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  by_cases h : ∃ s : ℕ, w = s • w₀
  · obtain ⟨s, rfl⟩ := h
    have : powerGrading w₀ ν (s • w₀) ≤ AddSubmonoid.closure {ν ^ s} := by
      refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
      rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl) (congrFun ht l), Set.mem_singleton_iff]
    obtain ⟨z, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 (this hx)
    exact ⟨s, z, rfl, nsmul_eq_mul _ _⟩
  · have : powerGrading w₀ ν w ≤ ⊥ := AddSubmonoid.closure_le.2 fun _ ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ h
    exact absurd (AddSubmonoid.mem_bot.1 (this hx)) h0

omit [DecidableEq ι] in
theorem coeff_mul_single_one (v : CoordIndex dep) (P Q : CoordPolynomial A dep) :
    (P * Q).coeff (Finsupp.single v 1) =
      P.coeff (Finsupp.single v 1) * constantCoeff Q + constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : CoordPolynomial A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem prod_coeff_single_one {β : Type} (v : CoordIndex dep) (s : Finset β) {f : β → CoordPolynomial A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one, (Finsupp.single_ne_zero.2 one_ne_zero).symm]
  | insert b s hb ih =>
    have hs : ∀ b ∈ s, constantCoeff (f b) = 1 := fun b h => hf b (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, Finset.sum_insert hb, coeff_mul_single_one, ih hs, map_prod,
      Finset.prod_eq_one hs, hf b (Finset.mem_insert_self _ _), mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def exponentialSubmonoid : Submonoid (CoordPolynomial A dep) where
  carrier := {T | IsWittExponential p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, mul_one], fun S _ _ x y => by
      rw [map_mul, map_mul, map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem mem_exponentialSubmonoid_iff {T : CoordPolynomial A dep} : T ∈ exponentialSubmonoid p dep A ↔ IsWittExponential p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : CoordPolynomial A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem coeff_mem_coeffSpan (T : CoordPolynomial A dep) (I : WittMultiIndex dep) : T.coeff I ∈ coeffSpan p K T (slotDegree p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem coeffSpan_gradedMonoid (h : IsWittExponential p T) : SetLike.GradedMonoid (coeffSpan p K T) where
  one_mem := by
    have := coeff_mem_coeffSpan (p := p) K T 0
    rwa [slot_degree_zero, ← constantCoeff_eq, h.zero] at this
  mul_mem := fun _ _ _ _ hx hy => h.mul_mem2 K hx hy

theorem linear_coeff_eq_pow (hp : (p : A) = 0) (h : IsWittExponential p T) (l : ι) (h0 : 0 < dep l) (k : ℕ) (hk : k < dep l) :
    T.coeff (Finsupp.single (coord3 l k hk) 1) = T.coeff (Finsupp.single (coord3 l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ← ih (by omega)]
    exact (h.coeff_single_pow_p_eq_next hp l k 1 hk).symm

theorem linear_coeff_pow_nilpotent (hp : (p : A) = 0) (h : IsWittExponential p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (coord3 l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have := h.coeff_last_slot_pow_p_eq_zero hp (coord3 l k (by omega)) hk.symm one_ne_zero
  rw [linear_coeff_eq_pow hp h l h0, ← pow_mul, ← pow_succ, ← hk] at this
  exact this

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedExponentials
