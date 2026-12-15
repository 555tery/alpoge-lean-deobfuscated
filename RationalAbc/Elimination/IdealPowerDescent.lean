import RationalAbc.Elimination.IdealPowerReduction
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Descending from an ideal power in positive characteristic

Project 11, P.M90617. Original mathematics: Alpöge–Anonymous–Claude.
The generator reduction allows a sufficiently large power of a witness
to be expressed using q-th powers of at most card σ + 1 generators,
where q is a power of the characteristic. Apply inverse Frobenius to
the coefficients and select one nonzero residue class of exponents
modulo q. This gives an element of the original ideal, with the same
support restriction and the original linear weight bound.

The private weight predicate is a local spelling of P.M90124's w548576;
it can be shared with the leading-coefficient packet once that lands.
The final corollary supplies the reduction from the preceding module.
-/

open MvPolynomial Finsupp
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 7–8
private def descentWeightBound {σ R : Type} [CommSemiring R] (w : σ → ℕ) (Q : MvPolynomial σ R) (y : ℕ) : Prop :=
  ∀ a ∈ Q.support, weight w a ≤ y

-- Project 11 · P.M90124 · lines 83–87
def IdealPowerDescent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (σ K : Type) [Fintype σ] [Field K] [IsAlgClosed K] [CharP K p] (w : σ → ℕ) (S : Set σ)
    (J : Ideal (MvPolynomial σ K)) (R : MvPolynomial σ K) (ρ c : ℕ), 0 < ρ → R ≠ 0 → R ∈ supported K S →
    R ∈ J ^ ρ → descentWeightBound w R (c * ρ) →
    ∃ G, G ≠ 0 ∧ G ∈ supported K S ∧ G ∈ J ∧ descentWeightBound w G ((Fintype.card σ + 2) * c)

-- Project 11 · P.M90124 · line 100
def IdealPowerDescentFromReduction : Prop := IdealPowerGeneratorBound → IdealPowerDescent

section Slice

variable {σ K : Type} [Field K]

-- Project 11 · P.M90617 · lines 11–17
private lemma exponentEmbedding_injective {q : ℕ} (hq : 0 < q) (β : σ →₀ ℕ) :
    Function.Injective fun a : σ →₀ ℕ => β + q • a := by
  intro a b h
  ext v
  have := congrArg (fun m : σ →₀ ℕ => m v) h
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  exact Nat.eq_of_mul_eq_mul_left hq (by omega)

-- Project 11 · P.M90617 · lines 19–21
private def residueSlice (q : ℕ) (hq : 0 < q) (β : σ →₀ ℕ) (F : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ a ∈ F.support.preimage (fun a => β + q • a) (exponentEmbedding_injective hq β).injOn,
    monomial a (F.coeff (β + q • a))

-- Project 11 · P.M90617 · lines 23–32
private lemma coeff_residueSlice (q : ℕ) (hq : 0 < q) (β : σ →₀ ℕ) (F : MvPolynomial σ K) (a : σ →₀ ℕ) :
    (residueSlice q hq β F).coeff a = F.coeff (β + q • a) := by
  classical
  rw [residueSlice, MvPolynomial.coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_preimage, MvPolynomial.mem_support_iff, not_not] at h
    exact h.symm

-- Project 11 · P.M90617 · lines 34–36
private lemma residueSlice_add (q : ℕ) (hq : 0 < q) (β : σ →₀ ℕ) (F G : MvPolynomial σ K) :
    residueSlice q hq β (F + G) = residueSlice q hq β F + residueSlice q hq β G := by
  ext; simp [coeff_residueSlice]

-- Project 11 · P.M90617 · lines 38–41
private def residueSliceAddHom (q : ℕ) (hq : 0 < q) (β : σ →₀ ℕ) : MvPolynomial σ K →+ MvPolynomial σ K where
  toFun := residueSlice q hq β
  map_zero' := by ext; simp [coeff_residueSlice]
  map_add' := residueSlice_add q hq β

-- Project 11 · P.M90617 · lines 43–69
private lemma exponentEquation_iff {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q) (a b c : σ →₀ ℕ) :
    c + q • b = β + q • a ↔ b ≤ a ∧ c = β + q • (a - b) := by
  constructor
  · intro h
    have hExponent : ∀ v, c v + q * b v = β v + q * a v := fun v => by
      simpa using congrArg (fun m : σ →₀ ℕ => m v) h
    have hle : b ≤ a := by
      rw [Finsupp.le_def]
      intro v
      by_contra hlt
      push Not at hlt
      have h1 := hExponent v
      have h2 := hβ v
      have h3 : q * (a v + 1) ≤ q * b v := Nat.mul_le_mul_left q hlt
      rw [Nat.mul_add] at h3
      omega
    refine ⟨hle, ?_⟩
    ext v
    have h1 := hExponent v
    have h2 : q * b v ≤ q * a v := Nat.mul_le_mul_left q (Finsupp.le_def.1 hle v)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.tsub_apply, smul_eq_mul, Nat.mul_sub]
    omega
  · rintro ⟨hle, rfl⟩
    ext v
    have h2 : q * b v ≤ q * a v := Nat.mul_le_mul_left q (Finsupp.le_def.1 hle v)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.tsub_apply, smul_eq_mul, Nat.mul_sub]
    omega

-- Project 11 · P.M90617 · lines 71–89
private lemma residueSlice_mul_expand {q : ℕ} (hq : 0 < q) {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (A h : MvPolynomial σ K) : residueSlice q hq β (A * expand q h) = residueSlice q hq β A * h := by
  classical
  induction A using MvPolynomial.induction_on' with
  | monomial c r =>
    induction h using MvPolynomial.induction_on' with
    | monomial b s =>
      ext a
      rw [expand_monomial, monomial_mul_monomial, coeff_residueSlice, coeff_mul_monomial', coeff_monomial]
      by_cases hba : b ≤ a
      · rw [ite_eq_left hba, coeff_residueSlice, coeff_monomial]
        by_cases hc : c = β + q • (a - b)
        · rw [ite_eq_left ((exponentEquation_iff hβ a b c).2 ⟨hba, hc⟩), ite_eq_left hc]
        · rw [ite_eq_right (fun h => hc ((exponentEquation_iff hβ a b c).1 h).2), ite_eq_right hc, zero_mul]
      · rw [ite_eq_right hba, ite_eq_right (fun h => hba ((exponentEquation_iff hβ a b c).1 h).1)]
    | add h₁ h₂ ih₁ ih₂ =>
      rw [map_add, mul_add, residueSlice_add, ih₁, ih₂, mul_add]
  | add A₁ A₂ ih₁ ih₂ =>
    rw [add_mul, residueSlice_add, ih₁, ih₂, residueSlice_add, add_mul]

end Slice

-- Project 11 · P.M90617 · lines 93–99
private lemma descentWeightBound_mul {σ K : Type} [Field K] {w : σ → ℕ} {A B : MvPolynomial σ K} {x y : ℕ}
    (hA : descentWeightBound w A x) (hB : descentWeightBound w B y) : descentWeightBound w (A * B) (x + y) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hm)
  rw [map_add]
  exact Nat.add_le_add (hA a ha) (hB b hb)

-- Project 11 · P.M90617 · lines 101–112
private lemma descentWeightBound_pow {σ K : Type} [Field K] {w : σ → ℕ} {A : MvPolynomial σ K} {x : ℕ}
    (hA : descentWeightBound w A x) (n : ℕ) : descentWeightBound w (A ^ n) (n * x) := by
  induction n with
  | zero =>
    intro m hm
    classical
    rw [pow_zero, ← C_1, support_C] at hm
    simp only [one_ne_zero, ite_false, Finset.mem_singleton] at hm
    simp [hm]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact descentWeightBound_mul ih hA

-- Project 11 · P.M90617 · lines 114–139
private lemma ideal_power_le_generator_powers {A ι : Type} [CommRing A] [Fintype ι] [Nonempty ι] (g : ι → A) (q : ℕ) :
    Ideal.span (Set.range g) ^ (Fintype.card ι * q) ≤ Ideal.span (Set.range fun j => g j ^ q) := by
  classical
  have hle : Ideal.span (Set.range g) ≤ ∑ j, Ideal.span {g j} := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Finset.single_le_sum (f := fun j => Ideal.span {g j}) (fun _ _ => bot_le) (Finset.mem_univ j)
      (Ideal.subset_span rfl)
  refine (Ideal.pow_right_mono hle _).trans ?_
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_induction _ (· ≤ Ideal.span (Set.range fun j => g j ^ q))
    (fun a b ha hb => by rw [Submodule.add_eq_sup]; exact sup_le ha hb) bot_le ?_
  intro k hk
  rw [Finset.mem_piAntidiag] at hk
  obtain ⟨j, hj⟩ : ∃ j, q ≤ k j := by
    by_contra h
    push Not at h
    have hlt : ∑ j, k j < ∑ _j : ι, q := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
    rw [hk.1, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  refine Ideal.mul_le_right.trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  refine Ideal.mul_le_left.trans ?_
  refine (Ideal.pow_le_pow_right hj).trans ?_
  rw [Ideal.span_singleton_pow]
  exact Ideal.span_mono (Set.singleton_subset_iff.2 ⟨j, rfl⟩)

-- Project 11 · P.M90617 · lines 141–223
theorem descend_from_ideal_power : IdealPowerDescentFromReduction := by
  intro hReduction p _ σ K _ _ _ _ w S J R ρ c hρ hR hRS hRpower hRweight
  classical
  obtain ⟨g, s, hgmem, hgpower⟩ := hReduction σ K J
  have hp : p.Prime := Fact.out
  set e := s + ρ
  set q := p ^ e
  have hsq : s + ρ < q := Nat.lt_pow_self hp.one_lt
  have hq : 0 < q := by omega
  set i := (Fintype.card σ + 2) * q / ρ
  have hi1 : i * ρ ≤ (Fintype.card σ + 2) * q := Nat.div_mul_le_self _ _
  have hiUpper : (Fintype.card σ + 2) * q < i * ρ + ρ := Nat.lt_div_mul_add hρ
  have hExponentBound : s + (Fintype.card σ + 1) * q ≤ ρ * i := by
    have : (Fintype.card σ + 2) * q = (Fintype.card σ + 1) * q + q := by ring
    rw [mul_comm ρ]
    omega
  have hmem : R ^ i ∈ Ideal.span (Set.range fun j => g j ^ q) := by
    have h1 : R ^ i ∈ J ^ (s + (Fintype.card σ + 1) * q) :=
      Ideal.pow_le_pow_right hExponentBound (by rw [pow_mul]; exact Ideal.pow_mem_pow hRpower i)
    have h2 := ideal_power_le_generator_powers g q
    rw [Fintype.card_fin] at h2
    exact h2 (hgpower ((Fintype.card σ + 1) * q) h1)
  obtain ⟨A, hA⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  set r : K →+* K := ((iterateFrobeniusEquiv K p e).symm : K →+* K)
  have hFrobenius : ∀ h : MvPolynomial σ K, map r h ^ q = expand q h := by
    intro h
    rw [← map_iterateFrobenius_expand p (map r h) e, ← map_expand, map_map]
    have : (iterateFrobenius K p e).comp r = RingHom.id K := by
      ext x
      exact (iterateFrobeniusEquiv K p e).apply_symm_apply x
    rw [this, map_id]
  set F := map r (R ^ i) with hF
  have hExpandedSum : F = ∑ j, map r (A j) * expand q (g j) := by
    rw [hF, ← hA, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hFrobenius]
  have hF0 : F ≠ 0 := fun h =>
    pow_ne_zero i hR (map_injective r r.injective (h.trans (map_zero (map r)).symm))
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hF0
  set β : σ →₀ ℕ := m.mapRange (· % q) (Nat.zero_mod q)
  set a₀ : σ →₀ ℕ := m.mapRange (· / q) (Nat.zero_div q)
  have hβ : ∀ v, β v < q := fun v => Nat.mod_lt _ hq
  have hm' : m = β + q • a₀ := by
    ext v
    simp [β, a₀, Nat.mod_add_div]
  refine ⟨residueSlice q hq β F, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun P : MvPolynomial σ K => P.coeff a₀) h
    simp only [coeff_residueSlice, ← hm', AddMonoidAlgebra.coeff_zero] at this
    exact hm this
  · rw [MvPolynomial.mem_supported] at hRS ⊢
    intro v hExponent
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hExponent
    obtain ⟨a, ha, hva⟩ := hExponent
    rw [MvPolynomial.mem_support_iff, coeff_residueSlice] at ha
    apply hRS
    apply vars_pow R i
    apply vars_map (f := r)
    rw [mem_vars_iff_mem_support]
    refine ⟨β + q • a, MvPolynomial.mem_support_iff.2 ha, ?_⟩
    rw [Finsupp.mem_support_iff] at hva ⊢
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have : 0 < q * a v := Nat.mul_pos hq (Nat.pos_of_ne_zero hva)
    omega
  · have key : residueSlice q hq β F = ∑ j, residueSlice q hq β (map r (A j)) * g j := by
      rw [hExpandedSum]
      have := map_sum (residueSliceAddHom (K := K) q hq β) (fun j => map r (A j) * expand q (g j)) Finset.univ
      simp only [residueSliceAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
      rw [this]
      exact Finset.sum_congr rfl fun j _ => residueSlice_mul_expand hq hβ _ _
    rw [key]
    exact J.sum_mem fun j _ => J.mul_mem_left _ (hgmem j)
  · intro a ha
    rw [MvPolynomial.mem_support_iff, coeff_residueSlice] at ha
    have h1 : β + q • a ∈ (R ^ i).support := support_map_subset r _ (MvPolynomial.mem_support_iff.2 ha)
    have h2 := descentWeightBound_pow hRweight i _ h1
    rw [map_add, map_nsmul, smul_eq_mul] at h2
    have h3 : q * weight w a ≤ q * ((Fintype.card σ + 2) * c) := by
      calc q * weight w a ≤ i * (c * ρ) := by omega
        _ = c * (i * ρ) := by ring
        _ ≤ c * ((Fintype.card σ + 2) * q) := Nat.mul_le_mul_left c hi1
        _ = q * ((Fintype.card σ + 2) * c) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hq

-- Supply the two already translated prerequisites through P.M55705.
theorem ideal_power_descent : IdealPowerDescent :=
  descend_from_ideal_power (reduce_ideal_powers polynomial_dependence reduce_subspace_preserving_image)

end RationalAbcReading.Elimination
