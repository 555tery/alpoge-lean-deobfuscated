import RationalAbc.Certificates.Derivative
import RationalAbc.Elimination.FrobeniusObstruction
import Mathlib

/-!
# First Witt derivatives and the level-zero obstruction

Original mathematics: Alpöge–Anonymous–Claude, project 11.
Translate the ordinary partial-derivative expansion and the induction
through the triangular coefficient matrix (P.M44118). The power iteration
and final irreducibility argument are those of P.M82888 and P.M55106.
The carry lemma gives the triangular coefficient identities. The prime
power shift is still an explicit hypothesis of the conditional corollary;
its proof is not asserted here.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

section Carry

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

-- Project 11 · Q.M31110 · lines 94–101 · adapted
private theorem mem_witt_subring_range (A : Subring S) (w : WittVector p S) :
    w ∈ (WittVector.map A.subtype).range ↔ ∀ j, w.coeff j ∈ A := by
  constructor
  · rintro ⟨v, rfl⟩ j
    rw [WittVector.map_coeff]
    exact (v.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]

-- Project 11 · Q.M31110 · lines 231–242
private theorem add_first_nonzero_coeff {x y : WittVector p S} {j : ℕ}
    (hx : ∀ l < j, x.coeff l = 0) (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  obtain ⟨u, rfl⟩ : ∃ u, x = WittVector.verschiebung^[j] u := ⟨_, WittVector.eq_iterate_verschiebung hx⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = WittVector.verschiebung^[j] v := ⟨_, WittVector.eq_iterate_verschiebung hy⟩
  rw [← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have h1 := WittVector.iterate_verschiebung_coeff (u + v) j 0
  have h2 := WittVector.iterate_verschiebung_coeff u j 0
  have h3 := WittVector.iterate_verschiebung_coeff v j 0
  simp only [zero_add] at h1 h2 h3
  rw [h1, h2, h3, WittVector.add_coeff_zero]

-- Project 11 · Q.M31110 · lines 245–282 · adapted
-- The subring of Witt vectors is expressed directly as the map range.
theorem add_carry_mem_subring {a b : WittVector p S} (A : Subring S) (j : ℕ)
    (ha : ∀ l < j, a.coeff l ∈ A) (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have hselect : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l
    simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  have hcA : ∀ l, c.coeff l ∈ A := by
    have h : c ∈ (WittVector.map A.subtype).range := by
      refine add_mem ((mem_witt_subring_range A _).2 fun l => ?_)
        ((mem_witt_subring_range A _).2 fun l => ?_) <;>
        · rw [hselect]
          split_ifs with h
          · first | exact ha l h | exact hb l h
          · exact zero_mem _
    exact (mem_witt_subring_range A c).1 h
  set a2 := WittVector.select (fun i => ¬P i) a
  set b2 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl
    rw [hselect]
    simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + b2)) := by
    have ha2 : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have hb2 : WittVector.select P b + b2 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -ha2 - hb2
  have hab := add_first_nonzero_coeff (hi a) (hi b)
  have hcab := add_first_nonzero_coeff (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [hselect, if_neg (lt_irrefl j)]
    have h1 : c2.coeff j = c.coeff j := by rw [hselect]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [hselect]; simp [P]
    have h3 : b2.coeff j = b.coeff j := by rw [hselect]; simp [P]
    rw [h1, h2, h3]
    convert hcA j using 1
    ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left
      rw [hselect, if_neg hl]

end Carry

section Triangular
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]
  {dep : ι → ℕ} {K : Type} [Field K]

-- Project 11 · P.M59446 · lines 12–17
private def lowerCoordinates (u : WittCoordIdx dep) : Set (WittCoordIdx dep) :=
  {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

private def additionCarry (u : WittCoordIdx dep) :
    WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep :=
  expandAtSum p dep K (X u) - C (X u) - X u

-- Project 11 · P.M59446 · lines 18–20
private theorem X_mem_supported {σ R : Type*} [CommRing R] {T : Set σ} {t : σ}
    (ht : t ∈ T) : (X t : MvPolynomial σ R) ∈ MvPolynomial.supported R T :=
  Algebra.subset_adjoin ⟨t, ht, rfl⟩

-- Project 11 · P.M59446 · lines 21–29
private theorem additionCarry_mem_subring (u : WittCoordIdx dep)
    (A : Subring (WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep))
    (hw : ∀ t ∈ lowerCoordinates u, C (X t) ∈ A)
    (he : ∀ t ∈ lowerCoordinates u, X t ∈ A) :
    additionCarry (p := p) (K := K) u ∈ A := by
  have h := add_carry_mem_subring
    (a := WittVector.map (C : WittCoordinatePolynomial K dep →+*
      WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) (wittVariables p dep K u.1.1))
    (b := wittVariables p dep (WittCoordinatePolynomial K dep) u.1.1)
    A u.1.2 (fun i hi => ?_) (fun i hi => ?_)
  · rwa [WittVector.map_coeff, Coord.coeff_index, Coord.coeff_index, ← Auxiliary.expand_X] at h
  · rw [WittVector.map_coeff, Coord.coeff_lt_depth (hi.trans u.2)]
    exact hw _ ⟨rfl, hi⟩
  · rw [Coord.coeff_lt_depth (hi.trans u.2)]
    exact he _ ⟨rfl, hi⟩

-- Project 11 · P.M59446 · lines 31–37
private theorem additionCarry_coeff_zero {u v : WittCoordIdx dep} (hv : v ∉ lowerCoordinates u) :
    (additionCarry (p := p) (K := K) u).coeff (single v 1) = 0 := by
  have h : additionCarry (p := p) (K := K) u ∈
      MvPolynomial.supported (WittCoordinatePolynomial K dep) (lowerCoordinates u) :=
    additionCarry_mem_subring u
      (MvPolynomial.supported (WittCoordinatePolynomial K dep) (lowerCoordinates u)).toSubring
      (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => X_mem_supported ht
  by_contra h0
  exact hv (mem_supported.1 h ((mem_vars_iff_mem_support v).2
    ⟨_, MvPolynomial.mem_support_iff.2 h0, by simp⟩))

-- Project 11 · P.M59446 · lines 39–44
private theorem additionCarry_coeff_supported (u : WittCoordIdx dep) (I : WittMultiIndex dep) :
    (additionCarry (p := p) (K := K) u).coeff I ∈ MvPolynomial.supported K (lowerCoordinates u) := by
  obtain ⟨G, hG⟩ := additionCarry_mem_subring (p := p) u
    (MvPolynomial.map (σ := WittCoordIdx dep) (MvPolynomial.supported K (lowerCoordinates u)).toSubring.subtype).range
    (fun t ht => ⟨C ⟨X t, X_mem_supported ht⟩, map_C _ _⟩) fun t _ => ⟨X t, map_X _ _⟩
  rw [← hG, coeff_map]
  exact (G.coeff I).2

-- Project 11 · P.M59446 · lines 46–52
private theorem first_coeff_addition (u v : WittCoordIdx dep) :
    (expandAtSum p dep K (X u)).coeff (single v 1) =
      (if u = v then 1 else 0) + (additionCarry (p := p) (K := K) u).coeff (single v 1) := by
  have h0 : (0 : WittMultiIndex dep) ≠ single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  rw [additionCarry, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C, ite_eq_right h0, coeff_X]
  simp only [Finsupp.single_left_inj one_ne_zero]
  ring

end Triangular

section FirstDerivative
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι]
  {dep : ι → ℕ} {K : Type} [Field K]

-- Project 11 · P.M44118 · lines 311–315
private theorem first_derivative_mul (v : WittCoordIdx dep) (Q R : WittCoordinatePolynomial K dep) :
    wittDerivative p K (single v 1) (Q * R) =
      wittDerivative p K (single v 1) Q * R + Q * wittDerivative p K (single v 1) R := by
  rw [derivative_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [derivative_zero, add_comm]

-- Project 11 · P.M44118 · lines 317–338
theorem first_derivative_partial_sum (v : WittCoordIdx dep) (Q : WittCoordinatePolynomial K dep) :
    wittDerivative p K (single v 1) Q =
      ∑ u : WittCoordIdx dep, wittDerivative p K (single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : WittMultiIndex dep) ≠ single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [wittDerivative_eq_coeff]
    have hc : expandAtSum p dep K (C c) =
        (C (C c) : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) :=
      (expandAtSum p dep K).commutes c
    rw [hc]
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [first_derivative_mul, hQ, Finset.sum_mul]
    have h : Q * wittDerivative p K (single v 1) (X u) =
        ∑ t : WittCoordIdx dep, wittDerivative p K (single v 1) (X t) * (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

-- Project 11 · P.M44118 · lines 294–309
-- All three conclusions of the original theorem, including coefficient support.
theorem first_derivative_triangular_full (v u : WittCoordIdx dep) :
    (u = v → wittDerivative p K (single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → wittDerivative p K (single v 1) (X u) = 0) ∧
    wittDerivative p K (single v 1) (X u) ∈
      MvPolynomial.supported K {t : WittCoordIdx dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [wittDerivative_eq_coeff, first_coeff_addition]
  refine ⟨?_, fun h => ?_, add_mem ?_ (additionCarry_coeff_supported u _)⟩
  · rintro rfl
    rw [additionCarry_coeff_zero (fun h => lt_irrefl _ h.2)]
    simp
  · have hne : u ≠ v := by
      rintro rfl
      simp at h
    rw [additionCarry_coeff_zero (fun hv => h.elim (fun h => h hv.1.symm) fun h => lt_asymm h hv.2)]
    simp [hne]
  · split_ifs
    exacts [one_mem _, zero_mem _]

-- Local interface for the existing diagnostic stack; a projection of the full theorem.
def FirstDerivativeTriangular (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : Prop :=
  ∀ v u : WittCoordIdx dep,
    (u = v → wittDerivative p K (single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → wittDerivative p K (single v 1) (X u) = 0)

theorem first_derivative_triangular : FirstDerivativeTriangular p K dep := by
  intro v u
  exact ⟨(first_derivative_triangular_full v u).1, (first_derivative_triangular_full v u).2.1⟩

-- Project 11 · P.M44118 · lines 340–356 · adapted
-- Keep the original coefficient identities explicit in this reusable lemma.
theorem partial_zero_of_first_derivatives_zero
    (tri : FirstDerivativeTriangular p K dep) {l : ι} {Q : WittCoordinatePolynomial K dep}
    (h : ∀ v : WittCoordIdx dep, v.1.1 = l → wittDerivative p K (single v 1) Q = 0)
    (v : WittCoordIdx dep) (hv : v.1.1 = l) : pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := first_derivative_partial_sum (p := p) v Q
    rw [h v hv, Finset.sum_eq_single v, (tri v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(tri v u).2 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans hv
        have hlevel : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun he =>
          hu (Subtype.ext (Prod.ext hlt.1 he.symm))
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end FirstDerivative

-- The s=1 instance of P.M62172: w482457.
def FirstDerivativePrimeShift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    {ι : Type} [DecidableEq ι] (dep : ι → ℕ) : Prop :=
  ∀ (l : ι) (i : ℕ) (hi : i + 1 < dep l),
    wittDerivative p K (single (⟨(l, i), Nat.lt_of_succ_lt hi⟩ : WittCoordIdx dep) 1) ^ p =
      wittDerivative p K (single (⟨(l, i + 1), hi⟩ : WittCoordIdx dep) 1)

-- Project 11 · P.M82888 · w197727 · adapted
theorem first_derivative_level_power {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (shift : FirstDerivativePrimeShift p K dep)
    (l : ι) (h0 : 0 < dep l) (i : ℕ) (hi : i < dep l) :
    wittDerivative p K (single (⟨(l, 0), h0⟩ : WittCoordIdx dep) 1) ^ p ^ i =
      wittDerivative p K (single (⟨(l, i), hi⟩ : WittCoordIdx dep) 1) := by
  induction i with
  | zero => rw [pow_zero, pow_one]
  | succ i ih => rw [pow_succ, pow_mul, ih (by omega), shift l i hi]

-- Project 11 · P.M00775 · lines 48–50
def NonzeroLevelZeroDerivative : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (r n : ℕ) (F : WittCoordinatePolynomial K (constantDepth r n)),
    Irreducible F → ∃ v : WittCoordIdx (constantDepth r n),
      v.1.2 = 0 ∧ wittDerivative p K (single v 1) F ≠ 0

-- Project 11 · P.M55106 · lines 22–36 · adapted
-- The original two dependencies are exposed until their translations land.
theorem nonzero_level_zero_derivative_of_laws
    (tri : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
      (r n : ℕ), FirstDerivativeTriangular p K (constantDepth r n))
    (shift : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
      (r n : ℕ), FirstDerivativePrimeShift p K (constantDepth r n)) :
    NonzeroLevelZeroDerivative := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : WittCoordIdx (constantDepth r n), wittDerivative p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < constantDepth r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : wittDerivative p K (single (⟨(l, 0), h0⟩ : WittCoordIdx (constantDepth r n)) 1) F = 0 := h _ rfl
    rw [← first_derivative_level_power (shift p K r n) l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  obtain ⟨v, hv⟩ := irreducible_has_nonzero_partial (p := p) F hF
  exact hv (partial_zero_of_first_derivatives_zero (tri p K r n) (fun u _ => hD u) v rfl)

-- Conditional input 17 with only the prime-shift identity remaining.
theorem nonzero_level_zero_derivative_of_shift
    (shift : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
      (r n : ℕ), FirstDerivativePrimeShift p K (constantDepth r n)) :
    NonzeroLevelZeroDerivative :=
  nonzero_level_zero_derivative_of_laws
    (fun p _ K _ _ _ r n => first_derivative_triangular (p := p) (K := K) (dep := constantDepth r n)) shift

end RationalAbcReading.Elimination
