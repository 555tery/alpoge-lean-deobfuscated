import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.LinearCombination
import EffectiveRoth.Basic

/-!
# Resultants and weighted homogeneity for binary forms

Reading edition of project 11, P.M30137.

Viewed through `MvPolynomial.finSuccEquiv`, a homogeneous binary form of degree
`d` becomes a univariate polynomial whose `k`-th coefficient has degree `d - k`
in the remaining variable. The same holds with shift `d - 1` for its formal
derivative, making every entry of the Sylvester matrix weighted homogeneous of
matching row/column weight and forcing the resultant to be supported on a
single monomial.

The second half establishes that over a UFD `B`, two polynomials with no common
prime factor of positive degree have nonzero resultant, and that a squarefree
polynomial over a characteristic-zero domain shares no such prime factor with
its derivative.
-/

noncomputable section

namespace EffectiveRothReading

open Polynomial

section Homogeneity

-- Project 11 · P.M30137 · lines 11–24
private theorem cons_apply_one (k : ℕ) (m : Fin 1 →₀ ℕ) : Finsupp.cons k m 1 = m 0 :=
  Finsupp.cons_succ 0 k m

private theorem weight_one_fin_two (μ : Fin 2 →₀ ℕ) :
    Finsupp.weight (1 : Fin 2 → ℕ) μ = μ 0 + μ 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem weight_one_cons (k : ℕ) (m : Fin 1 →₀ ℕ) :
    Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = k + m 0 := by
  rw [weight_one_fin_two, Finsupp.cons_zero, cons_apply_one]

private theorem int_weight_one_fin_one (m : Fin 1 →₀ ℕ) :
    Finsupp.weight (fun _ : Fin 1 => (1 : ℤ)) m = (m 0 : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

-- Project 11 · P.M30137 · lines 26–35
theorem finSuccEquiv_coeff_weightedHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {F : MvPolynomial (Fin 2) R} (hF : F.IsHomogeneous d) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv R 1 F).coeff k).IsWeightedHomogeneous
      (fun _ : Fin 1 => (1 : ℤ)) ((d : ℤ) - k) := by
  intro m hm
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [weight_one_cons] at h
  rw [int_weight_one_fin_one]
  omega

-- Project 11 · P.M30137 · lines 37–45
theorem finSuccEquiv_coeff_eq_zero_of_lt {R : Type*} [CommRing R] {d : ℕ}
    {F : MvPolynomial (Fin 2) R} (hF : F.IsHomogeneous d) {k : ℕ} (hk : d < k) :
    (MvPolynomial.finSuccEquiv R 1 F).coeff k = 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hne
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [weight_one_cons] at h
  omega

-- Project 11 · P.M30137 · lines 47–61
theorem finSuccEquiv_top_coeff {R : Type*} [CommRing R] {d : ℕ}
    {F : MvPolynomial (Fin 2) R} (hF : F.IsHomogeneous d) :
    (MvPolynomial.finSuccEquiv R 1 F).coeff d =
      MvPolynomial.C (F.coeff (Finsupp.cons d 0)) := by
  ext m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; rfl
  · by_contra hm
    have hw : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons d m) = d := hF hm
    rw [weight_one_cons] at hw
    apply h
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega

-- Project 11 · P.M30137 · lines 63–83
theorem evalForm_one_zero_eq_top_coeff {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) :
    evalForm F 1 0 = F.coeff (Finsupp.cons d 0) := by
  have h0 : Finsupp.cons d (0 : Fin 1 →₀ ℕ) 0 = d := Finsupp.cons_zero d 0
  have h1 : Finsupp.cons d (0 : Fin 1 →₀ ℕ) 1 = 0 := cons_apply_one d 0
  unfold evalForm
  rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.cons d 0)]
  · simp [Fin.prod_univ_two, h0, h1]
  · intro μ hμ hne
    have hw : μ 0 + μ 1 = d := by
      have h := hF (MvPolynomial.mem_support_iff.mp hμ)
      rwa [weight_one_fin_two] at h
    have hμ1 : μ 1 ≠ 0 := by
      intro hμ1
      apply hne
      refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [h0]; omega
      · rw [h1]; exact hμ1
    simp [Fin.prod_univ_two, hμ1]
  · intro h
    rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h]

-- Project 11 · P.M30137 · lines 85–105
theorem exists_unique_coeff_eval_one {R : Type*} [CommRing R] (q : MvPolynomial (Fin 1) R)
    (W : ℤ) (hq : q.IsWeightedHomogeneous (fun _ => (1 : ℤ)) W) :
    ∃ m, MvPolynomial.eval (fun _ => (1 : R)) q = q.coeff m ∧
      ∀ m', q.coeff m' ≠ 0 → m' = m := by
  have huniq : ∀ m m', q.coeff m ≠ 0 → q.coeff m' ≠ 0 → m' = m := by
    intro m m' h h'
    have e1 := hq h
    have e2 := hq h'
    rw [int_weight_one_fin_one] at e1 e2
    have h0 : m' 0 = m 0 := by omega
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    exact h0
  by_cases hq0 : q = 0
  · exact ⟨0, by simp [hq0], fun m' h => by simp [hq0] at h⟩
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hq0
  refine ⟨m, ?_, fun m' h' => huniq m m' hm h'⟩
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  refine Finset.sum_eq_single m (fun m' hm' hne => ?_) (fun hm' => ?_)
  · exact absurd (huniq m m' hm (MvPolynomial.mem_support_iff.mp hm')) hne
  · exact absurd (MvPolynomial.mem_support_iff.mpr hm) hm'

-- Project 11 · P.M30137 · lines 107–119
theorem derivative_coeff_weightedHomogeneous {R : Type*} [CommRing R] {D : ℤ}
    {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k))
    (k : ℕ) :
    ((derivative P).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - 1 - k) := by
  have e : (derivative P).coeff k = (k + 1) • P.coeff (k + 1) := by
    rw [coeff_derivative, nsmul_eq_mul]; push_cast; ring
  have h := hP (k + 1)
  have hw : D - ((k + 1 : ℕ) : ℤ) = D - 1 - k := by push_cast; ring
  rw [hw] at h
  have hm : P.coeff (k + 1) ∈
      MvPolynomial.weightedHomogeneousSubmodule R (fun _ : Fin 1 => (1 : ℤ)) (D - 1 - k) := h
  rw [e]
  exact nsmul_mem hm (k + 1)

-- Project 11 · P.M30137 · lines 121–143
theorem sylvester_entry_weightedHomogeneous {R : Type*} [CommRing R] {D₁ D₂ : ℤ}
    {f g : (MvPolynomial (Fin 1) R)[X]} (m n : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D₁ - k))
    (hg : ∀ k : ℕ, (g.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D₂ - k))
    (i j : Fin (m + n)) :
    (sylvester f g m n i j).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      (Fin.addCases (fun j : Fin m => D₂ + ((j : ℕ) : ℤ))
        (fun j : Fin n => D₁ + ((j : ℕ) : ℤ)) j - ((i : ℕ) : ℤ)) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs with h
    · have h1 : (j : ℕ) ≤ i := h.1
      convert hg ((i : ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs with h
    · have h1 : (j : ℕ) ≤ i := h.1
      convert hf ((i : ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

-- Project 11 · P.M30137 · lines 145–166
theorem det_weightedHomogeneous_of_entries {R σ : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (w : σ → ℤ) (c : Fin n → ℤ)
    (h : ∀ i j, (M i j).IsWeightedHomogeneous w (c j - ((i : ℕ) : ℤ))) :
    M.det.IsWeightedHomogeneous w (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
  have hmem : ∀ τ : Equiv.Perm (Fin n), (∏ i, M (τ i) i).IsWeightedHomogeneous w
      (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    intro τ
    have hp := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => M (τ i) i)
      (fun i => c i - ((τ i : ℕ) : ℤ)) (fun i _ => h (τ i) i)
    have hs : ∑ i : Fin n, (c i - ((τ i : ℕ) : ℤ)) =
        ∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      exact Equiv.sum_comp τ (fun i : Fin n => ((i : ℕ) : ℤ))
    rw [hs] at hp
    exact hp
  rw [Matrix.det_apply]
  have hsum : (∑ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ • ∏ i, M (τ i) i) ∈
      MvPolynomial.weightedHomogeneousSubmodule R w
        (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (hmem τ) _
  exact hsum

end Homogeneity

section ResultantNonvanishing

-- Project 11 · P.M30137 · lines 168–178
theorem natDegree_derivative_eq_sub_one {B : Type*} [CommRing B] [IsDomain B] [CharZero B]
    (f : B[X]) : (derivative f).natDegree = f.natDegree - 1 := by
  refine le_antisymm (natDegree_derivative_le f) ?_
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hf : f ≠ 0 := by rintro rfl; simp at hpos
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hpos]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hf) ?_
  exact Nat.cast_add_one_ne_zero _

-- Project 11 · P.M30137 · lines 180–212
private theorem natDegree_le_of_mul_eq_no_common_prime {B : Type*} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] (f : B[X]) :
    ∀ g A C' : B[X], g * A = f * C' → A ≠ 0 → f ≠ 0 →
      (∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) →
      f.natDegree ≤ A.natDegree := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro g A C' _ _ hf; exact absurd rfl hf
  | h₂ u hu =>
    intro g A C' _ _ _ _
    rw [natDegree_eq_zero_of_isUnit hu]
    exact Nat.zero_le _
  | h₃ a q ha hq ih =>
    intro g A C' hgA hA hf hpr
    have hq0 : q ≠ 0 := hq.ne_zero
    have hdvd : q ∣ g * A := ⟨a * C', by rw [hgA]; ring⟩
    rcases hq.dvd_or_dvd hdvd with ⟨g1, rfl⟩ | ⟨A1, rfl⟩
    · rcases Nat.eq_zero_or_pos q.natDegree with hqdeg | hqdeg
      · have e : g1 * A = a * C' := by
          apply mul_left_cancel₀ hq0
          calc q * (g1 * A) = q * g1 * A := by ring
            _ = q * a * C' := hgA
            _ = q * (a * C') := by ring
        have := ih g1 A C' e hA ha (fun h hh h1 ha' hg =>
          hpr h hh h1 (dvd_mul_of_dvd_right ha' q) (dvd_mul_of_dvd_right hg q))
        rw [natDegree_mul hq0 ha, hqdeg, zero_add]
        exact this
      · exact (hpr q hq hqdeg (dvd_mul_right q a) (dvd_mul_right q g1)).elim
    · have hA1 : A1 ≠ 0 := by rintro rfl; simp at hA
      have e : g * A1 = a * C' := by
        apply mul_left_cancel₀ hq0
        calc q * (g * A1) = g * (q * A1) := by ring
          _ = q * a * C' := hgA
          _ = q * (a * C') := by ring
      have := ih g A1 C' e hA1 ha
        (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q) hg)
      rw [natDegree_mul hq0 ha, natDegree_mul hq0 hA1]
      omega

-- Project 11 · P.M30137 · lines 214–232
theorem not_prime_dvd_derivative_of_squarefree {B : Type*} [CommRing B] [IsDomain B] [CharZero B]
    (f : B[X]) (hf : Squarefree f) (h : B[X]) (hh : Prime h) (h1 : 0 < h.natDegree)
    (hdivF : h ∣ f) (hdivDeriv : h ∣ derivative f) : False := by
  obtain ⟨q, rfl⟩ := hdivF
  rw [derivative_mul] at hdivDeriv
  have h2 : h ∣ derivative h * q := (dvd_add_left (dvd_mul_right h (derivative q))).mp hdivDeriv
  rcases hh.dvd_or_dvd h2 with h3 | h3
  · have hdh0 : derivative h ≠ 0 := by
      intro h0
      have hc := congrArg (fun t => t.coeff (h.natDegree - 1)) h0
      simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel h1] at hc
      rcases mul_eq_zero.mp hc with hc | hc
      · exact hh.ne_zero (leadingCoeff_eq_zero.mp hc)
      · exact Nat.cast_add_one_ne_zero _ hc
    have := natDegree_le_of_dvd h3 hdh0
    rw [natDegree_derivative_eq_sub_one] at this
    omega
  · obtain ⟨s, rfl⟩ := h3
    exact hh.not_isUnit (hf h ⟨s, by ring⟩)

-- Project 11 · P.M30137 · lines 234–291
theorem resultant_ne_zero_of_no_common_prime {B : Type*} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] {f g : B[X]} (hf : f ≠ 0)
    (hfg : ∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) :
    resultant f g ≠ 0 := by
  classical
  intro h0
  set K := FractionRing B
  set ι := algebraMap B K
  have inj : Function.Injective ι := IsFractionRing.injective B K
  have e1 : (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  have e2 : (g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have h1 : resultant (f.map ι) (g.map ι) = 0 := by
    have := congrArg ι h0
    rw [map_zero, ← resultant_map_map, ← e1, ← e2] at this
    exact this
  rw [resultant_eq_zero_iff, ← isRelPrime_iff_isCoprime] at h1
  obtain ⟨-, h1⟩ := h1
  simp only [IsRelPrime, not_forall] at h1
  obtain ⟨d, ⟨a', ha'⟩, ⟨b', hb'⟩, hdu⟩ := h1
  have hfK : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
  have hd0 : d ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have ha0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have hdpos : 0 < d.natDegree := by
    by_contra hc
    apply hdu
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0)]
    apply isUnit_C.mpr
    apply Ne.isUnit
    intro hc0
    apply hd0
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0), hc0, map_zero]
  have hlt : a'.natDegree < f.natDegree := by
    rw [← e1, ha', natDegree_mul hd0 ha0]; omega
  have hrel : g.map ι * a' = f.map ι * b' := by rw [ha', hb']; ring
  obtain ⟨c1, hc1, haNorm⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) a'
  obtain ⟨c2, hc2, hbNorm⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) b'
  set a0 := IsLocalization.integerNormalization (nonZeroDivisors B) a'
  set b0 := IsLocalization.integerNormalization (nonZeroDivisors B) b'
  have hc10 : c1 ≠ 0 := nonZeroDivisors.ne_zero hc1
  have hc20 : c2 ≠ 0 := nonZeroDivisors.ne_zero hc2
  have ea' : map ι a0 = C (ι c1) * a' := by
    rw [haNorm, Algebra.smul_def, Polynomial.algebraMap_apply]
  have eb' : map ι b0 = C (ι c2) * b' := by
    rw [hbNorm, Algebra.smul_def, Polynomial.algebraMap_apply]
  have key : g * (C c2 * a0) = f * (C c1 * b0) := by
    apply map_injective ι inj
    simp only [Polynomial.map_mul, map_C, ea', eb']
    linear_combination (C (ι c1) * C (ι c2)) * hrel
  have hιc1 : ι c1 ≠ 0 := fun h => hc10 (inj (h.trans (map_zero ι).symm))
  have ha0ne : a0 ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at ea'
    exact mul_ne_zero (C_ne_zero.mpr hιc1) ha0 ea'.symm
  have hα : C c2 * a0 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc20) ha0ne
  have hle := natDegree_le_of_mul_eq_no_common_prime f g (C c2 * a0) (C c1 * b0) key hα hf hfg
  rw [natDegree_C_mul hc20, ← natDegree_map_eq_of_injective inj a0, ea',
    natDegree_C_mul hιc1] at hle
  omega

end ResultantNonvanishing

end EffectiveRothReading
