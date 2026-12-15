import RationalAbc.Elimination.SubspaceReduction
import Mathlib.RingTheory.MvPolynomial.Noetherian
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Reducing powers of a polynomial ideal

Project 11, P.M55705. Original mathematics: Alpöge–Anonymous–Claude.
Homogenize a finite generating subspace in an auxiliary polynomial variable.
Subspace reduction bounds the number of generators by card σ + 1.
Extract the top-degree coefficient of the resulting relation and iterate
the power containment. No original proof imports.
-/

open MvPolynomial Finsupp
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 78–81
def IdealPowerGeneratorBound : Prop :=
  ∀ (σ K : Type) [Fintype σ] [Field K] [Infinite K] (J : Ideal (MvPolynomial σ K)),
    ∃ (g : Fin (Fintype.card σ + 1) → MvPolynomial σ K) (s : ℕ), (∀ i, g i ∈ J) ∧
      ∀ j, J ^ (s + j) ≤ Ideal.span (Set.range g) ^ j

-- Project 11 · P.M90124 · line 99
def IdealPowerReduction : Prop := PolynomialDependence → SubspaceReduction → IdealPowerGeneratorBound

section Graded

variable (K : Type) {O : Type} [Field K] [CommRing O] [Algebra K O]

-- Project 11 · P.M55705 · lines 11–12
private def monomialLinear (k : ℕ) : O →ₗ[K] Polynomial O :=
  (Polynomial.monomial k).restrictScalars K

-- Project 11 · P.M55705 · lines 14–15
private lemma monomialLinear_apply (k : ℕ) (u : O) :
    monomialLinear K k u = Polynomial.monomial k u := rfl

variable {K}

-- Project 11 · P.M55705 · lines 19–21
private lemma monomialLinear_mul (a b : ℕ) (x y : O) :
    monomialLinear K (a + b) (x * y) = monomialLinear K a x * monomialLinear K b y := by
  simp [monomialLinear_apply, Polynomial.monomial_mul_monomial]

-- Project 11 · P.M55705 · lines 23–33
private lemma map_submodule_mul (a b : ℕ) (P Q : Submodule K O) :
    (P * Q).map (monomialLinear K (a + b)) = P.map (monomialLinear K a) * Q.map (monomialLinear K b) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_comap, monomialLinear_mul]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← monomialLinear_mul]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hx hy)

-- Project 11 · P.M55705 · lines 35–42
private lemma map_submodule_pow (U : Submodule K O) (k : ℕ) :
    U.map (monomialLinear K 1) ^ k = (U ^ k).map (monomialLinear K k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_eq_span, Submodule.one_eq_span, Submodule.map_span,
      Set.image_singleton]
    simp [monomialLinear_apply]
  | succ k ih => rw [pow_succ, pow_succ, ih, map_submodule_mul]

-- Project 11 · P.M55705 · lines 44–54
private lemma lower_powers_coeff_zero (U : Submodule K O) (s : ℕ) {z : Polynomial O}
    (hz : z ∈ ⨆ j ≤ s, U.map (monomialLinear K 1) ^ j) : z.coeff (s + 1) = 0 := by
  have hle : (⨆ j ≤ s, U.map (monomialLinear K 1) ^ j) ≤
      LinearMap.ker ((Polynomial.lcoeff O (s + 1)).restrictScalars K) := by
    refine iSup₂_le fun j hj => ?_
    rw [map_submodule_pow, Submodule.map_le_iff_le_comap]
    intro x _
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.restrictScalars_apply,
      Polynomial.lcoeff_apply, monomialLinear_apply, Polynomial.coeff_monomial]
    simp [show j ≠ s + 1 by omega]
  simpa using hle hz

end Graded

-- Project 11 · P.M55705 · lines 58–152
theorem reduce_ideal_powers : IdealPowerReduction := by
  intro hP hN σ K _ _ _ J
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
  let U : Submodule K (MvPolynomial σ K) := Submodule.span K (S : Set (MvPolynomial σ K))
  let V : Submodule K (Polynomial (MvPolynomial σ K)) := U.map (monomialLinear K 1)
  have hVfg : V.FG := (Submodule.fg_span S.finite_toSet).map _
  obtain ⟨V', s, hVle, hVrank, -, hVpower⟩ := hN K K (Polynomial (MvPolynomial σ K))
    (Polynomial (MvPolynomial σ K)) (Fintype.card σ + 1) V 0 (hP K σ) hVfg (by rw [Submodule.map_zero]; simp)
  simp only [Submodule.span_eq] at hVpower
  have hinj : Function.Injective (monomialLinear K 1 : MvPolynomial σ K → Polynomial (MvPolynomial σ K)) :=
    Polynomial.monomial_injective 1
  set U' := V'.comap (monomialLinear K 1)
  have hUmap : U'.map (monomialLinear K 1) = V' :=
    Submodule.map_comap_eq_of_le (hVle.trans (LinearMap.map_le_range (f := monomialLinear K 1)))
  have hUle : U' ≤ U := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hVle (Submodule.mem_comap.mp hx)
    rwa [← hinj hyx]
  have hrank : Module.finrank K U' ≤ Fintype.card σ + 1 := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U'), hUmap]
    exact hVrank
  have key : U ^ (s + 1) ≤ U' * U ^ s := by
    intro u hu
    have h1 : monomialLinear K (s + 1) u ∈ V ^ (s + 1) := by
      rw [map_submodule_pow]; exact Submodule.mem_map_of_mem hu
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hVpower h1)
    rw [← hUmap, map_submodule_pow, ← map_submodule_mul] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hcoeff_zero := lower_powers_coeff_zero U s hz
    have hc : w = u := by
      have := congrArg (fun q : Polynomial (MvPolynomial σ K) => q.coeff (s + 1)) hyz
      simpa [monomialLinear_apply, Polynomial.coeff_monomial, hcoeff_zero, add_comm 1 s] using this
    rw [← hc]
    exact hw
  have hUiterated : ∀ j, U ^ (s + j) ≤ U' ^ j * U ^ s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc U ^ (s + (j + 1)) = U ^ (s + j) * U := by rw [← add_assoc, pow_succ]
        _ ≤ U' ^ j * U ^ s * U := mul_le_mul' ih le_rfl
        _ = U' ^ j * U ^ (s + 1) := by rw [mul_assoc, pow_succ]
        _ ≤ U' ^ j * (U' * U ^ s) := mul_le_mul' le_rfl key
        _ = U' ^ (j + 1) * U ^ s := by rw [pow_succ, mul_assoc]
  have : FiniteDimensional K U := FiniteDimensional.span_finset K S
  have : FiniteDimensional K U' := Submodule.finiteDimensional_of_le hUle
  let b := Module.finBasis K U'
  let g : Fin (Fintype.card σ + 1) → MvPolynomial σ K := fun i =>
    if h : (i : ℕ) < Module.finrank K U' then (b ⟨i, h⟩ : MvPolynomial σ K) else 0
  have hg : ∀ i, g i ∈ U' := by
    intro i
    simp only [g]
    split_ifs
    · exact (b _).2
    · exact zero_mem _
  set I := Ideal.span (Set.range g)
  have hUprime_ideal : U' ≤ I.restrictScalars K := by
    intro x hx
    have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : MvPolynomial σ K) := by
      have := congrArg U'.subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      simpa using this.symm
    rw [hx']
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Ideal.subset_span ⟨⟨i, lt_of_lt_of_le i.2 hrank⟩, ?_⟩
    simp [g, i.2]
  have hUprime_powers : ∀ j, U' ^ j ≤ (I ^ j).restrictScalars K := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (ih hx) (hUprime_ideal hy)
  have hUideal : U ≤ J.restrictScalars K :=
    Submodule.span_le.mpr fun x hx => hS ▸ Ideal.subset_span hx
  have hJspan : J ≤ Ideal.span (↑U : Set (MvPolynomial σ K)) := by
    rw [← hS]
    exact Ideal.span_mono (Submodule.subset_span : (S : Set (MvPolynomial σ K)) ⊆ U)
  have hJpowers : ∀ n, J ^ n ≤ Ideal.span (↑(U ^ n) : Set (MvPolynomial σ K)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Submodule.one_le.mp le_rfl)
    | succ n ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih hJspan).trans ?_
      rw [Ideal.span_mul_span, pow_succ]
      exact Ideal.span_mono (Submodule.mul_subset_mul _ _)
  refine ⟨g, s, fun i => hUideal (hUle (hg i)), fun j => (hJpowers (s + j)).trans (Ideal.span_le.mpr ?_)⟩
  intro x hx
  have hfin : U' ^ j * U ^ s ≤ (I ^ j).restrictScalars K :=
    Submodule.mul_le.mpr fun y hy z _ => Ideal.mul_mem_right z _ (hUprime_powers j hy)
  exact hfin (hUiterated j hx)

end RationalAbcReading.Elimination
