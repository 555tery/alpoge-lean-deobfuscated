/- Reading edition
Uses polynomial multiplication tables, derivative formulas and a linear system height
estimate to bound existing expansions of functions and their alternating derivative
products.
-/

module
public import P.Consequences.B.BoundedDifferentialBasisExpansions
import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.DifferentialBasisExpansions
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds

section ForGenericSequence
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

structure DifferentialBasisData2 (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
    (M n c : ℕ) (A : ℝ) where
  x : K
  b : Fin M → K
  T : Fin M → Fin M → Fin M → F[X]
  δ : Derivation F K K
  ε : F
  Q : F[X]
  e : Option (Fin M) → Fin M → F[X]
  indep : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0
  mul_eq : ∀ l l', b l * b l' = ∑ a, aeval x (T l l' a) * b a
  deriv_eq2 : δ x = algebraMap F K ε
  ε_eq : ε = 1 ∨ ε = -1
  frobeniusScale_ne_zero : Q ≠ 0
  evalExpand : ∀ i, aeval x Q * i.elim 1 (fun l => δ (b l)) = ∑ a, aeval x (e i a) * b a
  hTableBound2 : ∀ l l' a, PolynomialBound2 n (c * A) (T l l' a)
  hQBound28 : PolynomialBound2 n (c * A) Q
  hEntryBound10 : ∀ i a, PolynomialBound2 n (c * A) (e i a)

def DifferentialBasisData2.v {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A) (i : Option (Fin M)) : K :=
  i.elim 1 fun l => 𝓒.δ (𝓒.b l)

def expansionDegreeBound (M n c : ℕ) : ℕ := (M + n + c + 2) ^ 20


theorem PolynomialBound2.scaled_bound_mono {p : F[X]} {d d' β K K' k k' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : PolynomialBound2 d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (hK : K ≤ K') (hk : k ≤ k')
    (hβ : 1 ≤ β) : PolynomialBound2 d' (((K' * β ^ k' : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast Nat.mul_le_mul hK (Nat.pow_le_pow_right hβ hk)

theorem PolynomialBound2.scaled_bound_mul {p p' : F[X]} {n β j j' K K' k : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hn : n ≤ β) (hβ : 1 ≤ β) (hp : PolynomialBound2 (j * n) (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : PolynomialBound2 (j' * n) (((K' * β ^ k : ℕ) : ℝ) * A) p') :
    PolynomialBound2 ((j + j') * n) ((((j + j' + 1) * (K + K' + 1) * β ^ (k + 1) : ℕ) : ℝ) * A)
      (p * p') := by
  refine (polynomial_bound_mul4 hA hp hp').mono (by rw [add_mul])
    (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hBetaLower5 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h1 : j * n + j' * n + 1 ≤ (j + j' + 1) * β := by nlinarith
  have h2 : K * β ^ k + K' * β ^ k + 1 ≤ (K + K' + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem PolynomialBound2.scaled_bound_finset_sum {ι : Type} (s : Finset ι) (p : ι → F[X]) {d β K k : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hs : s.card ≤ β) (hβ : 1 ≤ β)
    (hp : ∀ i ∈ s, PolynomialBound2 d (((K * β ^ k : ℕ) : ℝ) * A) (p i)) :
    PolynomialBound2 d ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine (polynomial_bound_sum2 s p hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hBetaLower5 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul hs h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem PolynomialBound2.scaled_bound_derivative {p : F[X]} {n β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hn : n ≤ β)
    (hβ : 1 ≤ β) (hp : PolynomialBound2 (1 * n) (((K * β ^ k : ℕ) : ℝ) * A) p) :
    PolynomialBound2 (1 * n) ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (derivative p) := by
  refine (polynomial_bound_derivative hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hBetaLower5 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h1 : 1 * n ≤ β := by omega
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem PolynomialBound2.scaled_bound_sub {p p' : F[X]} {d β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hβ : 1 ≤ β)
    (hp : PolynomialBound2 d (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : PolynomialBound2 d (((K * β ^ k : ℕ) : ℝ) * A) p') :
    PolynomialBound2 d ((((2 * K + 2) * β ^ k : ℕ) : ℝ) * A) (p - p') := by
  refine (polynomial_bound_sub2 hA hp hp').mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hBetaLower5 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have : 2 * (K * β ^ k + 1) ≤ (2 * K + 2) * β ^ k := by nlinarith
  exact_mod_cast this

theorem PolynomialBound2.enlarge_degree_and_power_bound {p : F[X]} {d d' β K k e : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : PolynomialBound2 d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (hke : k ≤ e)
    (hK : K ≤ 3 ^ (e - k)) (hβ : 3 ≤ β) : PolynomialBound2 d' (((β ^ e : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h1 : K ≤ β ^ (e - k) := hK.trans (Nat.pow_le_pow_left hβ _)
  have h2 : K * β ^ k ≤ β ^ (e - k) * β ^ k := Nat.mul_le_mul_right _ h1
  rw [← pow_add, Nat.sub_add_cancel hke] at h2
  exact_mod_cast h2

theorem PolynomialBound2.bound_mul_sign {p : F[X]} {d : ℕ} {h : ℝ} {ε : F} (hε : ε = 1 ∨ ε = -1)
    (hp : PolynomialBound2 d h p) : PolynomialBound2 d h (C ε * p) := by
  rcases hε with rfl | rfl
  · simpa using hp
  · simpa using polynomial_bound_neg hp

theorem BoundedBasisExpansion.mono {x : K} {M : ℕ} {b : Fin M → K} {n n' : ℕ} {h h' : ℝ} {ι : Type}
    [Fintype ι] {v : ι → K} {f : K} (hs : BoundedBasisExpansion F x b n h v f) (hn : n ≤ n') (hh : h ≤ h') :
    BoundedBasisExpansion F x b n' h' v f := by
  obtain ⟨c, hc, rfl⟩ := hs
  exact ⟨c, fun l i => ⟨(hc l i).1.trans hn, fun j => ((hc l i).2 j).trans hh⟩, rfl⟩

def DifferentialBasisData2.basisProductCoords {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A) (i : Option (Fin M))
    (l a : Fin M) : F[X] := ∑ a', 𝓒.e i a' * 𝓒.T l a' a

theorem DifferentialBasisData2.denom_mul_basis_mul_v {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (i : Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = ∑ a, aeval 𝓒.x (𝓒.basisProductCoords i l a) * 𝓒.b a := by
  have he : aeval 𝓒.x 𝓒.Q * 𝓒.v i = ∑ a, aeval 𝓒.x (𝓒.e i a) * 𝓒.b a := 𝓒.evalExpand i
  calc aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = 𝓒.b l * (aeval 𝓒.x 𝓒.Q * 𝓒.v i) := by ring
    _ = ∑ a', aeval 𝓒.x (𝓒.e i a') * (𝓒.b l * 𝓒.b a') := by
        rw [he, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a', ∑ a, aeval 𝓒.x (𝓒.e i a') * aeval 𝓒.x (𝓒.T l a' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, aeval 𝓒.x (𝓒.basisProductCoords i l a) * 𝓒.b a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [DifferentialBasisData2.basisProductCoords, map_sum, map_mul, Finset.sum_mul]

def DifferentialBasisData2.exists_power_series_correction {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A) (P : Fin M → F[X])
    (i : Option (Fin M)) (a : Fin M) : F[X] := ∑ a₁, P a₁ * 𝓒.basisProductCoords i a₁ a

theorem DifferentialBasisData2.step_eq_ceil_mul {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (P : Fin M → F[X]) (i : Option (Fin M)) :
    aeval 𝓒.x 𝓒.Q * ((∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.exists_power_series_correction P i a) * 𝓒.b a := by
  calc _ = ∑ a₁, aeval 𝓒.x (P a₁) * (aeval 𝓒.x 𝓒.Q * (𝓒.b a₁ * 𝓒.v i)) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a₁, ∑ a, aeval 𝓒.x (P a₁) * aeval 𝓒.x (𝓒.basisProductCoords i a₁ a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [𝓒.denom_mul_basis_mul_v, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [DifferentialBasisData2.exists_power_series_correction, map_sum, map_mul, Finset.sum_mul]

def DifferentialBasisData2.tripleProductCoords {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) : Fin M → F[X] :=
  𝓒.exists_power_series_correction (𝓒.exists_power_series_correction (𝓒.basisProductCoords i.1 l) i.2.1) i.2.2

theorem DifferentialBasisData2.denom_cube_mul_basis_mul_triple {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (𝓒.b l * tripleProduct 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.tripleProductCoords i l a) * 𝓒.b a := by
  rw [DifferentialBasisData2.tripleProductCoords, ← 𝓒.step_eq_ceil_mul, ← 𝓒.step_eq_ceil_mul, ← 𝓒.denom_mul_basis_mul_v]
  simp only [tripleProduct, map_mul]; ring

def DifferentialBasisData2.derivativeNumerator2 {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (P : Fin M → F[X]) (a : Fin M) : F[X] :=
  C 𝓒.ε * (𝓒.Q * derivative (P a) - derivative 𝓒.Q * P a) + ∑ l, P l * 𝓒.e (some l) a

theorem DifferentialBasisData2.denom_sq_mul_derivative {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (σ : K) (P : Fin M → F[X]) (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q) * 𝓒.δ σ = ∑ a, aeval 𝓒.x (𝓒.derivativeNumerator2 P a) * 𝓒.b a := by
  have hd : ∀ p : F[X], 𝓒.δ (aeval 𝓒.x p) = aeval 𝓒.x (derivative p) * algebraMap F K 𝓒.ε := by
    intro p; rw [Derivation.map_aeval, 𝓒.deriv_eq2, smul_eq_mul]
  have he : ∀ l, aeval 𝓒.x 𝓒.Q * 𝓒.δ (𝓒.b l) = ∑ a, aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a :=
    fun l => 𝓒.evalExpand (some l)
  have h1 := congrArg 𝓒.δ hσ
  simp only [Derivation.leibniz, map_sum, smul_eq_mul, hd] at h1
  have hs1 : ∑ a, (aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) +
      𝓒.b a * (aeval 𝓒.x (derivative (P a)) * algebraMap F K 𝓒.ε)) =
      (∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a)) +
        (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) * algebraMap F K 𝓒.ε := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs1] at h1
  have hl : ∀ l, aeval 𝓒.x 𝓒.Q * (aeval 𝓒.x (P l) * 𝓒.δ (𝓒.b l)) =
      ∑ a, aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a := by
    intro l
    rw [mul_left_comm, he l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ a, aeval 𝓒.x (𝓒.derivativeNumerator2 P a) * 𝓒.b a =
      algebraMap F K 𝓒.ε * aeval 𝓒.x 𝓒.Q * (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) -
        algebraMap F K 𝓒.ε * aeval 𝓒.x (derivative 𝓒.Q) * (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) +
        aeval 𝓒.x 𝓒.Q * ∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) := by
    rw [Finset.mul_sum (a := aeval 𝓒.x 𝓒.Q), Finset.sum_congr rfl fun l _ => hl l,
      Finset.sum_comm (f := fun l a => aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [DifferentialBasisData2.derivativeNumerator2, map_add, map_mul, map_sub, map_sum, aeval_C]
    rw [add_mul, Finset.sum_mul]
    ring
  rw [hR, map_mul]
  linear_combination aeval 𝓒.x 𝓒.Q * h1 -
    (aeval 𝓒.x (derivative 𝓒.Q) * algebraMap F K 𝓒.ε) * hσ

def DifferentialBasisData2.productCoeffs {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  ∑ l, ∑ l', P l * P' l' * 𝓒.T l l' a

theorem DifferentialBasisData2.basis_sum_mul_basis_sum {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (P P' : Fin M → F[X]) :
    (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * (∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) =
      ∑ a, aeval 𝓒.x (𝓒.productCoeffs P P' a) * 𝓒.b a := by
  calc _ = ∑ l, ∑ l', aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * (𝓒.b l * 𝓒.b l') := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ l', ∑ a,
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ a, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ l, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_comm
    _ = _ := by simp only [DifferentialBasisData2.productCoeffs, map_sum, map_mul, Finset.sum_mul]

def DifferentialBasisData2.wronskianNumerator {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  𝓒.productCoeffs P (𝓒.derivativeNumerator2 P') a - 𝓒.productCoeffs P' (𝓒.derivativeNumerator2 P) a

theorem DifferentialBasisData2.denom_cube_mul_wronskian {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (σ σ' : K) (P P' : Fin M → F[X])
    (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a)
    (hσ' : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) =
      ∑ a, aeval 𝓒.x (𝓒.wronskianNumerator P P' a) * 𝓒.b a := by
  have e1 := 𝓒.basis_sum_mul_basis_sum P (𝓒.derivativeNumerator2 P')
  have e2 := 𝓒.basis_sum_mul_basis_sum P' (𝓒.derivativeNumerator2 P)
  rw [← hσ, ← 𝓒.denom_sq_mul_derivative σ' P' hσ'] at e1
  rw [← hσ', ← 𝓒.denom_sq_mul_derivative σ P hσ] at e2
  simp only [DifferentialBasisData2.wronskianNumerator, map_sub, sub_mul, Finset.sum_sub_distrib, ← e1, ← e2,
    map_mul]
  ring

theorem PolynomialBound2.scaled_bound_of_base_bound {p : F[X]} {n c β : ℕ} {A : ℝ} (hA : 1 ≤ A) (hc : c ≤ β)
    (hp : PolynomialBound2 n (c * A) p) : PolynomialBound2 (1 * n) (((1 * β ^ 1 : ℕ) : ℝ) * A) p :=
  hp.mono (by omega) (mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa using hc))
    (by linarith))

theorem DifferentialBasisData2.basis_mul_v_coeff_bound {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A) (hA : 1 ≤ A)
    (i : Option (Fin M)) (l a : Fin M) :
    PolynomialBound2 (2 * n) (((10 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.basisProductCoords i l a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have h := PolynomialBound2.scaled_bound_finset_sum (β := M + n + c + 2) Finset.univ
    (fun a' => 𝓒.e i a' * 𝓒.T l a' a) hA (by simp; omega) hβ
    (fun a' _ => PolynomialBound2.scaled_bound_mul hA (by omega) hβ ((𝓒.hEntryBound10 i a').scaled_bound_of_base_bound hA (by omega))
      ((𝓒.hTableBound2 l a' a).scaled_bound_of_base_bound hA (by omega)))
  exact h.scaled_bound_mono hA (by omega) (by norm_num) (by norm_num) hβ

theorem DifferentialBasisData2.expansion_mul_v_coeff_bound {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A) (hA : 1 ≤ A)
    {P : Fin M → F[X]} {j K k : ℕ} (hk : 3 ≤ k)
    (hP : ∀ a, PolynomialBound2 (j * n) (((K * (M + n + c + 2) ^ k : ℕ) : ℝ) * A) (P a))
    (i : Option (Fin M)) (a : Fin M) :
    PolynomialBound2 ((j + 2) * n)
      (((((j + 2 + 1) * (K + 10 + 1) + 1) * (M + n + c + 2) ^ (k + 1 + 1) : ℕ) : ℝ) * A)
      (𝓒.exists_power_series_correction P i a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  exact PolynomialBound2.scaled_bound_finset_sum (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
    (fun a₁ _ => PolynomialBound2.scaled_bound_mul hA (by omega) hβ (hP a₁)
      ((𝓒.basis_mul_v_coeff_bound hA i a₁ a).scaled_bound_mono hA le_rfl le_rfl hk hβ))

theorem DifferentialBasisData2.derivative_numerator_bound {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (hA : 1 ≤ A) {P : Fin M → F[X]} (hP : ∀ a, PolynomialBound2 n (c * A) (P a)) (a : Fin M) :
    PolynomialBound2 (2 * n) (((54 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.derivativeNumerator2 P a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hP1 := fun a => (hP a).scaled_bound_of_base_bound hA hc
  have hPowLe14 := 𝓒.hQBound28.scaled_bound_of_base_bound hA hc
  have IsGoodPlace2 := hPowLe14.scaled_bound_mono hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have BinaryPolynomial2 := (hP1 a).scaled_bound_mono hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have hCofWeight := ((hP1 a).scaled_bound_derivative hA hn hβ).scaled_bound_mono hA le_rfl (le_refl 2) (le_refl 2) hβ
  have totalCost := (hPowLe14.scaled_bound_derivative hA hn hβ).scaled_bound_mono hA le_rfl (le_refl 2) (le_refl 2) hβ
  have m1 := (PolynomialBound2.scaled_bound_mul hA hn hβ IsGoodPlace2 hCofWeight).scaled_bound_mono hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have rho_inv_mul_rho := (PolynomialBound2.scaled_bound_mul hA hn hβ totalCost BinaryPolynomial2).scaled_bound_mono hA (d' :=
      2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have A1 := PolynomialBound2.bound_mul_sign 𝓒.ε_eq (PolynomialBound2.scaled_bound_sub hA hβ m1 rho_inv_mul_rho)
  have A2 := (PolynomialBound2.scaled_bound_finset_sum (β := M + n + c + 2) Finset.univ
    (fun l => P l * 𝓒.e (some l) a) hA (by simp; omega) hβ
    (fun l _ => PolynomialBound2.scaled_bound_mul hA hn hβ (hP1 l)
      ((𝓒.hEntryBound10 (some l) a).scaled_bound_of_base_bound hA hc))).scaled_bound_mono hA (d' := 2 * n) (K' := 12 * 2 + 2)
        (k' := 3) (by omega) (by norm_num) (by norm_num) hβ
  have h := PolynomialBound2.scaled_bound_sub hA hβ A1 (polynomial_bound_neg A2)
  simp only [DifferentialBasisData2.derivativeNumerator2]
  rw [← sub_neg_eq_add]
  exact h.scaled_bound_mono hA le_rfl (by norm_num) le_rfl hβ

theorem DifferentialBasisData2.wronskian_numerator_bound {M n c : ℕ} {A : ℝ} (𝓒 : DifferentialBasisData2 F K M n c A)
    (hA : 1 ≤ A) {P P' : Fin M → F[X]} (hP : ∀ a, PolynomialBound2 n (c * A) (P a))
    (hP' : ∀ a, PolynomialBound2 n (c * A) (P' a)) (a : Fin M) :
    PolynomialBound2 (4 * n) (((2266 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A) (𝓒.wronskianNumerator P P' a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hmul : ∀ {R R' : Fin M → F[X]}, (∀ a, PolynomialBound2 n (c * A) (R a)) →
      (∀ a, PolynomialBound2 n (c * A) (R' a)) →
      PolynomialBound2 (4 * n) (((1132 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A)
        (𝓒.productCoeffs R (𝓒.derivativeNumerator2 R') a) := by
    intro R R' hR hR'
    have h := PolynomialBound2.scaled_bound_finset_sum (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
      (fun l _ => PolynomialBound2.scaled_bound_finset_sum (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
        (fun l' _ => PolynomialBound2.scaled_bound_mul hA hn hβ
          ((PolynomialBound2.scaled_bound_mul hA hn hβ
            (((hR l).scaled_bound_of_base_bound hA hc).scaled_bound_mono hA le_rfl (le_refl 1) (show 1 ≤ 3 by norm_num) hβ)
            (𝓒.derivative_numerator_bound hA hR' l')).scaled_bound_mono hA (d' := 3 * n) (K' := 224) (k' := 4)
              (by omega) (by norm_num) (by norm_num) hβ)
          (((𝓒.hTableBound2 l l' a).scaled_bound_of_base_bound hA hc).scaled_bound_mono hA le_rfl (le_refl 1)
            (show 1 ≤ 4 by norm_num) hβ)))
    exact h.scaled_bound_mono hA (by omega) (by norm_num) (by norm_num) hβ
  exact (PolynomialBound2.scaled_bound_sub hA hβ (hmul hP hP') (hmul hP' hP)).scaled_bound_mono hA le_rfl (by norm_num)
    le_rfl hβ

theorem linear_system_height_bound_mono {S c' Z : ℕ} {A : ℝ} (hA : 1 ≤ A) (hS : S ≤ Z + 2) (hc : c' ≤ Z) :
    ((S ^ S : ℕ) : ℝ) * (1 + (c' : ℝ) * A) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + (Z : ℝ) * A) := by
  have h1 : S ^ S ≤ (Z + 2) ^ (Z + 2) :=
    (Nat.pow_le_pow_left hS S).trans (Nat.pow_le_pow_right (by omega) hS)
  have h2 : (c' : ℝ) * A ≤ (Z : ℝ) * A :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
  have h3 : (0 : ℝ) ≤ (c' : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity)

theorem single_factor_system_size_bounds {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (hThreeLe : 3 ≤ β) :
    2 * (2 * n) ≤ β ^ 20 ∧
      M * (3 * (2 * n) + 1) + M * (M + 1) * (2 * (2 * n) + 1) + 2 ≤ β ^ 20 + 2 ∧
      β ^ 6 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have hNumericalBound : 32 ≤ β ^ 17 := le_trans (by norm_num) (Nat.pow_le_pow_left hThreeLe 17)
  have hDataZ : 32 * β ^ 3 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 3) hNumericalBound
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 3 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 3 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (2 * n) + 1) ≤ β * (7 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * (M + 1) * (2 * (2 * n) + 1) ≤ β * β * (5 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hM) (by omega)
  have h3 : β * β * (5 * β) = 5 * β ^ 3 := by ring
  have h4 : β * (7 * β) = 7 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem triple_factor_system_size_bounds {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (hThreeLe : 3 ≤ β) :
    2 * (6 * n) ≤ β ^ 20 ∧
      M * (3 * (6 * n) + 1) + M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) + 2 ≤
        β ^ 20 + 2 ∧ β ^ 15 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have hPowLe2 : 32 ≤ β ^ 15 := le_trans (by norm_num) (Nat.pow_le_pow_left hThreeLe 15)
  have hDataZ : 32 * β ^ 5 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 5) hPowLe2
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 5 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 5 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (6 * n) + 1) ≤ β * (19 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) ≤
      β * (β * (β * β)) * (13 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hM (Nat.mul_le_mul hM hM)))
      (by omega)
  have h3 : β * (β * (β * β)) * (13 * β) = 13 * β ^ 5 := by ring
  have h4 : β * (19 * β) = 19 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem DifferentialBasisData2.bounded_expansion_of_exists (hS : LinearSystemSolutionHeightBound) {M n c : ℕ} {A : ℝ}
    (𝓒 : DifferentialBasisData2 F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ : K) (hSigma2 : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (hSigma2 a) * 𝓒.b a)
    (hAtomCount2 : ∀ a, PolynomialBound2 n (c * A) (hSigma2 a)) (hex : ∃ n' h', BoundedBasisExpansion F 𝓒.x 𝓒.b n' h' 𝓒.v σ) :
    BoundedBasisExpansion F 𝓒.x 𝓒.b (expansionDegreeBound M n c)
      ((((expansionDegreeBound M n c + 2) ^ (expansionDegreeBound M n c + 2) : ℕ) : ℝ) *
        (1 + expansionDegreeBound M n c * A)) 𝓒.v σ := by
  have hThreeLe : 3 ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have hgl := expression_bound_of_basis_expansions hS 𝓒.x 𝓒.b 𝓒.indep hM 𝓒.v none rfl σ 𝓒.Q 𝓒.frobeniusScale_ne_zero
      𝓒.basisProductCoords hSigma2 (2 * n)
    ((M + n + c + 2) ^ 6) A hA
    ((𝓒.hQBound28.scaled_bound_of_base_bound hA hc).enlarge_degree_and_power_bound hA (by omega) (by norm_num) (by norm_num) hThreeLe)
    (fun i l a => (𝓒.basis_mul_v_coeff_bound hA i l a).enlarge_degree_and_power_bound hA le_rfl (by norm_num) (by norm_num) hThreeLe)
    (fun a => ((hAtomCount2 a).scaled_bound_of_base_bound hA hc).enlarge_degree_and_power_bound hA (by omega)
        (by norm_num) (by norm_num) hThreeLe)
    𝓒.denom_mul_basis_mul_v hfσ ⟨C', hfC⟩
  obtain ⟨hd, hs, h6⟩ := single_factor_system_size_bounds (M := M) (n := n) (β := M + n + c + 2) (by omega) (by omega)
    hThreeLe
  refine hgl.mono hd (linear_system_height_bound_mono hA ?_ h6)
  simpa only [Fintype.card_option, Fintype.card_fin, expansionDegreeBound] using hs

theorem DifferentialBasisData2.bounded_wronskian_expansion_of_exists (hS : LinearSystemSolutionHeightBound) {M n c : ℕ} {A : ℝ}
    (𝓒 : DifferentialBasisData2 F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ σ' : K) (hSigma2 sigmaPrimeCoeffs : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (hSigma2 a) * 𝓒.b a)
    (hSigmaPrimeRepr : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (sigmaPrimeCoeffs a) * 𝓒.b a)
    (hAtomCount2 : ∀ a, PolynomialBound2 n (c * A) (hSigma2 a)) (hsz' : ∀ a, PolynomialBound2 n (c * A) (sigmaPrimeCoeffs a))
    (hex : ∃ n' h', BoundedBasisExpansion F 𝓒.x 𝓒.b n' h' (tripleProduct 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ)) :
    BoundedBasisExpansion F 𝓒.x 𝓒.b (expansionDegreeBound M n c)
      ((((expansionDegreeBound M n c + 2) ^ (expansionDegreeBound M n c + 2) : ℕ) : ℝ) *
        (1 + expansionDegreeBound M n c * A)) (tripleProduct 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) := by
  have hThreeLe : 3 ≤ M + n + c + 2 := by omega
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have hFirstProduct := 𝓒.hQBound28.scaled_bound_of_base_bound hA hc
  have hSecondProduct := (PolynomialBound2.scaled_bound_mul hA hn hβ hFirstProduct hFirstProduct).scaled_bound_mono hA (d' :=
      2 * n) (K' := 9) (k' := 2)
    (by omega) (by norm_num) (by norm_num) hβ
  have hDeltaLe4 := PolynomialBound2.scaled_bound_mul hA hn hβ hSecondProduct
    (hFirstProduct.scaled_bound_mono hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ)
  have hEThree : ∀ i l a, PolynomialBound2 (6 * n) ((((M + n + c + 2) ^ 15 : ℕ) : ℝ) * A) (𝓒.tripleProductCoords i l a) := by
    intro i l a
    have s2 := 𝓒.expansion_mul_v_coeff_bound hA (le_refl 3) (fun a => 𝓒.basis_mul_v_coeff_bound hA i.1 l a) i.2.1
    have hSumEstimate3 := 𝓒.expansion_mul_v_coeff_bound hA (by norm_num) s2 i.2.2 a
    exact hSumEstimate3.enlarge_degree_and_power_bound hA (by omega) (by norm_num) (by norm_num) hThreeLe
  have hgl := expression_bound_of_basis_expansions hS 𝓒.x 𝓒.b 𝓒.indep hM (tripleProduct 𝓒.v) (none, none, none)
    (by simp [tripleProduct, DifferentialBasisData2.v]) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) (𝓒.Q * 𝓒.Q * 𝓒.Q)
    (mul_ne_zero (mul_ne_zero 𝓒.frobeniusScale_ne_zero 𝓒.frobeniusScale_ne_zero) 𝓒.frobeniusScale_ne_zero)
        𝓒.tripleProductCoords (𝓒.wronskianNumerator hSigma2 sigmaPrimeCoeffs) (6 * n)
    ((M + n + c + 2) ^ 15) A hA
    (hDeltaLe4.enlarge_degree_and_power_bound hA (by omega) (by norm_num) (by norm_num) hThreeLe) hEThree
    (fun a => (𝓒.wronskian_numerator_bound hA hAtomCount2 hsz' a).enlarge_degree_and_power_bound hA (by omega) (by norm_num)
      (by norm_num) hThreeLe)
    𝓒.denom_cube_mul_basis_mul_triple (𝓒.denom_cube_mul_wronskian σ σ' hSigma2 sigmaPrimeCoeffs hfσ hSigmaPrimeRepr) ⟨C', hfC⟩
  obtain ⟨hd, hs, hPowLe2⟩ := triple_factor_system_size_bounds (M := M) (n := n) (β := M + n + c + 2) (by omega)
    (by omega) hThreeLe
  refine hgl.mono hd (linear_system_height_bound_mono hA ?_ hPowLe2)
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, expansionDegreeBound] using hs

end ForGenericSequence

end ArithmeticResults.Curves2.DifferentialBasisExpansions
