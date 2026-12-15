/- Reading edition
Constructs a nonzero kernel vector from determinants of selected minors and applies a
height estimate to bound its coordinates.
-/

module
public import P.Vojta.R.RationalExtensionAndRelationReductions
public import P.Vojta.I.IntegerPolynomialBoundProperties
public import P.Vojta.B.BoundedLinearSolutionsByMaximalMinors

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.SubstMap
open StatementData MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

namespace BoundedKernelVectorOfQuotientHeight

def cramerVector {ι R : Type} {r : ℕ} [DecidableEq ι] [AddCommMonoid R] (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) :
    ι → R :=
  Function.extend e v 0 + (Pi.single l₀ d : ι → R)

theorem map_cramerVector {ι R S : Type} {r : ℕ} [DecidableEq ι] [CommRing R] [CommRing S] (φ : R →+* S)
    (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) (l : ι) :
    φ (cramerVector e l₀ v d l) = cramerVector e l₀ (φ ∘ v) (φ d) l := by
  unfold cramerVector
  rw [Pi.add_apply, Pi.add_apply, map_add, Function.apply_extend φ]
  congr 1
  · congr 1
    funext x
    simp
  · by_cases h : l = l₀
    · subst h
      simp
    · simp [h]

theorem sum_mul_cramerVector {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] {r : ℕ} {e : Fin r → ι}
    (he : Function.Injective e) (l₀ : ι) (v : Fin r → K) (d : K) (w : ι → K) :
    ∑ l, w l * cramerVector e l₀ v d l = ∑ k, w (e k) * v k + w l₀ * d := by
  unfold cramerVector
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Fintype.sum_of_injective e he _ _ (fun l hl => ?_) (fun k => ?_)
    · simp [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩)]
    · rw [he.extend_apply]
  · simp [Pi.single_apply]

theorem sum_mul_cramerVector_eq_zero {μ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ} {e : Fin r → ι} (he : Function.Injective e) (l₀ : ι)
    (hSpan : ∀ m, M m ∈ Submodule.span K (Set.range (M ∘ f))) (m : μ) :
    ∑ l, M m l * cramerVector e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l = 0 := by
  set N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => M (f i) (e j)
  set a := cramerVector e l₀ (fun k => (N.updateCol k fun i => M (f i) l₀).det) (-N.det)
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun w => ∑ l, w l * a l
      map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_assoc, Finset.mul_sum] }
  have hPhiRowsZero : ∀ i, φ (M (f i)) = 0 := fun i => by
    change ∑ l, M (f i) l * a l = 0
    rw [sum_mul_cramerVector he]
    have hUpdateColDetEqCramer : ∀ k, (N.updateCol k fun i => M (f i) l₀).det = N.cramer (fun i => M (f i) l₀) k :=
      fun k => (Matrix.cramer_apply _ _ k).symm
    have h : ∑ k, M (f i) (e k) * (N.cramer fun i => M (f i) l₀) k = N.det * M (f i) l₀ := by
      have h' := congrFun (Matrix.mulVec_cramer N fun i => M (f i) l₀) i
      simpa [Matrix.mulVec, dotProduct, N] using h'
    simp only [hUpdateColDetEqCramer]
    rw [h]
    ring
  have hle : Submodule.span K (Set.range (M ∘ f)) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ hPhiRowsZero i
  exact hle (hSpan m)

theorem injective_of_det_ne_zero {μ ι K : Type} [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0) : Function.Injective e := by
  intro k k' hIndexRelation
  by_contra hNonzero
  exact h (Matrix.det_zero_of_column_eq hNonzero fun i => by simp [hIndexRelation])

theorem exists_not_mem_range_of_kernel_nonzero {μ ι K : Type} [Fintype ι] [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0)
    (hKernel3 : ∃ a : ι → K, a ≠ 0 ∧ ∀ m, ∑ l, M m l * a l = 0) : ∃ l₀, l₀ ∉ Set.range e := by
  obtain ⟨a, ha, hm⟩ := hKernel3
  by_contra imported_bound_spec
  push Not at imported_bound_spec
  have he := injective_of_det_ne_zero M h
  have hmul : (Matrix.of fun i j => M (f i) (e j)).mulVec (a ∘ e) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_of_injective e he _ (fun l => M (f i) l * a l) (fun l hl => absurd (imported_bound_spec l) hl)
      (fun k => rfl)]
    exact hm (f i)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero h hmul
  exact ha (funext fun l => by
    obtain ⟨k, rfl⟩ := imported_bound_spec l
    exact congrFun hz k)

theorem mul_add_self_le_of_isGrowthFunction {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : g * (g + g) ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  rcases g with _ | g
  · simp
  · calc (g + 1) * (g + 1 + (g + 1)) ≤ (g + 1 + 2) * ((g + 1 + 2) * (g + 1 + 2)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (g + 1 + 2) ^ 3 := by ring
      _ ≤ (g + 1 + 2) ^ (g + 1 + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end BoundedKernelVectorOfQuotientHeight

open BoundedKernelVectorOfQuotientHeight in
theorem bounded_kernel_vector_of_quotient_height : BoundedKernelVectorOfQuotientHeight := by
  intro G G' hL hQ g F π μ ι _ _ _ _ p A hι hA hKernel3
  classical
  set M : μ → ι → F := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, hMapSpec, hSpan⟩ := Size2.BoundedLinearSystemSolution.exists_nonsingular_minor_spanning_rows2 M
  have he := injective_of_det_ne_zero M hMapSpec
  obtain ⟨l₀, hl₀⟩ := exists_not_mem_range_of_kernel_nonzero M hMapSpec hKernel3
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    cramerVector e l₀ (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* F := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] F).toRingHom
  have hMapDet : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = cramerVector e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [map_cramerVector]
    congr 1
    · funext k
      simp only [Function.comp_apply, hMapDet]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, hMapDet]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (mul_add_self_le_of_isGrowthFunction hL.1 g)
  have hQBounded : ∀ l, Bounded2 (G g) (Q l) := by
    intro l
    have hDetBounded : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, Bounded2 g (N i j)) →
        Bounded2 (G g) N.det := fun N hN =>
      PolynomialBoundProperties.polynomial_bound_mono (by simpa using hsize) (PolynomialBoundProperties.bounded_det N hN)
    by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have hNonzero : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, cramerVector, Pi.add_apply, he.extend_apply, Pi.single_apply, hNonzero, ↓reduceIte, add_zero]
      refine hDetBounded _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, cramerVector, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩),
        Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact PolynomialBoundProperties.bounded_neg2 (hDetBounded _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact PolynomialBoundProperties.bounded_zero _
  refine ⟨fun l => φ (Q l), ?_, fun l => ?_, fun m => ?_⟩
  · intro h0
    have h := congrFun h0 l₀
    rw [heval] at h
    simp only [cramerVector, Pi.add_apply, Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, neg_eq_zero] at h
    exact hMapSpec h
  · have hq : QuotOfSize2 (G g) p (φ (Q l)) :=
      ⟨Q l, 1, hQBounded l, by simpa using PolynomialBoundProperties.bounded_c_of_nat_abs_le (σ := π) (g := G g) (m := 1) (by simpa using Nat.one_le_two_pow),
        by simp, by simp [φ]⟩
    have h1 := hQ (G g) F π p _ hq
    have hpos : 0 ≤ 1 + ∑ k, ht (p k) := by
      have : ∀ k, 0 ≤ ht (p k) := fun k => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k]
    have hDoubleGLe : G (G g) ≤ G' g := by
      have h3 := Size2.BoundedLinearSystemSolution.triple_apply_le_iterate hL.1 g
      have hmono : G (G g) ≤ G (G (G g)) := hL.1.1 (Size2.BoundedLinearSystemSolution.le_growth20 hL.1 _)
      exact (hmono.trans h3).trans (hL.2 g)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hpos)
    exact_mod_cast hDoubleGLe
  · have h := sum_mul_cramerVector_eq_zero M he l₀ hSpan m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end ArithmeticCore.V.Main7.SubstMap
