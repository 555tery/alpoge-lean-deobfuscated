/- Reading edition
Defines representatives of prescribed residue pairings, proves independence of their pth
power pairings on a pluricanonical space and produces a nonvanishing product witness.
-/

module
public import P.Arithmetic.F.FrobeniusPluricanonicalResiduePairings
public import P.Arithmetic.P.PluricanonicalProductSpanning

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable (k) in
def RepresentsResiduePairings (x : F) {ι : Type} (f : ι → F) (δ : ι → k) (α : Place2 k F → F) : Prop :=
  α ∈ adeleSpace k F ∧ ∀ c, residueSum k x (f c • α) = δ c

theorem exists_frobenius_weight_split {n p : ℕ} (hn : 2 ≤ n) (hp : 3 ≤ p) :
    ∃ m j : ℕ, n * m + j + p = p * n + 1 ∧ n + 2 ≤ j ∧ j ≤ 2 * n + 1 ∧ m + 2 ≤ p := by
  have h1 : p + n + 1 ≤ p * n := by nlinarith
  have hCongr3 := Nat.mod_lt (p * n - p - n - 1) (by omega : 0 < n)
  have hDivEq2 := Nat.div_add_mod (p * n - p - n - 1) n
  refine ⟨(p * n - p - n - 1) / n, (p * n - p - n - 1) % n + n + 2, by omega, by omega,
    by omega, ?_⟩
  by_contra hc
  have h2 : n * p ≤ n * ((p * n - p - n - 1) / n + 1) := Nat.mul_le_mul_left n (by omega)
  rw [mul_add, mul_one, mul_comm n p] at h2
  omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : isSeparatingParameter k x) {ι : Type} {f : ι → F}
  {δ : ι → k} {α β : Place2 k F → F}
include hx

theorem RepresentsResiduePairings.pth_power_pairing_eq {n M : ℕ} (hM : M + p = p * n + 1)
    (hf : pluricanonicalSpace k x n ≤ Submodule.span k (Set.range f)) (hα : RepresentsResiduePairings k x f δ α)
    (hβ : RepresentsResiduePairings k x f δ β) {h : F} (hh : h ∈ pluricanonicalSpace k x M) :
    residueSum k x (h • α ^ p) = residueSum k x (h • β ^ p) := by
  obtain ⟨φ, hφ⟩ := exists_functional_residueSum hx hα.1
  obtain ⟨ψ, hψ⟩ := exists_functional_residueSum hx hβ.1
  refine residue_sum_pow_eq_of_eq hx hM hα.1 hβ.1 (fun g hg => ?_) h hh
  have heq : Set.EqOn φ ψ (Set.range f) := by
    rintro _ ⟨c, rfl⟩
    rw [hφ, hψ, hα.2, hβ.2]
  have := LinearMap.eqOn_span heq (hf hg)
  rwa [hφ, hψ] at this

theorem RepresentsResiduePairings.exists_nonzero_product_pairing (hg : 2 ≤ genus2 k F) {n m j : ℕ} (hn : 2 ≤ n)
    (hj : n + 2 ≤ j) (hM : n * m + j + p = p * n + 1)
    (hf : pluricanonicalSpace k x n ≤ Submodule.span k (Set.range f)) {κ : Type} {η : κ → F}
    (hη : pluricanonicalSpace k x j ≤ Submodule.span k (Set.range η)) (hα : RepresentsResiduePairings k x f δ α) {b : ι}
    (hb : f b ∈ pluricanonicalSpace k x n) (hδ : δ b ≠ 0) :
    ∃ (σ : Fin m → ι) (i : κ), residueSum k x (((∏ s, f (σ s)) * η i) • α ^ p) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := exists_functional_residueSum hx (adeles_pow_mem hα.1 p)
  have hZeroTerm : ∀ g ∈ pluricanonicalSpace k x (n * m + j), residueSum k x (g • α ^ p) = 0 := by
    intro g hg'
    have heq : Set.EqOn φ (0 : F →ₗ[k] k)
        (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
      rintro _ ⟨q, rfl⟩
      rw [hφ, LinearMap.zero_apply]
      exact hcon q.1 q.2
    rw [← hφ]
    exact LinearMap.eqOn_span heq (pluricanonical_le_span_products hx hg hn hj hf hη m hg')
  apply hδ
  rw [← hα.2 b]
  exact residue_sum_eq_zero_of_pow hx hM hg hn hα.1 hZeroTerm (f b) hb

end ArithmeticCore.FrobeniusProjectiveFiltration
