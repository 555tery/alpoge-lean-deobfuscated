/- Reading edition
Proves closure of pluricanonical spaces under multiplication and shows that products of
spanning families in degrees n and j span degree nm + j when j ≥ n + 2.
-/

module
public import P.AdditionalResults.P.PoleDivisorMultiplicationSurjectivity

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem mul_mem_pluricanonical_space {x : F} {n j : ℕ} {f g : F} (hf : f ∈ pluricanonicalSpace k x n) (hg : g ∈ pluricanonicalSpace k x j) :
    f * g ∈ pluricanonicalSpace k x (n + j) := by
  unfold pluricanonicalSpace at *
  rw [Nat.cast_add, add_smul]
  exact mul_mem_combinedStageValue hf hg

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem prod_mul_mem_pluricanonical_space {x : F} {n j m : ℕ} {f : Fin m → F} {η : F}
    (hf : ∀ s, f s ∈ pluricanonicalSpace k x n) (hη : η ∈ pluricanonicalSpace k x j) :
    (∏ s, f s) * η ∈ pluricanonicalSpace k x (n * m + j) := by
  induction m with
  | zero => simpa using hη
  | succ m ih =>
    rw [Fin.prod_univ_succ, mul_assoc, show n * (m + 1) + j = n + (n * m + j) by ring]
    exact mul_mem_pluricanonical_space (hf 0) (ih fun s => hf s.succ)

theorem pluricanonical_le_span_products {x : F} (hx : isSeparatingParameter k x) (hg : 2 ≤ genus2 k F) {n j : ℕ}
    (hn : 2 ≤ n) (hj : n + 2 ≤ j) {ι κ : Type} {f : ι → F} {η : κ → F}
    (hf : pluricanonicalSpace k x n ≤ Submodule.span k (Set.range f))
    (hη : pluricanonicalSpace k x j ≤ Submodule.span k (Set.range η)) (m : ℕ) :
    pluricanonicalSpace k x (n * m + j) ≤
      Submodule.span k (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
  induction m with
  | zero =>
    rw [mul_zero, zero_add]
    refine hη.trans (Submodule.span_mono ?_)
    rintro _ ⟨c, rfl⟩
    exact ⟨(Fin.elim0, c), by simp⟩
  | succ m ih =>
    have hle : n + 2 ≤ n * m + j := hj.trans (Nat.le_add_left _ _)
    rw [show n * (m + 1) + j = n + (n * m + j) by ring, ← span_mul_pole_spaces_eq hx hn hle hg,
      Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hab := Submodule.mul_mem_mul (hf ha) (ih hb)
    rw [Submodule.span_mul_span] at hab
    refine Submodule.span_mono ?_ hab
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    refine ⟨(Fin.cons i q.1, q.2), ?_⟩
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

end ArithmeticCore.FrobeniusProjectiveFiltration
