/- Reading edition
Uses homogeneous denominator clearing and injective variable embeddings to construct two
Witt jet polynomials with controlled weights and prescribed evaluation formulas.
-/

import P.Arithmetic.W.WittStageChainsAndArithmeticReductions
import P.Vojta.W.WeightedSectionsFromQuotientCharts
import P.Arithmetic.I.InjectiveWittCoordinateReindexing

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V ArithmeticCore.UniformSelection.SplitGadget
open ArithmeticCore.V.QuotientClosure (specialize QuotientRepresentation GridBoundary HasTranscendenceBound)
open ArithmeticCore.V.Vojta (Bounded2)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open Fintype (card)
open ArithmeticCore.NumberFields
open ArithmeticCore.V.QuotientClosure.periodWeightedCopyConstruction (coordVar ev_coord_var_eq_frobenius_map coord_var_mem_weight_at_most coord_var_mem_weight_at_most_one2 mem_weight_at_most_of_le15
  mem_weight_at_most_of_exact_weight3)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def frobeniusFirstCoeff (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S := w.coeff 0 ^ p ^ (n - 1)

private def clearingVariableEmbedding (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × HasTranscendenceBound ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))

omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
private theorem clearing_variable_embedding_injective (j : μ) (f : φ) (b : Bool) :
    Function.Injective (clearingVariableEmbedding (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [clearingVariableEmbedding]

private def boundaryCorrection (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → JetCoeffIndex (PrimeFieldClosure p) n (Option ζ)) :
    JetCoeffIndex (PrimeFieldClosure p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × HasTranscendenceBound ζ φ) :=
  ∑ f, coordVar p (PrimeFieldClosure p) n (.inl (.inr (j, .inl (f, c)))) * pull p (PrimeFieldClosure p) n (clearingVariableEmbedding j f b) (R' f)

theorem exists_weighted_cleared_jet_pair (hClearing : WittConstruction.HomogeneousClearing) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → JetCoeffIndex (PrimeFieldClosure p) n ζ) (hR : ∀ f, R f ∈ weightAtMost p _ _ 1 k) (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × HasTranscendenceBound ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : JetCoeffIndex (PrimeFieldClosure p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × HasTranscendenceBound ζ φ),
      P ∈ weightAtMost p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ weightAtMost p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ weightAtMost p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p] (x : CoordinateFamily p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × HasTranscendenceBound ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (PrimeFieldClosure p) _ x P = frobeniusFirstCoeff p n (x (.inl (.inr (j, .inr 1)))) * ∑ f, frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 2))))) *
            frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) ∧
        ev (PrimeFieldClosure p) _ x Q = ∑ f, frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 3))))) *
            frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) +
          frobeniusFirstCoeff p n (x (.inr (j, none))) * ∑ f, frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 2))))) *
            frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) := by
  have hpf : HasInjectivePullbackProperties p (PrimeFieldClosure p) n := ArithmeticCore.UniformSelection.IsSplitGadget.split_gadget_property_all_levels p (PrimeFieldClosure p) n
  choose R' hR' using fun f => hClearing p (PrimeFieldClosure p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullWeight : ∀ f b, pull p (PrimeFieldClosure p) n (clearingVariableEmbedding (ι := ι) j f b) (R' f) ∈ weightAtMost p _ _ 1 ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (clearing_variable_embedding_injective j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact WeightBounds.exactWeight_implies_upper_bound (hR' f).1)
  have hPAux3 : ∀ c b, boundaryCorrection (ι := ι) p n j c b R' ∈ weightAtMost p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) := fun c b =>
    Submodule.sum_mem _ fun f _ => mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hPullWeight f b)
  have hPullMem3 : ∀ f, pull p (PrimeFieldClosure p) n (clearingVariableEmbedding (ι := ι) j f true) (R' f) ∈
      weightAtMost p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (clearing_variable_embedding_injective j f true)).1 τ _ _ (mem_weight_at_most_of_exact_weight3 (fun o => by
      cases o with
      | none => simpa [clearingVariableEmbedding] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have hVal2 : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
      (x : CoordinateFamily p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × HasTranscendenceBound ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (PrimeFieldClosure p) _ x (pull p (PrimeFieldClosure p) n (clearingVariableEmbedding j f b) (R' f)) =
        frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (clearing_variable_embedding_injective j f b)).2.2.1 S x]
    have he : x ∘ clearingVariableEmbedding j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [clearingVariableEmbedding]
      | some i => simp only [Function.comp_apply, clearingVariableEmbedding, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have hEvalAux4 : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
      (x : CoordinateFamily p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × HasTranscendenceBound ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (PrimeFieldClosure p) _ x (boundaryCorrection p n j c b R') = ∑ f, frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, c))))) *
        frobeniusFirstCoeff p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [boundaryCorrection, map_sum, map_mul, ev_coord_var_eq_frobenius_map hn, hVal2 S x Z hx, mul_assoc]
    rfl
  refine ⟨coordVar p (PrimeFieldClosure p) n (.inl (.inr (j, .inr 1))) * boundaryCorrection p n j 2 true R',
    boundaryCorrection p n j 3 false R' + coordVar p (PrimeFieldClosure p) n (.inr (j, none)) * boundaryCorrection p n j 2 true R', ?_, ?_, ?_, ?_⟩
  · refine mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most hn τ _) (Submodule.sum_mem _ fun f _ =>
      mul_mem_weightAtMost (mem_weight_at_most_of_le15 (coord_var_mem_weight_at_most hn τ _) (hτ.2 f).2.1) (hPullMem3 f))) (le_of_eq ?_)
    ring
  · exact mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hPAux3 2 true)) (by push_cast; linarith)
  · exact add_mem (mem_weight_at_most_of_le15 (hPAux3 3 false) (by push_cast; linarith))
      (mem_weight_at_most_of_le15 (mul_mem_weightAtMost (coord_var_mem_weight_at_most_one2 hn _) (hPAux3 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := hEvalAux4 S x Z hx 2 true
    have h0 := hEvalAux4 S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, ev_coord_var_eq_frobenius_map hn, h1]
      rfl
    · rw [map_add, map_mul, ev_coord_var_eq_frobenius_map hn, h1, h0]
      rfl

end ArithmeticCore.FixedDegree2
