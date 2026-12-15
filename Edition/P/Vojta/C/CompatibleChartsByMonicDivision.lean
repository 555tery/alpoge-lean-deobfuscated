/- Reading edition
Uses monic polynomial division with explicit remainder degree bounds to construct
compatible charts and bound their multiplication tables.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.L.LocalizedModelRealization

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open MvPolynomial ArithmeticCore.V.AuxiliaryTower
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.UniformSelection.Approximation3 (ChartTree)

namespace projectiveActionStep

theorem exists_monic_division_degree_bound {σ : Type} (W : Polynomial (MvPolynomial σ ℤ)) (hW : W.Monic) (D : ℕ)
    (hD : ∀ k, (W.coeff k).totalDegree ≤ D) : ∀ (n E : ℕ) (q : Polynomial (MvPolynomial σ ℤ)), q.natDegree ≤ n →
      (∀ k, (q.coeff k).totalDegree ≤ E) → ∃ t r : Polynomial (MvPolynomial σ ℤ), q = W * t + r ∧
        r.natDegree ≤ W.natDegree ∧ ∀ k, (r.coeff k).totalDegree ≤ E + D * n := by
  intro n
  induction n with
  | zero =>
    intro E q hq hE
    exact ⟨0, q, by ring, by omega, fun k => by simpa using hE k⟩
  | succ n ih =>
    intro E q hq hE
    by_cases hm : n + 1 ≤ W.natDegree
    · exact ⟨0, q, by ring, by omega, fun k => (hE k).trans (Nat.le_add_right _ _)⟩
    set j := n + 1 - W.natDegree
    set q' := q - Polynomial.C (q.coeff (n + 1)) * (Polynomial.X ^ j * W) with hq'
    have hc : ∀ k, q'.coeff k = q.coeff k - q.coeff (n + 1) * (if j ≤ k then W.coeff (k - j) else 0) := by
      intro k
      rw [hq', Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    have hdeg : q'.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hc N]
      simp only [show j ≤ N by omega, ↓reduceIte]
      rcases Nat.lt_or_ge (n + 1) N with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < N),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : W.natDegree < N - j)]
        ring
      · have hN' : N = n + 1 := by omega
        subst hN'
        rw [show n + 1 - j = W.natDegree by omega, hW.coeff_natDegree]
        ring
    have hEPrime : ∀ k, (q'.coeff k).totalDegree ≤ E + D := by
      intro k
      rw [hc k]
      refine (totalDegree_sub _ _).trans (max_le ((hE k).trans (Nat.le_add_right _ _)) ?_)
      refine (totalDegree_mul _ _).trans (Nat.add_le_add (hE _) ?_)
      split_ifs
      · exact hD _
      · simp
    obtain ⟨t, r, hqr, hr, hrk⟩ := ih (E + D) q' hdeg hEPrime
    refine ⟨t + Polynomial.C (q.coeff (n + 1)) * Polynomial.X ^ j, r, ?_, hr, fun k => ?_⟩
    · linear_combination hqr - hq'
    · calc (r.coeff k).totalDegree ≤ E + D + D * n := hrk k
        _ = E + D * (n + 1) := by ring

def projectiveDegreeBound (g : ℕ) : ℕ := g + g * (2 * g) + 1

section Frame
open RootModel
variable {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)
  (𝓜 : ImportedModel γ s Φ B) {g : ℕ} (hg : ImportedModelSize g 𝓜) {I : Ideal (MvPolynomial γ ℤ)} (hModelRel : ModelRelationsHold 𝓜 I)
  (hc : VanishesOnIdeal I c)
include hg hModelRel hc

theorem exists_bounded_representation_mul_pow (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ projectiveDegreeBound g) ∧
      aeval (fun i => RootModel.gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * RootModel.gen c 𝓜 x * doubleLowerThreshold c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => RootModel.gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * doubleLowerThreshold c 𝓜 ^ (b : ℕ) := by
  obtain ⟨-, -, ⟨hDense, hValid3⟩, heAux, -⟩ := hg
  have hq : (𝓜.el x * Polynomial.X ^ (a : ℕ)).natDegree ≤ 2 * g := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := (heAux x).1
    have h2 : (Polynomial.X ^ (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)).natDegree ≤ g :=
      (Polynomial.natDegree_X_pow_le _).trans (by omega)
    omega
  have hE : ∀ k, ((𝓜.el x * Polynomial.X ^ (a : ℕ)).coeff k).totalDegree ≤ g := by
    intro k
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((heAux x).2 _).1
    · simp
  obtain ⟨t, r, hqr, hr, hrk⟩ := exists_monic_division_degree_bound 𝓜.W 𝓜.monic.1 g (fun k => (hValid3 k).1) (2 * g) g _ hq hE
  refine ⟨fun b => specializeParams3 c (r.coeff b), fun b => (total_degree_specialize_le c _).trans ?_, ?_⟩
  · exact (hrk b).trans (by unfold projectiveDegreeBound; omega)
  · simp only [den, aeval_specialize_root_frame c 𝓜 hModelRel hc]
    have h1 : (𝓜.el x).eval₂ (joinAt c 𝓜) (doubleLowerThreshold c 𝓜) * doubleLowerThreshold c 𝓜 ^ (a : ℕ) =
        (𝓜.el x * Polynomial.X ^ (a : ℕ)).eval₂ (joinAt c 𝓜) (doubleLowerThreshold c 𝓜) := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
    rw [denominator_mul_gen, h1, hqr, Polynomial.eval₂_add, Polynomial.eval₂_mul, defining_poly_eval_root_eq_zero, zero_mul, zero_add,
      Polynomial.eval₂_eq_sum_range' (joinAt c 𝓜) (Nat.lt_succ_of_le hr), Finset.sum_range]

def realizedModel : ChartTree Λ (LocalizedRootAlgebra c 𝓜) s (projectiveDegreeBound g) 𝓜.W.natDegree Φ B :=
  { RootModel.realizedModel c 𝓜 hModelRel hc with
    deg := fun β => by
      have h1 := total_degree_specialize_le c (𝓜.P β)
      have h2 := hg.2.2.2.2 β
      have h3 := h2.1
      show (specializeParams3 c (𝓜.P β)).totalDegree < projectiveDegreeBound g
      unfold projectiveDegreeBound
      omega
    bounds8 := by
      refine ⟨(RootModel.realizedModel c 𝓜 hModelRel hc).bounds8.1, ?_⟩
      have h1 := total_degree_specialize_le c 𝓜.dl
      have h2 := hg.2.1.1
      show (specializeParams3 c 𝓜.dl).totalDegree ≤ projectiveDegreeBound g
      unfold projectiveDegreeBound
      omega
    table := exists_bounded_representation_mul_pow c 𝓜 hg hModelRel hc }

theorem realized_model_compatible : IsCompatibleChart 𝓜 c (realizedModel c 𝓜 hg hModelRel hc) :=
  RootModel.realized_model_compatible c 𝓜 hModelRel hc

end Frame

theorem imported_degree_add_le_growth {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : projectiveDegreeBound g + g ≤ G g := by
  refine le_trans ?_ (hG.2 g)
  unfold projectiveDegreeBound
  rcases Nat.eq_zero_or_pos g with h | h
  · subst h; norm_num
  · have h3 : (g + 2) ^ 3 = (g + 2) * (g + 2) * (g + 2) := by ring
    calc g + g * (2 * g) + 1 + g ≤ (g + 2) ^ 3 := by rw [h3]; nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem apply_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (hG.2 b)
  have auxiliaryBlockCompatibility : id ≤ G := fun x =>
    ((by omega : x ≤ x + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.1.2 x)
  rw [show 99 = 98 + 1 from rfl, Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 98 (G b)

end projectiveActionStep

open projectiveActionStep in
theorem projective_action_step_holds : projectiveActionStep := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 g hg
  refine ⟨projectiveDegreeBound g, 𝓜.W.natDegree, ?_, fun I hModelRel Λ _ c hc => ?_⟩
  · have h1 := imported_degree_add_le_growth hG.1 g
    have h2 := apply_le_lift hG g
    have h3 := hg.2.2.1.1
    omega
  · exact ⟨RootModel.LocalizedRootAlgebra c 𝓜, inferInstance, inferInstance, realizedModel c 𝓜 hg hModelRel hc, realized_model_compatible c 𝓜 hg hModelRel hc⟩

end ArithmeticCore.V.Vojta.TransferCertificate
