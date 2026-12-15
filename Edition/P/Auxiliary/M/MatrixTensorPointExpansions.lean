/- Reading edition
Defines finite expansions of tensors into weighted point indicators and derives an
explicit expansion for matrix tensors whose component entries are point indicators.
-/

module

public import P.Auxiliary.M.MatrixPairingEstimates

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeMatrixComparison

variable {P : Type} [Fintype P]

def HasPointExpansion2 (a : WeightedTensor) (n : P → ∀ v, a.X v) (c : P → ℚ) : Prop := ∀ x, a.T x = ∑ p, ratIndicator (x = n p) * c p

theorem HasPointExpansion2.commutant_bound_of_pow_sub {a b : WeightedTensor} {n : P → ∀ v, a.X v} {n' : P →
    ∀ v, b.X v} {c : P → ℚ} (ha : HasPointExpansion2 a n c)
    (hb : HasPointExpansion2 b n' c) (h : ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw : ∀ p, a.UpperStack (n p) ≤ b.UpperStack (n' p)) : a.Reaches b := by
  let R (v : a.V) (x : ∀ v, a.X v) (x' : ∀ v, b.X v) : Prop :=
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have hR (x p) : (∀ v, R v x (n' p)) ↔ x = n p :=
    ⟨fun H => funext fun v => let ⟨p', h₁, h₂⟩ := H v; h₁.trans (h v p p' h₂).symm,
      fun H v => ⟨p, congrFun H v, fun _ _ => rfl⟩⟩
  refine (WeightedTensor.forward_step_of_local_kernel (indicator_mem_of_local_forall a.y R (fun v _ _ _ _ h₁ h₂ =>
      propext (exists_congr fun p => ?_))
    fun _ _ => Iff.rfl) (fun x => ?_) fun x x' h₀ hK => ?_).commutant_bound_of_pow_sub
  · rw [h₁ v rfl]
    exact and_congr_right fun _ => forall₂_congr fun v' hv' => by rw [h₂ v' hv']
  · simp only [ha x, hb _, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (ratIndicator (∀ v, R v x _)), sum_indicator_eq_mul2, hR]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hb x' ▸ h₀)
    obtain rfl := rat_indicator_ne_zero_iff.1 (left_ne_zero_of_mul hp)
    obtain rfl := (hR x p).1 (rat_indicator_ne_zero_iff.1 hK)
    exact hw p

theorem HasPointExpansion2.diagonalColorTensor {a : WeightedTensor} {n : P → ∀ v, a.X v} {c : P →
    ℚ} (ha : HasPointExpansion2 a n c) {M Q : Type} [Fintype M] [Fintype Q]
    [DecidableEq Q] (v₀ : a.V) (r : a.X v₀ → M) (q : Q → EuclideanPlane) :
    HasPointExpansion2 (a.diagonalColorTensor v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := fun z => by
  refine (ite_eq_rat_indicator_mul _).trans ((congrArg _ (ha _)).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => ?_)))
  refine (mul_assoc ..).symm.trans (congrArg (· * _) ((rat_indicator_and _ _).symm.trans (congrArg ratIndicator (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (v | u)
    exacts [congrFun h.2 v, (h.1 u).trans (congrArg r (congrFun h.2 v₀))]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ]

omit [Fintype A] in
private theorem matrix_block_eq_point_indicator {a : ι → Compatibility A} {ψ : ∀ i, A → ∀ l, (a i).X l} (h :
    ∀ i ω x, (a i).T ω x = ratIndicator (x = ψ i ω))
    (α : ι × A) (z) : (Compatibility.matrixBlock a).T α z = ratIndicator (z = Compatibility.copyIndex a α.1 (ψ α.1 α.2)) := by
  simp only [Compatibility.matrix_block_tensor_expansion, h, mul_comm (ratIndicator (z = _)), sum_indicator_eq_mul2]

theorem matrix_tensor_has_point_expansion (s : ℝ) {b : κ → Compatibility A} {a : ι → Compatibility A} {φ : ∀ k, A → ∀ l, (b k).X l}
    {ψ : ∀ i, A → ∀ l, (a i).X l} (hb : ∀ k ω x, (b k).T ω x = ratIndicator (x = φ k ω))
    (ha : ∀ i ω x, (a i).T ω x = ratIndicator (x = ψ i ω)) (m : Matrix κ ι ℚ) :
    HasPointExpansion2 (matrixPair s b a m)
      (fun p : κ × ι × A => Sum.rec (Compatibility.copyIndex b p.1 (φ p.1 p.2.2)) (Compatibility.copyIndex a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := fun z => by
  classical
  have key (k i ω) : ratIndicator (z = Sum.rec (Compatibility.copyIndex b k (φ k ω)) (Compatibility.copyIndex a i (ψ i ω))) =
      (Compatibility.matrixBlock b).T (k, ω) (fun l => z (.inl l)) * (Compatibility.matrixBlock a).T (i, ω) fun l => z (.inr l) := by
    refine Eq.trans ?_ ((rat_indicator_and _ _).trans (congrArg₂ (· * ·) (matrix_block_eq_point_indicator hb _ _)
        (matrix_block_eq_point_indicator ha _ _)).symm)
    refine congrArg ratIndicator (propext ⟨?_, fun h => funext ?_⟩)
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
  simp only [matrixPair, WeightedTensor.up, contract2, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun k _ => sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (mul_assoc ..).trans ((mul_comm ..).trans (congrArg (· * m k i) (key k i ω).symm)))

end AuxiliaryTheory.PlanarValuation.SchemeMatrixComparison
