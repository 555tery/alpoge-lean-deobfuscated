/- Reading edition
Combines determinant valuation bounds and integral linear combinations of logarithmic
derivatives to construct valuation frames for smooth forms under the stated model
hypotheses.
-/

import P.Hypersurfaces.E.EnergyAndLogarithmicChartStatements

set_option autoImplicit false
noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces2
namespace LogDerivativeFrames

theorem has_log_derivative_frame_of_fintype {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L] {p m : ℕ}
    {O : ValuationSubring L} {Z : Set K} {τ : Fin p → K} {s : L} {ι : Type} [Fintype ι] (z : ι → K) (c : Fin p → ι → L)
    (M : Matrix (Fin p) (Fin p) L) (h1 : ∀ i, z i ≠ 0 ∧ z i ∈ Z) (h2 : ∀ b i, c b i ∈ O)
    (h3 : ∀ (D : Derivation k L L) (b : Fin p), ∑ a, M b a * D (algebraMap K L (τ a)) =
      ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i)))
    (h4 : O.valuation s ≤ O.valuation M.det ^ m) : HasLogDerivativeFrame k O Z τ m s :=
  ⟨Fintype.card ι, fun i => z ((Fintype.equivFin ι).symm i), fun b i => c b ((Fintype.equivFin ι).symm i), M,
    fun _ => h1 _, fun b _ => h2 b _, fun D b => (h3 D b).trans ((Fintype.equivFin ι).symm.sum_comp
      fun i => c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))).symm, h4⟩

theorem sum_eq_sigma_sum_of_row {L : Type} [Field L] {p : ℕ} {q : Fin p → ℕ} (c w : ∀ b, Fin (q b) → L) (b : Fin p) :
    ∑ i, c b i * w b i = ∑ x : Σ b, Fin (q b), (if x.1 = b then c x.1 x.2 else 0) * w x.1 x.2 := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single b (fun b' _ ne => Finset.sum_eq_zero fun i _ => by simp [ne])
    fun h => absurd (Finset.mem_univ b) h]
  simp

theorem one_algebra_map {K L : Type} [Field K] [Field L] [Algebra K L] {p : ℕ} (τ : Fin p → K) (i : Fin (p + 1)) :
    one2 (fun a => algebraMap K L (τ a)) i = algebraMap K L (one2 τ i) :=
  Fin.cases (motive := fun i => one2 (fun a => algebraMap K L (τ a)) i = algebraMap K L (one2 τ i))
    (map_one (algebraMap K L)).symm (fun _ => rfl) i

end LogDerivativeFrames
open LogDerivativeFrames

theorem valuation_frames_of_derivative_bounds : SubstitutionLaws → DerivationCriteria → FrameDerivationRigidity → Base → FrameOfAlgebraicClosure → LogDerivativeExpansion → RelativeDerivativeDeterminantBounds → FiniteLogReductionCharts → UniformFrameExistence := by
  intro hSymplecticForm hBoundedData sl hDistLe nd ld ci hSubspaceBounds n d k K _ _ _ _ F 𝒯 d3 hF sF fin mod
  haveI : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨p, τ, g1, hGenSpec, ind, s1, hD⟩ := hDistLe n d k K F d3 hF sF
  obtain ⟨q, g, hs, hO⟩ := hSubspaceBounds n d k K F 𝒯 d3 hF fin mod
  have hL := hF.map (algebraMap K (AlgebraicClosure K))
  have hFormProp := ((hSymplecticForm n K F).2.2.2.2.2.1 _ (algebraMap K (AlgebraicClosure K))).2.2.2.2 sF
  generalize map (algebraMap K (AlgebraicClosure K)) F = poly11 at s1 hD hs hO hL hFormProp ⊢
  have alg : ∀ α, IsAlgebraic (IntermediateField.adjoin k (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
      ((subst g1.val poly11).coeff α) := fun α => ((hBoundedData k _).1 _ _).2 fun D h => by
    rw [← ((hSymplecticForm n _ (subst g1.val poly11)).2.2.2.2.2.2.2.2.2 k D).1 α, (hD D).1 fun a => h _ ⟨a, rfl⟩]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | p0
  · refine ⟨0, 0, τ, 1, g1, ind, one_ne_zero, alg, fun O _ => ⟨1, ⟨0, Fin.elim0, fun a => a.elim0, fun i => i.elim0,
      fun _ a => a.elim0, fun I => by rw [Matrix.det_isEmpty]⟩, fun i => ?_⟩⟩
    have e : one2 τ i = 1 := Fin.cases (motive := fun i => one2 τ i = 1) rfl (fun a => a.elim0) i
    rw [e, pow_zero, mul_one, mul_one]
    exact O.one_mem
  have e : ∀ j, subst (g1⁻¹ * g j).val (subst g1.val poly11) = subst (g j).val poly11 := fun j => by
    rw [(hSymplecticForm n _ poly11).2.1, ← Units.val_mul, mul_inv_cancel_left]
  obtain ⟨m, s, m0, s0, core⟩ := ci n d p k (AlgebraicClosure K) (Fin q) (fun a => algebraMap K _ (τ a)) (subst g1.val poly11)
    (fun j => g1⁻¹ * g j) d3 p0
    (ind.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective)
    ((hSymplecticForm n _ poly11).2.2.1 _ d hL) ((hSymplecticForm n _ poly11).2.2.2.2.1 g1 hFormProp)
    (fun D Y h => (hD D).2 ((sl n k _ ⊤ poly11 g1 hGenSpec s1 fun _ => ValuationSubring.mem_top _).2.2 D Y h))
    fun D h => ⟨(hD D).1 h, fun j => by
      obtain ⟨I, hI⟩ := hs j
      have t : NormalizedFrame k ⊤ (subst g1.val poly11) (g1⁻¹ * g j) I :=
        ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, by rw [e]; exact hI.2⟩
      exact (sl n k _ ⊤ _ _ I t fun _ => ValuationSubring.mem_top _).2.1 D ((hD D).1 h)⟩
  simp only [e, one_algebra_map] at core
  obtain ⟨r, f, hfSpec, hn⟩ := nd k K p m τ s m0 s0 ind.ne_zero
  refine ⟨p, r, τ, f, g1, ind, hfSpec, alg, fun O hOValid => hn O _ ?_⟩
  rintro O' rfl i
  have hOver : Over k O' := fun a => by
    rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
    exact hOValid a
  obtain ⟨⟨y, M, v1, v2⟩, c2⟩ := core O' hOver i
  by_cases hT : ∃ T ∈ 𝒯, T ⊆ O'.comap (algebraMap K (AlgebraicClosure K))
  · obtain ⟨j, good, q', z, hz, hc⟩ := hO O' hOver hT
    obtain ⟨α, M', hWidthBound, hTwoMulDistLe⟩ := c2 j good
    choose c c1 hDistBound25 using hc
    refine has_log_derivative_frame_of_fintype z (fun b => c (α b)) M' (fun l => ⟨fun z0 => ?_, fun _ => hz l⟩) (fun b => c1 (α b))
      (fun D b => (hTwoMulDistLe D b).trans (hDistBound25 (α b) D)) hWidthBound
    have h := hz l
    rw [z0, map_zero] at h
    exact zero_ne_one h
  · choose q' z c c1 hDistBound25 using fun b => ld k K O' (y b) hOver
    refine has_log_derivative_frame_of_fintype (ι := Σ b, Fin (q' b)) (fun x => z x.1 x.2) (fun b x => if x.1 = b then c x.1 x.2 else 0) M
      (fun x => ⟨(c1 x.1 x.2).1, fun h => absurd h hT⟩) (fun b x => ?_)
      (fun D b => ((v2 D b).trans (hDistBound25 b D)).trans (sum_eq_sigma_sum_of_row c
        (fun b l => D (algebraMap K _ (z b l)) / algebraMap K _ (z b l)) b)) v1
    split_ifs
    · exact (c1 x.1 x.2).2
    · exact O'.zero_mem

end SmoothHypersurfaces2
