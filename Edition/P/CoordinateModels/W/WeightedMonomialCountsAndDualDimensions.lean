/- Reading edition
Uses coordinate reversal and weighted lattice point bounds to compute dimensions of
bounded duals and annihilators and compare dimensions at different weight thresholds.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
public import P.CoordinateModels.W.WittDualWeightsAndLiftConditions
import P.CoordinateModels.W.WeightedLatticePointCounting

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

theorem finite_weight_le_of_pos (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  WeightedLatticeCount.finite_weight_le hw T

theorem volume_le_ncard_weight_lt (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := WeightedLatticeCount.pow_le_ncard_lt hw Finset.univ T hT
  rw [WeightedLatticeCount.supportedPoints_univ, Finset.card_univ] at h
  rwa [div_le_iff₀' (by positivity)]

theorem extended_state_factor_count_le (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := WeightedLatticeCount.ncard_le_le_pow hw Finset.univ T hT
  rw [WeightedLatticeCount.supportedPoints_univ, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

def reverseCoord (v : CoordIndex dep) : CoordIndex dep := ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem reverse_reverse2 (v : CoordIndex dep) : reverseCoord (reverseCoord v) = v := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have := v.2
  show dep v.1.1 - 1 - (dep v.1.1 - 1 - v.1.2) = v.1.2
  omega

private theorem weight_map_domain_eq_sum {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) :=
  Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • w v) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem dual_weight_reverse_eq_index_weight (ω : ι → ℝ) (a : WittMultiIndex dep) : dualIndexWeight p ω
    (a.mapDomain reverseCoord) = indexWeight p ω a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (weight_map_domain_eq_sum _ reverseCoord a).trans (Finset.sum_congr rfl fun v _ => congrArg (a v • ·) ?_)
  have hDepthDecomp : dep v.1.1 = v.1.2 + 1 + (dep v.1.1 - 1 - v.1.2) := by have := v.2; omega
  show ω v.1.1 / (p : ℝ) ^ (dep v.1.1 - 1 - v.1.2) = ω v.1.1 * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1)
  conv_rhs => rw [hDepthDecomp, pow_add _ (v.1.2 + 1)]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem ncard_weight_pred_eq_dual (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : WittMultiIndex dep | P (indexWeight p ω a) (indexWeight p ω' a)}.ncard = {a : WittMultiIndex dep | P
        (dualIndexWeight p ω a) (dualIndexWeight p ω' a)}.ncard := by
  have hinv : ∀ a : WittMultiIndex dep, (a.mapDomain reverseCoord).mapDomain reverseCoord = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (reverseCoord ∘ reverseCoord : CoordIndex dep → CoordIndex dep) =
        id from funext reverse_reverse2, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain reverseCoord) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, dual_weight_reverse_eq_index_weight] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain reverseCoord, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← dual_weight_reverse_eq_index_weight, hinv] using hb

private theorem finrank_restrict_support {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

private theorem restrict_support_inf {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm

omit [DecidableEq ι] in
private theorem finite_index_weight_lt (N : ℝ) : {a : WittMultiIndex dep | indexWeight p 1 a < N}.Finite :=
  (finite_index_weight_le (p := p) N).subset fun a (ha : indexWeight p 1 a < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_inf_add_bounded_annihilator (N : ℝ) (M : Submodule K (CoordPolynomial K dep)) :
    Module.finrank K ↥(truncatedSpace p dep K N ⊓ M) + Module.finrank K (truncatedAnnihilator p dep K N M) =
        Module.finrank K (truncatedSpace p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [DecidableEq ι] in
private theorem finrank_annihilator_eq_ncard_diff {N : ℝ} {M : Submodule K (CoordPolynomial K dep)} {s : Set (WittMultiIndex dep)}
    (h : Module.finrank K ↥(truncatedSpace p dep K N ⊓ M) = Module.finrank K ↥(truncatedSpace p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (truncatedAnnihilator p dep K N M) = ({a : WittMultiIndex dep | indexWeight p 1 a < N} \ s).ncard := by
  have h₁ := finrank_inf_add_bounded_annihilator (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (finite_index_weight_lt (p := p) (dep := dep) N)
  have h₃ : truncatedSpace p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : WittMultiIndex dep | indexWeight p 1 a < N} ∩ s) :=
    restrict_support_inf _ _
  have h₄ : Module.finrank K (truncatedSpace p dep K N) = {a : WittMultiIndex dep | indexWeight p 1 a < N}.ncard :=
      finrank_restrict_support _
  rw [h, h₃, h₄, finrank_restrict_support] at h₁
  omega

private theorem finrank_inf_comap_of_inverse {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq

private theorem finrank_inf_comap_translate (N : ℝ) (y : CoordinateFamily p ι K) (M : Submodule K (CoordPolynomial K dep)) :
    Module.finrank K ↥(truncatedSpace p dep K N ⊓ M.comap (translateWitt dep K y).toLinearMap) =
        Module.finrank K ↥(truncatedSpace p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : CoordinateFamily p ι K), z + z' = 0 → ∀ Q, translateWitt dep K z (translateWitt dep K z' Q) = Q :=
      fun z z' h Q => by
    rw [← translate_witt_add, h, translate_witt_zero, AlgHom.id_apply]
  exact finrank_inf_comap_of_inverse (g := (translateWitt dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => translate_mem_weight_lt (fun _ => zero_le_one) y)
    (fun _ => translate_mem_weight_lt (fun _ => zero_le_one) (-y)) M

theorem finrank_weight_lt (N : ℝ) :
    Module.finrank K (weightBelow p dep K 1 N) = {a : WittMultiIndex dep | indexWeight p 1 a < N}.ncard :=
  finrank_restrict_support _

theorem finrank_eq_ncard_weight_lt (N : ℝ) :
    Module.finrank K (TruncatedDual p dep K N) = {a : WittMultiIndex dep | dualIndexWeight p 1 a < N}.ncard := by
  rw [Subspace.dual_finrank_eq, finrank_weight_lt]
  exact ncard_weight_pred_eq_dual 1 1 fun x _ => x < N

theorem finrank_annihilator_vanishing (N : ℝ) (y : CoordinateFamily p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (truncatedAnnihilator p dep K N (translatedWeightAbove dep K y ω θ)) =
      {a : WittMultiIndex dep | dualIndexWeight p 1 a < N ∧ dualIndexWeight p ω a ≤ θ}.ncard := by
  refine (finrank_annihilator_eq_ncard_diff (s := {a | θ < indexWeight p ω a}) (finrank_inf_comap_translate N y _)).trans ?_
  rw [← ncard_weight_pred_eq_dual 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp

theorem finrank_annihilator_weight_lt (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (truncatedAnnihilator p dep K N (weightBelow p dep K τ γ)) =
      {a : WittMultiIndex dep | dualIndexWeight p 1 a < N ∧ γ ≤ dualIndexWeight p τ a}.ncard := by
  refine (finrank_annihilator_eq_ncard_diff (s := {a | indexWeight p τ a < γ}) rfl).trans ?_
  rw [← ncard_weight_pred_eq_dual 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp

theorem scaled_dual_finrank_le_weight_lt {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (CoordIndex dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (CoordIndex dep) * Module.finrank K (TruncatedDual p dep K N) ≤
      Module.finrank K (weightBelow p dep K 1 (θ * N)) := by
  let w : CoordIndex dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * coordWeight p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (coord_weight_pos v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (coord_weight_le_one v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : WittMultiIndex dep | indexWeight p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (CoordIndex dep) / ((Fintype.card (CoordIndex dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : WittMultiIndex dep | indexWeight p 1 a < N}.ncard ≤ {a : WittMultiIndex dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : indexWeight p 1 a < N) => ha.le) (finite_weight_le_of_pos hw N)
    refine (Nat.cast_le.mpr h₁).trans ((extended_state_factor_count_le hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, finrank_weight_lt, finrank_weight_lt]
  refine le_trans ?_ (volume_le_ncard_weight_lt hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

end AuxiliaryTheory.CoordinateModels.WittPolynomials
