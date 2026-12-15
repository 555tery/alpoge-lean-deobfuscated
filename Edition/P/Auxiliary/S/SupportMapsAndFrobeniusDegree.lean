/- Reading edition
Constructs support transformations induced by homomorphisms, coordinate changes, Frobenius
and pushforward, and determines their effects on valuation, degree and local pairings.
-/

module

public import P.Auxiliary.L.LipschitzExtensionOnCompletion
import P.Auxiliary.F.FrobeniusApproximationTransport

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace ApproximableFamily
set_option linter.unusedSectionVars false
section Hom
variable {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
  (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)
include hφ in
theorem approximable_hom (x : ApproximableFamily Λ M) : UniformlyApproximable Λ (M := N) fun s => φ.app Unit (x.1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, ApproximationTransport.approx_hom φ hφ h⟩
def hom : ApproximableFamily Λ M →o ApproximableFamily Λ N := ⟨fun x => ⟨_, approximable_hom φ hφ x⟩, fun _ _ h s =>
    OrderHomClass.mono (φ.app Unit) (h s)⟩
theorem val_hom (x : ApproximableFamily Λ M) : val (hom φ hφ x) = val x := hφ _
theorem hom_top : hom φ hφ (⊤ : ApproximableFamily Λ M) = ⊤ :=
  ApproximableFamily.ext fun s => (congrArg (φ.app Unit) (top_apply2 s)).trans (φ.app_top.trans (top_apply2 s).symm)
theorem hom_inf (x y : ApproximableFamily Λ M) : hom φ hφ (x ⊓ y) = hom φ hφ x ⊓ hom φ hφ y := by
  refine ValuedLattice.eq_of_le_of_val_le ((hom φ hφ).monotone.map_inf_le x y) (le_of_eq ?_)
  rw [val_hom]
  exact tendsto_nhds_unique (tendsto_val_inf_apply _ _)
    ((tendsto_val_inf_apply x y).congr fun s => ((congrArg val (φ.app_inf _ _)).symm.trans (hφ _)).symm)
theorem hom_sup (x y : ApproximableFamily Λ M) : hom φ hφ (x ⊔ y) = hom φ hφ x ⊔ hom φ hφ y := by
  refine (ValuedLattice.eq_of_le_of_val_le ((hom φ hφ).monotone.le_map_sup x y) ?_).symm
  have := ValuedLattice.val_sup_add_val_inf2 (hom φ hφ x) (hom φ hφ y)
  rw [← hom_inf, val_hom, val_hom, val_hom] at this
  rw [val_hom]
  linarith [ValuedLattice.val_sup_add_val_inf2 x y]
theorem degree_hom_le (x : ApproximableFamily Λ M) : degree4 (hom φ hφ x) ≤ degree4 x :=
  ApproximationTransport.degree_le_of_approx fun _ _ 𝔟 h => ⟨_, ApproximationTransport.approx_hom φ hφ h,
      (𝔟.hom_growth_and_degree φ hφ).2.2.le⟩
private theorem hom_gen (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    hom φ hφ (gen Λ f 𝔟 h) = gen Λ f (𝔟.hom φ) ((𝔟.hom_growth_and_degree φ hφ).2.1.2 h) :=
  ApproximableFamily.ext fun s => (ApproximationTransport.hom_at φ hφ 𝔟 f s).symm
theorem local_pairing_hom (s : OnePoint K) (z : M.F) (x : ApproximableFamily Λ M) : localPairing s
    (FiniteRankModel.mapFiltration φ hφ z) (hom φ hφ x) = localPairing s z x := by
  simpa using ApproximationTransport.localPairing_map_of_generators (hom φ hφ).monotone (val_hom φ hφ) zero_le_one
    (fun f 𝔟 h => by rw [hom_gen, extension_gen, ApproximationTransport.hom_frobeniusLocalPairing, one_mul]) x
end Hom
section GeneralLinear
variable [DecidableEq K] (γ : GL (Fin 2) K)
theorem approximable_change_coordinates (x : ApproximableFamily Λ M) : UniformlyApproximable Λ fun s => x.1 (γ • s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, ApproximationTransport.approx_changeCoordinates γ h⟩
def reindexCoordinates (x : ApproximableFamily Λ M) : ApproximableFamily Λ M := ⟨fun s => x.1 (γ • s),
    approximable_change_coordinates γ x⟩
def changeCoordinates : ApproximableFamily Λ M ≃o ApproximableFamily Λ M where
  toFun := reindexCoordinates γ
  invFun := reindexCoordinates γ⁻¹
  left_inv x := ApproximableFamily.ext fun s => by simp [reindexCoordinates]
  right_inv x := ApproximableFamily.ext fun s => by simp [reindexCoordinates]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (γ⁻¹ • s)
    simpa [reindexCoordinates] using this, fun h s => h _⟩
theorem val_change_coordinates (x : ApproximableFamily Λ M) : val (changeCoordinates γ x) = val x := val_apply2 _ x
theorem degree_change_coordinates (x : ApproximableFamily Λ M) : degree4 (changeCoordinates γ x) = degree4 x := by
  have le : ∀ (γ : GL (Fin 2) K) (x : ApproximableFamily Λ M), degree4 (changeCoordinates γ x) ≤ degree4 x := fun γ x =>
    ApproximationTransport.degree_le_of_approx fun _ _ 𝔟 h => ⟨_, ApproximationTransport.approx_changeCoordinates γ h,
        (𝔟.change_coordinates_growth_and_degree _).2.2.le⟩
  exact (le γ x).antisymm ((congrArg degree4 ((changeCoordinates γ).left_inv x)).ge.trans (le γ⁻¹ _))
theorem local_pairing_change_coordinates (s : OnePoint K) (z : M.F) (x : ApproximableFamily Λ M) :
    localPairing s z (changeCoordinates γ x) = localPairing (γ • s) z x := by
  refine (ApproximationTransport.localPairing_map_of_generators (changeCoordinates γ).monotone
      (val_change_coordinates γ) zero_le_one (fun f 𝔟 h => ?_) x).trans (one_mul _)
  have e : changeCoordinates γ (gen Λ f 𝔟 h) = gen Λ f (𝔟.changeCoordinates (ApproximationTransport.frobeniusRootMatrix Λ f γ))
      ((𝔟.change_coordinates_growth_and_degree _).2.1.2 h) :=
    ApproximableFamily.ext fun s => (ApproximationTransport.changeCoordinates_at γ 𝔟 f s).symm
  rw [e, extension_gen, ApproximationTransport.frobeniusPairing_changeCoordinates, one_mul]
end GeneralLinear
theorem approximable_frobenius (x : ApproximableFamily Λ M) : UniformlyApproximable Λ fun s => x.1 (Λ.up 1 s) := fun ε hε =>
  let ⟨f, _, h⟩ := x.2 ε hε
  ⟨f, _, ApproximationTransport.approx_pull h⟩
theorem approximable_inverse_frobenius (x : ApproximableFamily Λ M) : UniformlyApproximable Λ fun s =>
    x.1 (Λ.exists_root_of_pow_eq 1 s) := fun ε hε =>
  let ⟨_, 𝔟, h⟩ := x.2 ε hε
  ⟨_, 𝔟, ApproximationTransport.approx_succ h⟩
def frobeniusPull (x : ApproximableFamily Λ M) : ApproximableFamily Λ M := ⟨fun s => x.1 (Λ.up 1 s), approximable_frobenius x⟩
def inverseFrobeniusPull (x : ApproximableFamily Λ M) : ApproximableFamily Λ M := ⟨fun s =>
    x.1 (Λ.exists_root_of_pow_eq 1 s), approximable_inverse_frobenius x⟩
def iterateFrobenius2 : ApproximableFamily Λ M ≃o ApproximableFamily Λ M where
  toFun := frobeniusPull
  invFun := inverseFrobeniusPull
  left_inv x := ApproximableFamily.ext fun s => by simp [frobeniusPull, inverseFrobeniusPull, FrobeniusData.up_down2]
  right_inv x := ApproximableFamily.ext fun s => by simp [frobeniusPull, inverseFrobeniusPull, FrobeniusData.down_up2]
  map_rel_iff' := fun {x y} => ⟨fun h s => by
    have := h (Λ.exists_root_of_pow_eq 1 s)
    simpa [frobeniusPull, FrobeniusData.up_down2] using this, fun h s => h _⟩
theorem iterate_frobenius_apply (x : ApproximableFamily Λ M) (s : OnePoint K) : (iterateFrobenius2 x).1 s = x.1 (Λ.up 1 s) := rfl
theorem val_iterate_frobenius (x : ApproximableFamily Λ M) : val (iterateFrobenius2 x) = val x := val_apply2 _ x
theorem degree_iterate_frobenius (x : ApproximableFamily Λ M) : degree4 (iterateFrobenius2 x) = Λ.q * degree4 x := by
  rw [← one_mul (degree4 (iterateFrobenius2 x)), ← Nat.cast_one]
  refine le_antisymm (ApproximationTransport.mul_degree_le_of_approx one_ne_zero Λ.q_pos.ne' fun ε f 𝔟 h =>
      ⟨f, _, ApproximationTransport.approx_pull h, ?_⟩)
    (ApproximationTransport.mul_degree_le_of_approx Λ.q_pos.ne' one_ne_zero fun ε f 𝔟 h => ⟨f + 1, 𝔟, ?_, ?_⟩)
  · rw [(𝔟.pull_growth_and_degree Λ).2.2, Nat.cast_one, one_mul, mul_div_assoc]
  · simpa only [iterate_frobenius_apply, FrobeniusData.up_down2] using ApproximationTransport.approx_succ h
  · rw [ApproximationTransport.q_mul_div_Q_succ, Nat.cast_one, one_mul]
private theorem iterate_frobenius_gen (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    iterateFrobenius2 (gen Λ f 𝔟 h) = gen Λ f (𝔟.pull Λ) ((𝔟.pull_growth_and_degree Λ).2.1.2 h) :=
  ApproximableFamily.ext fun s => (ApproximationTransport.pull_at 𝔟 f s).symm
theorem local_pairing_iterate_frobenius (s : OnePoint K) (z : M.F) (x : ApproximableFamily Λ M) :
    localPairing s ((Λ.q : ℝ≥0) • z) (iterateFrobenius2 x) = Λ.q * localPairing (Λ.up 1 s) z x :=
  ApproximationTransport.localPairing_map_of_generators iterateFrobenius2.monotone val_iterate_frobenius Λ.q.cast_nonneg
      (fun f 𝔟 h => by rw [iterate_frobenius_gen, extension_gen, ApproximationTransport.pull_frobeniusPairing_smul]) x
section DimensionPreservingMap
variable {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N)
theorem exists_pushforward : ∃ F : ApproximableFamily Λ M →o ApproximableFamily Λ N, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
    ∀ x, Tendsto (fun s => ValuedLattice.dist2 ((F x).1 s) (d.inducedMap Unit (x.1 s))) cofinite (𝓝 0) := by
  choose F hF using ApproximationTransport.exists_cofinite_graph_approx (Λ := Λ) d
  refine ⟨⟨F, fun x y h => ApproximationTransport.le_of_cofinite_dist (hF x) (hF y) fun s => (d.inducedMap Unit).monotone (h s)⟩,
    fun x => ApproximationTransport.val_eq_of_cofinite_dist (hF x) fun s => (d.rank_split_eq Unit _).trans (val_apply2 s x),
    ApproximationTransport.eq_of_cofinite_dist (hF ⊤) ?_, hF⟩
  simp only [top_apply2, d.split_top, ValuedLattice.valDist_self, tendsto_const_nhds]
def pushforward2 : ApproximableFamily Λ M →o ApproximableFamily Λ N := (exists_pushforward d).choose
theorem val_pushforward (x : ApproximableFamily Λ M) : val (pushforward2 d x) = val x := (exists_pushforward d).choose_spec.1 x
theorem pushforward_top : pushforward2 d (⊤ : ApproximableFamily Λ M) = ⊤ := (exists_pushforward d).choose_spec.2.1
theorem pushforward_dist_tendsto_zero (x : ApproximableFamily Λ M) :
    Tendsto (fun s => ValuedLattice.dist2 ((pushforward2 d x).1 s) (d.inducedMap Unit (x.1 s))) cofinite (𝓝 0) :=
  (exists_pushforward d).choose_spec.2.2 x
theorem pushforward_gen (f : ℕ) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    pushforward2 d (gen Λ f 𝔟 h) = gen Λ f (𝔟.pushforward2 d) (𝔟.pushforward_degree_and_eval_limit d h).1 :=
  ApproximationTransport.eq_of_cofinite_dist (pushforward_dist_tendsto_zero d _)
      (ApproximationTransport.tendsto_dist_pushforward_at d h f)
theorem degree_pushforward_le (x : ApproximableFamily Λ M) : degree4 (pushforward2 d x) ≤ degree4 x := by
  refine ApproximationTransport.degree_le_of_approx fun ε f 𝔟 h => ?_
  obtain ⟨fin, -, le, -⟩ := 𝔟.pushforward_degree_and_eval_limit d h.1
  have hValDistLe := (dist_le_iff_forall x (gen Λ f 𝔟 h.1) ε).2 h.2
  have hPushforwardDistLe := (ValuedLattice.valDist_map_le (pushforward2 d).monotone (val_pushforward d) x
      (gen Λ f 𝔟 h.1)).trans hValDistLe
  rw [pushforward_gen] at hPushforwardDistLe
  exact ⟨𝔟.pushforward2 d, ⟨fin, (dist_le_iff_forall (pushforward2 d x) (gen Λ f _ fin) ε).1 hPushforwardDistLe⟩, le⟩
end DimensionPreservingMap
end ApproximableFamily
end LocalModels
end AuxiliaryTheory
