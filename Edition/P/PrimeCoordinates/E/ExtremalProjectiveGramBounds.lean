/- Reading edition
Combines extremal witnesses with projective limit estimates to bound negative Gram
pairings of projective filtrations against box sums at distinct points.
-/

module

public import P.PrimeCoordinates.P.ProjectiveStarNormAndExtremality
import P.PrimeCoordinates.S.SharpProjectiveDisplacementEstimates
import P.PrimeCoordinates.P.ProjectiveMixedBoxRigidity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveComparison
open MetricCone CompleteCATZeroSpace LocalModels EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X P L : EquivariantFiltrationPair a}

private abbrev primeFieldProjectivePoints2 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] : Finset (OnePoint K) :=
  Finset.univ.map (embed2 p)
private abbrev projectiveCoordinate (X : EquivariantFiltrationPair a) (v : OnePoint K) : M.F := X.coordinateSetoid (Function.invFun (embed2 p) v)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem mem_primeFieldProjectiveImage (s : OnePoint (ZMod p)) : embed2 p s ∈ primeFieldProjectivePoints2 K p := Finset.mem_map_of_mem _ (Finset.mem_univ s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem card_prime_field_projective_points_real : ((primeFieldProjectivePoints2 K p).card : ℝ) = p + 1 := by rw [card_projective_image, Nat.cast_succ]
private theorem S_eq_norm_projectiveLimit (X : EquivariantFiltrationPair a) : X.S = norm2 (projectiveLimit p (primeFieldProjectivePoints2 K p) (projectiveCoordinate X)) := by rw [S_eq_projectiveStarNorm, projectiveStarNorm_eq_norm]

private theorem exists_witness_of_norm_ge (h : L.IsExtremal) :
    ∃ w : FrobeniusProjectiveFiltration p M, SharpDegreeWitness (primeFieldProjectivePoints2 K p) (projectiveCoordinate L) (norm2 (L.coordinateSetoid OnePoint.infty)) w := by
  have star : EqualNormOppositeFamily (primeFieldProjectivePoints2 K p) (projectiveCoordinate L) (norm2 (L.coordinateSetoid OnePoint.infty)) := by
    refine ⟨fun u hu v hV ne => L.opposite_projective_midpoints ?_, fun _ _ => L.norm_coordinate_eq _ _⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hV
    rw [invFun_projective_embedding, invFun_projective_embedding]
    exact fun e => ne (congrArg _ e)
  refine star.exists_witness_of_norm_ge ?_ ?_
  · have := (Fact.out : p.Prime).two_le
    rw [card_projective_image]
    omega
  · rw [← S_eq_norm_projectiveLimit, (extremal_iff_S_eq L).1 h, card_prime_field_projective_points_real]
    exact le_of_eq (by ring)

variable [IsAlgClosed K] (hM : M.mass2 = 1)
include hM
private theorem exists_sharp_displacement (h : IsExtremalWitness X P) : ∃ (d : ℝ) (φ : FrobeniusProjectiveFiltration p M),
    SharpDisplacementWitness (primeFieldProjectivePoints2 K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • projectiveCoordinate P v) (projectiveCoordinate X) d φ := by
  have hMAux := h.hPreservesExtremal.S_rescaled_eq_zero hM
  rw [S_eq_norm_projectiveLimit] at hMAux
  simp only [← smul_projective_coordinate]
  refine ⟨_, exists_sharpDisplacementWitness (by simp [card_prime_projective_line]) hMAux (fun _ _ => dist_coordinate_eq _ _ _ OnePoint.infty) ?_⟩
  have h₂ := MetricCone.dist_smul_smul ((p : ℝ≥0) + 1) (X.coordinateSetoid OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • P.coordinateSetoid OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rw [← S_eq_norm_projectiveLimit, h.eq, importedHeightGapProof, h₂, card_prime_field_projective_points_real, smul_projective_coordinate, dist_comm]

theorem neg_gram_box_le_of_extremal (h : IsExtremalWitness X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -pairing2 (X.coordinateSetoid u) (P.coordinateSetoid s ⊞₂ X.coordinateSetoid t) ≤ (pairing4 P X - pairing4 X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := exists_sharp_displacement hM h
  obtain ⟨w, hw⟩ := exists_witness_of_norm_ge h.hPreservesExtremal
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key := hφ.model_integral_le_pow hw (fun _ _ => P.norm_coordinate_eq _ _) (fun _ _ => X.norm_coordinate_sq_eq_half _)
    (fun _ _ => h.compat.symm.gram_coordinate_same _) (by rw [card_prime_field_projective_points_real]; push_cast; field_simp)
    ((div_lt_one (by positivity)).2 (by rw [← one_add_one_eq_two]; gcongr)) (mem_primeFieldProjectiveImage s) (mem_primeFieldProjectiveImage t) (mem_primeFieldProjectiveImage u)
    ((embed2 p).injective.ne hst)
  simp only [projectiveCoordinate, invFun_projective_embedding] at key
  rw [pairing4, pairing4, inner_self]
  linarith

theorem neg_gram_box_le_of_scaled_extremal (h : IsExtremalWitness X ((p : ℝ≥0) • L)) (hc : Compatible3 L X) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -pairing2 (L.coordinateSetoid u) (X.coordinateSetoid s ⊞₂ L.coordinateSetoid t) ≤ (pairing4 X L - pairing4 L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := exists_sharp_displacement hM h
  obtain ⟨w, hw⟩ := exists_witness_of_norm_ge ((extremal_smul_p_iff hM).1 h.hPreservesExtremal)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [smul_projective_coordinate, ← mul_smul] at hφ
  have key := hφ.model_integral_pos hw (fun _ _ => L.norm_coordinate_eq _ _) (fun _ _ => X.norm_coordinate_sq_eq_half _)
    (fun _ _ => hc.gram_coordinate_same _) (by rw [card_prime_field_projective_points_real]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; field_simp; linarith) (mem_primeFieldProjectiveImage s) (mem_primeFieldProjectiveImage t) (mem_primeFieldProjectiveImage u)
    ((embed2 p).injective.ne hst)
  simp only [projectiveCoordinate, invFun_projective_embedding] at key
  rw [norm_coordinate_sq_eq_half] at key
  rw [pairing4, pairing4, inner_self, inner_comm (X.f 0)]
  linarith

end AuxiliaryTheory.PrimeCoordinates.ProjectiveComparison
