/- Reading edition
Builds finite compatible families step by step, enumerating countably many combination and
adjacency requirements infinitely often and extending a family so each new member
satisfies the chosen requirement.
-/

module

public import P.PrimeCoordinates.H.HalfBoundStepFiberExistence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.CompatibleExtension
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
theorem sum_certificate_of_affine_compat {d : EquivariantDimensionMap a b} {X Y Z : EquivariantFiltrationPair a}
    {X' Y' Z' : EquivariantFiltrationPair b} (h : IsCompatibleDecomposition X Y Z)
    (hX : d.AffineCompatible X X') (hY : d.AffineCompatible Y Y') (hDataZ : d.AffineCompatible Z Z') :
        IsCompatibleDecomposition X' Y' Z' := by
  have hc := (hX.realizations_compatible hY h.1).1
  have hb := hX.sum2 hY h (is_sum_box hc)
  exact ⟨hc, hDataZ.1.trans hb.1.symm, hDataZ.2.trans hb.2.symm⟩
theorem cancels_on_steps_of_gram_neg_sq (d : EquivariantDimensionMap a b) (X : EquivariantFiltrationPair a) (h :
    pairing2 (d.toFiltration3 (X.f 0)) (d.toFiltration3 (X.h 0)) = -norm2 (X.f 0) ^ 2) :
    d.CancelsOnSteps X := by
  refine box_eq_zero_of_norm_eq_inner_le ?_ ?_
  · rw [EquivariantDimensionMap.toFiltration3, EquivariantDimensionMap.toFiltration3, norm_toFiltration,
      norm_toFiltration, (norm_inner_dist_of_box_eq_zero X.of_equiv2).1]
  · rw [h, EquivariantDimensionMap.toFiltration3, norm_toFiltration]
end Images

inductive CoordinateGenerator : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty CoordinateGenerator := ⟨.adj 0⟩
theorem exists_enumeration_infinitely_often : ∃ τ : ℕ → CoordinateGenerator, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat CoordinateGenerator
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨k.pair m, Nat.right_le_pair k m, by simp only [Nat.unpair_pair]⟩

structure CompatibleSystem (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : AdmissibleData K (finitaryGL p)
  G : ℕ → EquivariantFiltrationPair O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, Compatible3 (G i) (G j)
section Snoc
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {G : ℕ → EquivariantFiltrationPair a}
    {n : ℕ} {W : EquivariantFiltrationPair a}
def extendFamily (G : ℕ → EquivariantFiltrationPair a) (n : ℕ) (W : EquivariantFiltrationPair a) (i : ℕ) :
    EquivariantFiltrationPair a := if i ≤ n then G i else W
theorem extendFamily_of_le {i : ℕ} (h : i ≤ n) : extendFamily G n W i = G i := ite_eq_left h
theorem extendFamily_succ : extendFamily G n W (n + 1) = W := ite_eq_right n.not_succ_le_self
theorem compatible_extendFamily (h : ∀ i ≤ n, ∀ j ≤ n, Compatible3 (G i) (G j)) (hW : ∀ i ≤ n, Compatible3 (G i) W) (i j : ℕ) :
    Compatible3 (extendFamily G n W i) (extendFamily G n W j) := by
  unfold extendFamily
  split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.compatible_refl]
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def ExtensionRequirement {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} (G : ℕ →
    EquivariantFiltrationPair a) (n : ℕ) : CoordinateGenerator → Prop
  | .comb i j s t => i ≤ n → j ≤ n → IsCompatibleDecomposition ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → IsExtremalWitness (G i) (G (n + 1))
private theorem exists_extension_of_valid {n : ℕ} (S : CompatibleSystem K p n) (W : EquivariantFiltrationPair S.O.a)
    (hW : ∀ i ≤ n, Compatible3 (S.G i) W) (t : CoordinateGenerator)
    (h : ExtensionRequirement (extendFamily S.G n W) n t) :
    ∃ (T : CompatibleSystem K p (n + 1)) (d : EquivariantDimensionMap S.O.a T.O.a), (∀ i ≤ n,
        d.AffineCompatible (S.G i) (T.G i)) ∧ ExtensionRequirement T.G n t :=
  ⟨⟨S.O, extendFamily S.G n W, fun i _ j _ => compatible_extendFamily S.compat hW i j⟩, (EquivariantEmbedding.refl2 _).pushforward2,
    fun i hi => by simp only [extendFamily_of_le hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem CompatibleSystem.exists_power_series_correction {n : ℕ} (S : CompatibleSystem K p n) (t : CoordinateGenerator) :
    ∃ (T : CompatibleSystem K p (n + 1)) (d : EquivariantDimensionMap S.O.a T.O.a), (∀ i ≤ n,
        d.AffineCompatible (S.G i) (T.G i)) ∧ ExtensionRequirement T.G n t := by
  have idle : ∀ i ≤ n, Compatible3 (S.G i) (S.G 0) := fun i hi => S.compat i hi 0 n.zero_le
  cases t with
  | comb i j s t =>
    by_cases h : i ≤ n ∧ j ≤ n
    · have hs := is_sum_box ((S.compat i h.1 j h.2).smul s t)
      have left : ∀ (c : ℝ≥0), ∀ k ≤ n, ∀ l ≤ n, Compatible3 (c • S.G k) (S.G l) := fun c k hk l hl => by
        simpa only [EquivariantFiltrationPair.one_smul3] using (S.compat k hk l hl).smul c 1
      refine exists_extension_of_valid S _ (fun k hk => (hs.realizations_compatible (left _ i h.1 k hk)
          (left _ j h.2 k hk)).symm) _ fun hi hj => ?_
      rwa [extendFamily_of_le hi, extendFamily_of_le hj, extendFamily_succ]
    · exact exists_extension_of_valid S _ idle _ fun hi hj => absurd ⟨hi, hj⟩ h
  | adj i =>
    by_cases h : i ≤ n
    · obtain ⟨O', d, G', P, hExtend, hP, hExtendSpec⟩ := exists_compatible_extension2 S.O (fun k : Set.Iic n => S.G k)
        (fun k l => S.compat k k.2 l l.2) ⟨i, h⟩
      obtain ⟨G, hG⟩ : ∃ G : ℕ → EquivariantFiltrationPair O'.a, ∀ k : Set.Iic n, G' k = G k :=
        ⟨fun k => if hk : k ≤ n then G' ⟨k, hk⟩ else P, fun k => by simp [show k.1 ≤ n from k.2]⟩
      simp only [hG] at hExtend hP hExtendSpec
      have hc : ∀ k ≤ n, ∀ l ≤ n, Compatible3 (G k) (G l) := fun k hk l hl =>
        ((hExtend ⟨k, hk⟩).realizations_compatible (hExtend ⟨l, hl⟩) (S.compat k hk l hl)).1
      refine ⟨⟨O', extendFamily G n P, fun k _ l _ => compatible_extendFamily hc (fun k hk => hP ⟨k, hk⟩) k l⟩, d, fun k hk => ?_,
        fun _ => ?_⟩
      · simp only [extendFamily_of_le hk]
        exact hExtend ⟨k, hk⟩
      · change IsExtremalWitness (extendFamily G n P i) (extendFamily G n P (n + 1))
        rwa [extendFamily_of_le h, extendFamily_succ]
    · exact exists_extension_of_valid S _ idle _ fun hi => absurd hi h

end AuxiliaryTheory.PrimeCoordinates.CompatibleExtension
