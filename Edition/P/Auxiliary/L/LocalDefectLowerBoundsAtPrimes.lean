/- Reading edition
Constructs shifted local points at each prime from a filtration and proves lower bounds
for local transport defects under divisibility hypotheses, then sums them with log weights
into a global lower bound.
-/

module

public import P.Auxiliary.S.SymmetricPowerJetAndSectionSpaces
public import P.Auxiliary.P.PrimeDivisorsAndCodimensionProfiles
import P.Auxiliary.S.SignedRelativeDistanceAndGrowth
import P.Auxiliary.F.FiltrationMomentsAndIndicators
import P.Auxiliary.B.BlockDiagonalActionsOnStacks

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open ArithmeticModel SubmoduleModel.Sub Matrix Closed2

theorem heightAt_sub_volume_le {T : Closed2} {S n : T.toSubmoduleModel.Sub Unit} (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) :
    T.heightAt S n - T.toMeasuredLattice.volume3 n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  have ho : T.o ∈ T.L Unit := LatticeMetric.origin_mem_L2
  have lim := (tendsto_heightAt hS hn).sub (tendsto_heightAt hS ho)
  rw [heightAt_origin hS, sub_zero] at lim
  refine le_of_tendsto (lim.sub_const _) ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  obtain ⟨hNMem, hnφ⟩ := mem_and_eq_volume_diff hS hn φ
  obtain ⟨hOMem, hVolumeDiff2⟩ := mem_and_eq_volume_diff hS ho φ
  have le : S ≤ T.scale2 (-φ) S := (shift_zero hS.1).ge.trans (shift_antitone (neg_nonpos.2 hφ) hS.1)
  have h₁ := T.rel_sup_le T.o (n ⊔ S) (T.scale2 (-φ) S)
  rw [sup_assoc, sup_eq_right.2 le] at h₁
  have h₂ := ENNReal.toReal_mono (LatticeMetric.rel_ne_top (T.closure3 _ ho)
    ((mem_lattice_iff_rel_ne_top ((T.C _).sup_mem (T.closure3 _ hn) hS.1)).2
      (ne_top_of_le_ne_top (T.fin _ hn).2 (T.rel_anti_right _ le_sup_left)))) h₁
  have h₃ := stepIndex_eq_volume_sub hOMem hNMem
  have h₄ : 0 ≤ (T.rel (n ⊔ T.scale2 (-φ) S) (T.o ⊔ T.scale2 (-φ) S)).toReal := ENNReal.toReal_nonneg
  rw [hnφ, hVolumeDiff2, MeasuredLattice.height_origin]
  simp only [stepIndex, SubmoduleModel.Sub.pow_unit] at h₃ ⊢
  linarith

variable {A : ArithmeticModel} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def localShiftPoint (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toSubmoduleModel.Sub Unit :=
  (A.pl ℓ).T.scale2 (q * (R₀ - j)) ((A.pl ℓ).lubMap ((q : ℝ≥0) • y)).pt.1

theorem localShiftPoint_mem (q j : ℕ) : localShiftPoint ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := shift_mem_lattice _ ((A.pl ℓ).lubMap _).pt.2

theorem heightAt_localShiftPoint (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.heightAt (A.placeImage ℓ S) (localShiftPoint ℓ q y R₀ j) - (A.pl ℓ).T.toMeasuredLattice.volume3
        (localShiftPoint ℓ q y R₀ j) =
      A.localHeight ℓ S ((A.pl ℓ).nu2 ((q : ℝ≥0) • y)) + q * ((1 - FiniteRankModel.size2 S) * (R₀ - j - y.mean2)) := by
  have hν := ((A.pl ℓ).nu2 ((q : ℝ≥0) • y)).pt.2
  have e : localShiftPoint ℓ q y R₀ j = (A.pl ℓ).T.scale2 (-(-(q * (R₀ - j - y.mean2)))) ((A.pl ℓ).nu2 ((q : ℝ≥0) • y)).pt.1 := by
    rw [IndexSet.center_pt, ← shift_add5 _ _ ((A.pl ℓ).T.closure3 _ ((A.pl ℓ).lubMap _).pt.2), Filtration2.degree_smul, localShiftPoint]
    congr 1
    push_cast
    ring
  have volume3 : (A.pl ℓ).T.toMeasuredLattice.volume3 ((A.pl ℓ).nu2 ((q : ℝ≥0) • y)).pt.1 = 0 := ((A.pl ℓ).center_properties _ y).2.1
  rw [e, heightAt_shift (A.pure2 ℓ S).1 hν, volume_shift _ hν, volume3, (A.pure2 ℓ S).2, localHeight, Fintype.card_unit]
  push_cast
  ring

theorem scaled_step_le_localShiftPoint (hy : A.isFiniteBasic y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j :
    ℕ} {w : ℤ} (hw : u ^ (i - j) ∣ w) :
    (A.placeImage ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤ localShiftPoint ℓ (padicValInt ℓ u) y R₀ j := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  set q := padicValInt ℓ u with hq
  have hq₀ : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 fun h => by
    simp [hq, padicValInt.eq_zero_iff, ℓ.2.ne_one, hu, hℓ] at h
  have hC := (A.pure2 ℓ (y.step (R₀ - i))).1.1
  obtain ⟨w, rfl⟩ := hw
  have val : padicValInt ℓ (u ^ (i - j)) = (i - j) * q := by
    rw [padicValInt, Int.natAbs_pow, padicValNat.pow, hq, padicValInt]
  have h₂ : (q : ℝ) * (R₀ - j) + -(q * (R₀ - i)) ≤ ((i - j) * q : ℕ) := by
    have : (i : ℝ) ≤ (i - j : ℕ) + j := by exact_mod_cast le_tsub_add
    have := mul_le_mul_of_nonneg_left this q.cast_nonneg
    push_cast
    linarith
  have h₃ := ((A.pl ℓ).lubMapSpec _ (hy.smul q).1).1 ⟨q * (R₀ - i), rfl⟩
  simp only [Filtration2.smul_step_of_ne_zero hq₀, NNReal.coe_natCast, ← A.embeddingEq] at h₃
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hq₀)] at h₃
  rw [mul_comm, mul_smul]
  refine (map_smul_matrix_le _ _ _).trans (le_trans ?_
    ((shift_le_shift_iff _ ((A.pl ℓ).T.tensorPow_mem _ _ hC) ((A.pl ℓ).T.closure3 _ ((A.pl ℓ).lubMap _).pt.2)).2 h₃))
  rw [← shift_add5 _ _ hC, A.shiftOverlap ℓ _ hC _ (pow_ne_zero _ hu), val]
  exact shift_antitone h₂ hC

theorem mem_frobeniusLift_component {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x} (hx :
    x ∈ (A.placeImage ℓ (LocalModels.productSub U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.placeImage ℓ (U j)).1 := by
  rw [lift_sigmaTensor] at hx
  exact mem_comap_coordinateMatrix.1 (mem_finset_inf.1 hx j (Finset.mem_univ j))

theorem frobeniusLift_nodeIndex_eq_map {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.placeImage ℓ (branchSpace (intMatrixCast ℚ g) y R₀ e) = (A.placeImage ℓ (scalar_descends y R₀ e)).map
        (LocalModels.symPowMatrix g e) := by
  have split : LocalModels.symPowMatrix g.adjugate e * LocalModels.symPowMatrix g e = 1 := by
    rw [← LocalModels.symPowMatrix_mul, mul_adjugate, hg, one_smul, LocalModels.symPowMatrix_one]
  rw [← lift_map_of_left_inverse ℓ split, branchSpace]
  exact congrArg (fun t => A.placeImage ℓ (SubmoduleModel.Sub.map t _)) (LocalModels.map_symPowMatrix (Int.castRingHom ℚ) g e).symm

variable (d : DegreeTheory A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ} {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem local_defect_lower_bound (hΓ : A.Generated Γ) (hy : A.isFiniteBasic y) (hz : A.isFiniteBasic z) (hR :
    LocalModels.IsIntegerStep z R₁) (hg : g.det = 1)
    (le : Γ ≤ branchSpace (intMatrixCast ℚ g) y R₀ e)
    (top : commutant_bound_of_pow_sub (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (blockSum2 Γ
        (LocalModels.jetStepSpace z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * LocalModels.symPowMatrix g e) j i) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).nu2 ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, codimProfile z R₁ j * (R₀ - j - y.mean2) ≤
      A.localDefect ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (blockSum2 Γ (LocalModels.jetStepSpace z R₁)) := by
  have fin := extendedLocalDefect_ne_top ℓ (d.summable (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) _
    (generated_direct_sum hΓ (generated_sigma_tensor fun j : Fin (2 * R₁) => hz.2 (R₁ - j))))
  have image : (A.placeImage ℓ Γ).map r ≤ (A.placeImage ℓ (scalar_descends y R₀ e)).map (r * LocalModels.symPowMatrix g e) := by
    rw [← SubmoduleModel.Sub.map_map2, ← frobeniusLift_nodeIndex_eq_map ℓ hg]
    exact map_mono2 r ((A.placeImage ℓ).mono le)
  have coords := (A.pl ℓ).T.sum_rel_le_rel_pow (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => localShiftPoint ℓ (padicValInt ℓ u) y R₀ j ⊔ A.placeImage ℓ (z.step (R₁ - j)))
    (X := (A.placeImage ℓ Γ).map r ⊔ A.placeImage ℓ (LocalModels.jetStepSpace z R₁)) fun x hx j => by
      obtain ⟨f, hf, s, hs, rfl⟩ := mem_sup2.1 hx
      obtain ⟨c, hc, rfl⟩ := image hf
      exact mem_sup2.2 ⟨_, arithmeticAction_mem_of_terms j (mem_frobeniusLift_component ℓ hc) fun i =>
          scaled_step_le_localShiftPoint ℓ hy hu hℓ (dvd j i), _,
        mem_frobeniusLift_component ℓ hs j, rfl⟩
  have tau : A.localMapDefect ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (blockSum2 Γ (LocalModels.jetStepSpace z R₁)) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow _) ((A.placeImage ℓ Γ).map r ⊔ A.placeImage ℓ (LocalModels.jetStepSpace z R₁)) := by
    rw [localMapDefect, show SubmoduleModel.Sub.map _ _ = _ from top, lift_top2, A.blockSum3, map_blockSum_fromCols,
        SubmoduleModel.Sub.map_one2]
  rw [← tau] at coords
  rw [local_b_eq_sum_height ℓ hR _ ((A.pl ℓ).center_properties _ y).2.1, sum_Ioc_eq_sum_fin R₁ fun a =>
      A.localHeight ℓ (z.step a) _, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine le_trans ?_ (ENNReal.toReal_mono fin coords)
  rw [ENNReal.toReal_sum fun j hj => ne_top_of_le_ne_top fin
    ((Finset.single_le_sum (fun _ _ => zero_le) hj).trans coords)]
  exact Finset.sum_le_sum fun j _ => (heightAt_localShiftPoint ℓ _ j _).ge.trans
    (heightAt_sub_volume_le (A.pure2 ℓ _).1 (localShiftPoint_mem ℓ _ _))

theorem global_defect_lower_bound (hΓ : A.Generated Γ) (hy : A.isFiniteBasic y) (hz : A.isFiniteBasic z) (hR :
    LocalModels.IsIntegerStep z R₁) (hg : g.det = 1)
    (le : Γ ≤ branchSpace (intMatrixCast ℚ g) y R₀ e)
    (top : commutant_bound_of_pow_sub (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (blockSum2 Γ
        (LocalModels.jetStepSpace z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * LocalModels.symPowMatrix g e) j i) :
    A.auxiliary_structure_of_components u z y + Real.log u * ∑ j, codimProfile z R₁ j * (R₀ - j - y.mean2) ≤
        ∑ ℓ ∈ primeDivisors u, Real.log ℓ *
      A.localDefect ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ)) (blockSum2 Γ (LocalModels.jetStepSpace z R₁)) := by
  rw [localization_eq_sum_primes hu, ← sum_log_padicVal_eq_log hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [localValuationPairing, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (local_defect_lower_bound ℓ d hΓ hy hz hR hg le top (Int.natCast_ne_zero.2 hu) dvd
    (Int.natCast_dvd_natCast.2 ((mem_primeDivisors hu).1 hℓ))) (Real.log_natCast_nonneg _)

end FourPointHeights
end AuxiliaryTheory
