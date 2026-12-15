/- Reading edition
Combines tower-growth inequalities for depth, size and level functions with size
comparisons and determinant identities to assemble a local germ from a transcendence basis
and derive the main germ statement.
-/

import P.Arithmetic.E.ExplicitGrowthAndCutoffReductions
import P.Arithmetic.N.NormalizedPlaceNormLaws

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AtlasAssembly ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps Real
open ArithmeticCore.Complete2 Height
open ArithmeticCore.UniformSelection.PolyNorms (Small2)

namespace GermAssembly

private theorem lt_two_pow2 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem size_mono39 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem tower_two_eq_two_pow_two_pow (x : ℕ) : expTower 2 x = 2 ^ 2 ^ x := rfl

private theorem succ_le_depth (g : ℕ) : g + 1 ≤ depth g := by
  have h : g + 1 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    have h1 : g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [depth, tower_two_eq_two_pow_two_pow]
  generalize 10 ^ 24 * (g + 2) ^ 2 = y at h
  exact h.trans ((lt_two_pow2 y).le.trans (lt_two_pow2 _).le)

private theorem le_size_depth (g : ℕ) : g ≤ size (depth g) := by
  have h := succ_le_depth g
  unfold size
  generalize depth g = D at h ⊢
  exact (by omega : g ≤ D).trans ((lt_two_pow2 D).le.trans (lt_two_pow2 _).le)

private theorem add_cube_le_tower (D c : ℕ) (hc : 1 ≤ c) : D + c ^ 3 ≤ 2 ^ (2 ^ 2 ^ (D + c ^ 2) + 1) := by
  have hcBound3 : c ≤ c ^ 2 := by nlinarith
  have hDAux2 : D ≤ D * c := Nat.le_mul_of_pos_right _ hc
  have h0 : D + c ^ 3 ≤ (D + c ^ 2) * c := by nlinarith
  generalize hm : D + c ^ 2 = m at h0
  have h1 : D + c ^ 3 ≤ m * m := h0.trans (Nat.mul_le_mul_left _ (by omega))
  have h2 : m * m < 2 ^ (m + m) := by rw [pow_add]; exact Nat.mul_self_lt_mul_self (lt_two_pow2 m)
  have h3 : m + m ≤ 2 ^ 2 ^ m + 1 := by
    have a := lt_two_pow2 m
    have b : 2 ^ (m + 1) ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right two_pos a
    rw [pow_succ] at b
    omega
  exact h1.trans (h2.le.trans (Nat.pow_le_pow_right two_pos h3))

private theorem depth_add_cut_le_count (g : ℕ) : depth g + endpointCutWeight (g + 1) 3 ≤ count2 g := by
  unfold count2 auxiliarySizeBound2 endpointCutWeight size
  exact add_cube_le_tower _ _ (by omega)

private theorem two_pow_depth_cut_le_level (g : ℕ) : 2 ^ (depth g + endpointCutWeight (g + 1) 2) ≤ auxiliarySizeBound2 g := by
  unfold auxiliarySizeBound2 size
  exact (lt_two_pow2 _).le

private theorem size_pow_le_level (g n : ℕ) (hn : n ≤ g + 1) : (size (depth g) + 2) ^ (n + 3) ≤ auxiliarySizeBound2 g := by
  unfold auxiliarySizeBound2 size endpointCutWeight
  generalize depth g = D
  generalize hc : 1000 * (g + 1 + 1) = c
  have hS : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have hTwoS : 2 ≤ 2 ^ 2 ^ D := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ 2 ^ D := Nat.pow_le_pow_right two_pos hS
  have hb : 2 ^ 2 ^ D + 2 ≤ 2 ^ (2 ^ D + 1) := by rw [pow_succ]; omega
  have hcBound3 : 2 * (g + 4) ≤ 2 ^ c ^ 2 := by
    have h1 : 2 * (g + 4) ≤ c := by omega
    have h2 : c ≤ c ^ 2 := by nlinarith
    exact h1.trans (h2.trans (lt_two_pow2 _).le)
  calc (2 ^ 2 ^ D + 2) ^ (n + 3) ≤ (2 ^ (2 ^ D + 1)) ^ (n + 3) := Nat.pow_le_pow_left hb _
    _ = 2 ^ ((2 ^ D + 1) * (n + 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (D + c ^ 2) := by
      apply Nat.pow_le_pow_right two_pos
      rw [pow_add]
      calc (2 ^ D + 1) * (n + 3) ≤ (2 * 2 ^ D) * (g + 4) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ D * (2 * (g + 4)) := by ring
        _ ≤ 2 ^ D * 2 ^ c ^ 2 := Nat.mul_le_mul_left _ hcBound3

private theorem mul_size_le_two_pow_level (g n : ℕ) (hn : n ≤ g + 1) : n * (size (depth g) + 1) ≤ 2 ^ auxiliarySizeBound2 g := by
  have h := size_pow_le_level g n hn
  generalize size (depth g) = s at h ⊢
  generalize auxiliarySizeBound2 g = β at h ⊢
  have h1 : n ≤ (s + 2) ^ n := (lt_two_pow2 n).le.trans (Nat.pow_le_pow_left (by omega) n)
  have h2 : s + 1 ≤ (s + 2) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  calc n * (s + 1) ≤ (s + 2) ^ n * (s + 2) ^ 3 := Nat.mul_le_mul h1 h2
    _ = (s + 2) ^ (n + 3) := (pow_add _ _ _).symm
    _ ≤ β := h
    _ ≤ 2 ^ β := (lt_two_pow2 β).le

private theorem small_two_iff_bounded {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} : Small2 2 b P ↔ Bounded2 b P :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem bounded_mono223 {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) :
    Bounded2 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem sized_of_alg_of_size {σ K : Type} [CommRing K] {y : σ → K} {f : K} {b L : ℕ} (hb : b ≤ size L)
    (h : AlgOfSize2 b y f) : Sized2 2 L y f :=
  let ⟨H, hH, hB, hWitness⟩ := h
  ⟨H, hH, small_two_iff_bounded.2 (bounded_mono223 hb hB), hWitness⟩

private theorem exceptional_of_not_realizable {F : Type} [Field F] (𝒢 : Germ F) {a L k : ℕ} (hs : 𝒢.s ≤ a) (hLimitEq : a ≤ L)
    (h : ¬ 𝒢.Admissible4 a 2 L k) : Exceptional2 (size (L + endpointCutWeight a k)) (𝒢.z.val ∘ 𝒢.T) := by
  unfold Germ.Admissible4 at h
  push_neg at h
  obtain ⟨H, hH, hS, hWitness⟩ := h hs hLimitEq le_rfl
  exact ⟨H, hH, small_two_iff_bounded.1 hS, hWitness⟩

private theorem place_bound_one {F : Type} [Field F] [NumberField F] (w : IndexSet F) : w.bound 1 = 1 := by
  have h : w.norm (((1 : ℕ+) : ℕ) : F) = 1 := by
    rw [PNat.one_coe, Nat.cast_one]
    have h0 : w.norm (1 : F) ≠ 0 := fun h0 => one_ne_zero ((ProductFormulaProperties.norm_eq_zero_iff2 w 1).1 h0)
    have h1 := ProductFormulaProperties.norm_mul2 w 1 1
    rw [mul_one] at h1
    exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)
  simp only [IndexSet.bound, h, inv_one, max_self]

private theorem val_one2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  unfold RationalPoint2.val
  rw [dif_pos z.A.one_mem]
  exact map_one z.φ

private theorem logJacobianDet_eq (P : Pair) (u : Fin P.n → P.K) : logJacobianDet (fun i => P.shiftDerivation i) u = P.logJacobian2 u := by
  unfold logJacobianDet Pair.logJacobian2
  rw [← Matrix.det_transpose]
  rfl

private theorem log_height_coord_le_log_height2 {F : Type} [Field F] [NumberField F] (P : Pair) (z : RationalPoint2 P.K F) (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight (z.val ∘ P.x) := by
  rw [logHeight₁_eq_logHeight]
  have h : ![z.val (P.x b), 1] = (z.val ∘ P.x) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, val_one2]
  rw [h]
  exact logHeight_comp_le _ _

def germOfTranscendenceBasis (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T)
    {F : Type} [Field F] (z : RationalPoint2 P.K F) (hloc : Main7.InvMemOfValNeZero z) (hRatioBound : Subfield.closure (z.A : Set P.K) = ⊤)
    (hmem : ∀ b, P.x b ∈ z.A) : Germ F where
  K := P.K
  s := P.n
  T := P.x ∘ T
  basis := hT
  D i := P.shiftDerivation i
  dual i j := by
    show P.shiftDerivation i (P.x (T j)) = _
    rw [hD j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  bound28 := hRatioBound
  mem i := hmem (T i)

end GermAssembly

open GermAssembly in
theorem germ_assembly : EffectiveTranscendence.GermAssembly := by
  intro _ hSR hPLe hCe hProdAux e err hGBound2 g P T hFewOpt hBControl hDual3 F _ _ y hy
  obtain ⟨z, hAnalyticAux, hzx, hloc, hRatioBound⟩ := hProdAux P.K F (Fin (P.M + 1)) P.x y P.auxProof hy
  let 𝒢 := germOfTranscendenceBasis P T hFewOpt.1 hDual3 z hloc hRatioBound hAnalyticAux
  have hVal2 : 𝒢.z.val ∘ 𝒢.T = y ∘ T := funext fun i => congrFun hzx (T i)
  have hn : P.n ≤ g + 1 := hFewOpt.2.1
  have hEq3 := succ_le_depth g
  have hDAux2 : depth g ≤ count2 g := (Nat.le_add_right _ _).trans (depth_add_cut_le_count g)
  by_cases hRAux3 : 𝒢.Admissible4 (g + 1) 2 (depth g) 3
  swap
  · left
    obtain ⟨H, hH, hB, hWitness⟩ := exceptional_of_not_realizable 𝒢 hn hEq3 hRAux3
    refine ⟨H, hH, bounded_mono223 ?_ hB, hVal2 ▸ hWitness⟩
    exact (size_mono39 ((depth_add_cut_le_count g).trans (Nat.le_succ _))).trans (Nat.le_add_left _ _)
  by_cases hSizePos2 : 𝒢.Admissible4 (count2 g) 2 (count2 g) 0
  swap
  · left
    obtain ⟨H, hH, hB, hWitness⟩ := exceptional_of_not_realizable 𝒢 (hn.trans (hEq3.trans hDAux2)) le_rfl hSizePos2
    exact ⟨H, hH, bounded_mono223 (Nat.le_add_left _ _) hB, hVal2 ▸ hWitness⟩
  obtain ⟨hfin, hcard⟩ := hCe P.K (Fin P.n) (size (depth g)) (P.x ∘ T) hBControl.2.1
  rw [Fintype.card_fin] at hcard
  have hCardCast := hcard.trans (Nat.pow_le_pow_right two_pos (size_pow_le_level g P.n hn))
  have hreg : ∀ f, AlgOfSize2 (size (depth g)) (P.x ∘ T) f → 𝒢.weightedSimplex 2 (depth g) f := fun f hf =>
    hSR F (Fin (P.M + 1)) 𝒢 (g + 1) 2 (depth g) P.x hRAux3
      (fun b => ⟨hAnalyticAux b, sized_of_alg_of_size (le_size_depth g) (hBControl.2.2.1 b)⟩) P.auxProof f
      (sized_of_alg_of_size le_rfl hf)
  rcases hGBound2 F 𝒢 (g + 1) (g + 1) (depth g) (auxiliarySizeBound2 g) hfin.toFinset hn hRAux3 (two_pow_depth_cut_le_level g)
    (by have h := Set.ncard_eq_toFinset_card _ hfin; rw [h] at hCardCast; exact hCardCast)
    (fun u hu => hreg u ((Set.Finite.mem_toFinset hfin).1 hu)) with hExistsE | hFApplied
  · left
    obtain ⟨H, hH, hB, hWitness⟩ := hExistsE
    exact ⟨H, hH, bounded_mono223 (Nat.le_add_right _ _) hB, hVal2 ▸ hWitness⟩
  right
  refine ⟨z, hzx, ⟨fun f hf => (hreg f hf).1, ?_, ?_⟩⟩
  · intro A B hAB hO w hw
    have hAs : A ⊆ {f | AlgOfSize2 (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inl hx)
    have hBs : B ⊆ {f | AlgOfSize2 (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inr hx)
    letI := (hfin.subset hAs).fintype
    letI := (hfin.subset hBs).fintype
    have hMemA : Fintype.card A ≤ 2 ^ auxiliarySizeBound2 g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hAs hfin).trans hCardCast
    have hB3 : Fintype.card B ≤ 2 ^ auxiliarySizeBound2 g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hBs hfin).trans hCardCast
    have hCount2 : Fintype.card A + Fintype.card B ≤ count2 g := by
      have : count2 g = 2 ^ auxiliarySizeBound2 g + 2 ^ auxiliarySizeBound2 g := by rw [count2, pow_succ]; ring
      omega
    have hWeightedSimplex : ∀ x, AlgOfSize2 (size (depth g)) (P.x ∘ T) x → 𝒢.weightedSimplex 2 (count2 g) x := fun x hx =>
      ⟨(hreg x hx).1, sized_of_alg_of_size (size_mono39 hDAux2) hx⟩
    obtain ⟨j, -, hj⟩ := hPLe F A B 𝒢 (count2 g) (count2 g) (fun x => (x : P.K)) (fun x => (x : P.K)) hSizePos2 hCount2
      (fun i => hWeightedSimplex i.1 (hAs i.2)) (fun j => hWeightedSimplex j.1 (hBs j.2))
      (fun O hOrbit2 => let ⟨b, hb, h1⟩ := hO O hOrbit2; ⟨⟨b, hb⟩, h1⟩) w 1
      (fun i => (hw i.1 i.2).trans (place_bound_one w).ge)
    exact ⟨j.1, j.2, hj⟩
  · intro N' ℓ hℓ hw
    have hF := hFApplied N' ℓ hℓ fun w => by
      obtain ⟨u, ⟨hu, hIndexJ⟩, hle⟩ := hw w
      have hJ' : logJacobianDet 𝒢.D u = P.logJacobian2 u := logJacobianDet_eq P u
      refine ⟨u, fun i => Finset.mem_coe.2 ((Set.Finite.mem_toFinset hfin).2 (hu i)), ?_, ?_⟩
      · rw [hJ']; exact hIndexJ
      · rw [hJ']; exact hle
    have key : (1 / 2 ^ auxiliarySizeBound2 g : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
        1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
      show (1 / 2 ^ auxiliarySizeBound2 g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ _
      have hHNonneg : 0 ≤ logHeight (z.val ∘ P.x) := logHeight_nonneg _
      have hsum : ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ P.n * logHeight (z.val ∘ P.x) := by
        calc _ ≤ ∑ _i : Fin P.n, logHeight (z.val ∘ P.x) := Finset.sum_le_sum fun i _ => log_height_coord_le_log_height2 P z (T i)
          _ = P.n * logHeight (z.val ∘ P.x) := by simp
      have hnb : (P.n : ℝ) * ((size (depth g) : ℝ) + 1) ≤ 2 ^ auxiliarySizeBound2 g := by
        have h := Nat.cast_le (α := ℝ) |>.2 (mul_size_le_two_pow_level g P.n hn)
        rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
      have h2 : (0 : ℝ) < 2 ^ auxiliarySizeBound2 g := by positivity
      have hs1 : (0 : ℝ) < (size (depth g) : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) (size (depth g))
        linarith
      calc (1 / 2 ^ auxiliarySizeBound2 g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i)))
          ≤ 1 / 2 ^ auxiliarySizeBound2 g * (P.n * logHeight (z.val ∘ P.x)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ h2 hs1]
          calc (P.n : ℝ) * logHeight (z.val ∘ P.x) * ((size (depth g) : ℝ) + 1)
              = logHeight (z.val ∘ P.x) * ((P.n : ℝ) * ((size (depth g) : ℝ) + 1)) := by ring
            _ ≤ logHeight (z.val ∘ P.x) * 2 ^ auxiliarySizeBound2 g := mul_le_mul_of_nonneg_left hnb hHNonneg
    exact hF.trans (add_le_add (add_le_add key le_rfl) le_rfl)

end ArithmeticCore.EffectiveTranscendence
