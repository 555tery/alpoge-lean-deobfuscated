/- Reading edition
Extends coordinates using a rational basis of the number field, identifies the resulting
logarithmic Jacobian, and bounds the increase in specialised height.
-/

module
public import P.Vojta.P.PairHeightConjectureReduction
public import P.Consequences.U.UniformCoefficientAndPlaceEstimates
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalDerivativeReduction
open NumberField Module Height ArithmeticCore.V

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {K : Type} [Field K] [CharZero K] [Algebra k K]

namespace RationalFrame

theorem rat_derivation_algebra_map_eq_zero (D : Derivation ℚ K K) (c : k) : D (algebraMap k K c) = 0 :=
  FieldDerivations.derivation_eq_zero_of_isAlgebraic D (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap

end RationalFrame

def restrictScalarsRatEquiv : Derivation k K K ≃ₗ[K] Derivation ℚ K K where
  toFun D := D.restrictScalars ℚ
  invFun D :=
    { toFun := fun c => D c
      map_add' := fun a b => map_add D a b
      map_smul' := fun e c => by
        simp only [Algebra.smul_def, Derivation.leibniz, RationalFrame.rat_derivation_algebra_map_eq_zero, smul_zero, add_zero,
          RingHom.id_apply, smul_eq_mul, Algebra.algebraMap_self, mul_zero]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := fun a b => D.leibniz a b }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Derivation.ext fun _ => rfl
  right_inv _ := Derivation.ext fun _ => rfl

@[simp] theorem restrict_scalars_rat_equiv_apply (D : Derivation k K K) (x : K) : restrictScalarsRatEquiv D x = D x := rfl

open Classical in
def basisScaledCoords (ξ : Fin (r + 1) → K) (t : Fin ((finrank ℚ k + 1) * (r + 1))) : K :=
  (Fin.cons 1 fun j => algebraMap k K (Module.finBasis ℚ k j) : Fin (finrank ℚ k + 1) → K)
      (finProdFinEquiv.symm t).1 *
    if ξ (finProdFinEquiv.symm t).2 = 0 then 1 else ξ (finProdFinEquiv.symm t).2

namespace RationalFrame

def basisWithOne (k : Type) [Field k] [NumberField k] : Fin (finrank ℚ k + 1) → k :=
  Fin.cons 1 fun j => Module.finBasis ℚ k j

theorem mapped_basis_with_one_apply (j : Fin (finrank ℚ k + 1)) :
    (Fin.cons 1 fun j => algebraMap k K (Module.finBasis ℚ k j) : Fin (finrank ℚ k + 1) → K) j =
      algebraMap k K (basisWithOne k j) := by
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [basisWithOne]

theorem extended_coords_ne_zero (ξ : Fin (r + 1) → K) (b : Fin ((finrank ℚ k + 1) * (r + 1) + 1)) :
    (Fin.cons 1 (basisScaledCoords ξ) : Fin ((finrank ℚ k + 1) * (r + 1) + 1) → K) b ≠ 0 := by
  refine Fin.cases (by simp) (fun t => ?_) b
  rw [Fin.cons_succ, basisScaledCoords, mapped_basis_with_one_apply]
  refine mul_ne_zero ((map_ne_zero (algebraMap k K)).2 ?_) (by split_ifs with h; exacts [one_ne_zero, h])
  generalize (finProdFinEquiv.symm t).1 = j
  refine Fin.cases (by simp [basisWithOne]) (fun j => ?_) j
  simpa [basisWithOne] using (Module.finBasis ℚ k).ne_zero j

theorem adjoin_extended_coords_eq_top (ξ : Fin (r + 1) → K) {o : Fin (r + 1)} (hXiOne3 : ξ o = 1)
    (hadj : IntermediateField.adjoin k (Set.range ξ) = ⊤) :
    IntermediateField.adjoin ℚ
      (Set.range (Fin.cons 1 (basisScaledCoords ξ) : Fin ((finrank ℚ k + 1) * (r + 1) + 1) → K)) = ⊤ := by
  set S := IntermediateField.adjoin ℚ
    (Set.range (Fin.cons 1 (basisScaledCoords ξ) : Fin ((finrank ℚ k + 1) * (r + 1) + 1) → K))
  have hx : ∀ t, basisScaledCoords ξ t ∈ S := fun t =>
    IntermediateField.subset_adjoin _ _ ⟨t.succ, Fin.cons_succ _ _ _⟩
  have hk : ∀ c : k, algebraMap k K c ∈ S := by
    intro c
    rw [← (Module.finBasis ℚ k).sum_repr c, map_sum]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    refine mul_mem (S.algebraMap_mem _) ?_
    simpa [basisScaledCoords, hXiOne3] using hx (finProdFinEquiv (j.succ, o))
  have hξ : ∀ l, ξ l ∈ S := by
    intro l
    by_cases h : ξ l = 0
    · rw [h]; exact zero_mem S
    · simpa [basisScaledCoords, h] using hx (finProdFinEquiv (0, l))
  let T : IntermediateField k K :=
    { carrier := S
      mul_mem' := fun ha hb => S.mul_mem ha hb
      one_mem' := S.one_mem
      add_mem' := fun ha hb => S.add_mem ha hb
      zero_mem' := S.zero_mem
      algebraMap_mem' := hk
      inv_mem' := fun _ hx => S.inv_mem hx }
  have hT : IntermediateField.adjoin k (Set.range ξ) ≤ T :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨l, rfl⟩; exact hξ l)
  rw [hadj, top_le_iff] at hT
  refine eq_top_iff.2 fun y _ => ?_
  have hy : y ∈ T := hT ▸ IntermediateField.mem_top
  exact hy

end RationalFrame

def rationalFramePair (ξ : Fin (r + 1) → K) (o : Fin (r + 1)) (hXiOne3 : ξ o = 1)
    (hadj : IntermediateField.adjoin k (Set.range ξ) = ⊤) {n : ℕ} (D : Basis (Fin n) K (Derivation k K K)) :
    StatementData.Pair where
  K := K
  M := (finrank ℚ k + 1) * (r + 1)
  x := Fin.cons 1 (basisScaledCoords ξ)
  x_zero := rfl
  x_ne := RationalFrame.extended_coords_ne_zero ξ
  auxProof := RationalFrame.adjoin_extended_coords_eq_top ξ hXiOne3 hadj
  n := n
  shiftDerivation := D.map restrictScalarsRatEquiv
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := MvPolynomial.isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

variable (ξ : Fin (r + 1) → K) (o : Fin (r + 1)) (hXiOne3 : ξ o = 1)
  (hadj : IntermediateField.adjoin k (Set.range ξ) = ⊤) {n : ℕ} (D : Basis (Fin n) K (Derivation k K K))

theorem rational_frame_log_jacobian_eq_det (u : Fin n → K) :
    (rationalFramePair ξ o hXiOne3 hadj D).logJacobian2 u = (Matrix.of fun i j => D j (u i) / u i).det := by
  unfold StatementData.Pair.logJacobian2
  congr 1

namespace RationalFrame

theorem finprod_le_one_of_nonneg_of_le_one3 {α : Type} {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) : ∏ᶠ a, f a ≤ 1 := by
  by_cases h : f.HasFiniteMulSupport
  · rw [finprod_eq_prod f h]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) fun a _ => h1 a
  · rw [finprod_of_not_hasFiniteMulSupport h]

theorem log_height_le_of_place_bounds2 {F : Type} [Field F] [NumberField F] {R : ℕ} (hR : 0 < R) {ι : Type} [Fintype ι]
    [Nonempty ι] (g : ι → F) (hfin : ∀ (w : FinitePlace F) i, w ((R : F) * g i) ≤ 1)
    (hinf : ∀ (v : InfinitePlace F) i, v (g i) ≤ R) :
    logHeight g ≤ 2 * finrank ℚ F * Real.log R := by
  have hRBound : (R : F) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  rw [← logHeight_smul_eq_logHeight g hRBound, logHeight_eq_log_mulHeight]
  by_cases hg : (R : F) • g = 0
  · rw [hg, mulHeight_zero, Real.log_one]
    positivity
  have hbound : mulHeight ((R : F) • g) ≤ (R : ℝ) ^ (2 * finrank ℚ F) := by
    rw [NumberField.mulHeight_eq hg]
    have h1 : ∏ᶠ w : FinitePlace F, ⨆ i, w (((R : F) • g) i) ≤ 1 :=
      finprod_le_one_of_nonneg_of_le_one3 (fun w => Real.iSup_nonneg fun i => apply_nonneg w _)
        fun w => ciSup_le fun i => by simpa [Pi.smul_apply, smul_eq_mul] using hfin w i
    have h2 : ∏ v : InfinitePlace F, (⨆ i, v (((R : F) • g) i)) ^ v.mult ≤
        ∏ v : InfinitePlace F, ((R : ℝ) * R) ^ v.mult :=
      Finset.prod_le_prod₀ (fun v _ => pow_nonneg (Real.iSup_nonneg fun i => apply_nonneg v _) _) fun v _ =>
        pow_le_pow_left₀ (Real.iSup_nonneg fun i => apply_nonneg v _) (ciSup_le fun i => by
          rw [Pi.smul_apply, smul_eq_mul, map_mul, InfinitePlace.map_natCast]
          exact mul_le_mul_of_nonneg_left (hinf v i) (Nat.cast_nonneg R)) _
    calc _ ≤ (∏ v : InfinitePlace F, ((R : ℝ) * R) ^ v.mult) * 1 :=
          mul_le_mul h2 h1 (finprod_nonneg fun w => Real.iSup_nonneg fun i => apply_nonneg w _)
            (Finset.prod_nonneg fun v _ => by positivity)
      _ = _ := by rw [mul_one, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← pow_two, ← pow_mul]
  calc Real.log (mulHeight ((R : F) • g)) ≤ Real.log ((R : ℝ) ^ (2 * finrank ℚ F)) :=
        Real.log_le_log (mulHeight_pos _) hbound
    _ = _ := by rw [Real.log_pow]; push_cast; ring

def baseFieldHom {F : Type} [Field F] (z : RationalPoint2 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

theorem val_one2 {F : Type} [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [RationalPoint2.val, dif_pos z.A.one_mem]
  exact map_one z.φ

theorem val_algebra_map_mul {F : Type} [Field F] (z : RationalPoint2 K F) (hk : ∀ c : k, algebraMap k K c ∈ z.A) (c : k)
    (y : K) : z.val (algebraMap k K c * y) = baseFieldHom z hk c * z.val y := by
  by_cases hy : y ∈ z.A
  · rw [RationalPoint2.val, RationalPoint2.val, dif_pos (z.A.mul_mem (hk c) hy), dif_pos hy]
    exact map_mul z.φ (⟨algebraMap k K c, hk c⟩ : z.A) ⟨y, hy⟩
  · rw [RationalPoint2.val, RationalPoint2.val, dif_neg hy, mul_zero]
    by_cases hc : c = 0
    · rw [hc, map_zero, zero_mul, dif_pos z.A.zero_mem]
      exact map_zero z.φ
    · rw [dif_neg]
      intro h
      apply hy
      have h' := z.A.mul_mem (hk c⁻¹) h
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h'

end RationalFrame

theorem exists_extended_coords_height_bound : ∃ (G : Finset K) (C : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F]
    (z : RationalPoint2 K F), (∀ g ∈ G, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) →
      logHeight (fun i => z.val ((rationalFramePair ξ o hXiOne3 hadj D).x i)) ≤
        logHeight (fun l => z.val (ξ l)) + C (finrank ℚ F) := by
  classical
  obtain ⟨R, hR, hRb⟩ := exists_uniform_coefficient_bound (insert 1 (Finset.univ.image (Module.finBasis ℚ k)))
  refine ⟨∅, fun d => 2 * d * Real.log R, fun F _ _ z _ hk => ?_⟩
  have hc : ∀ j, RationalFrame.basisWithOne k j ∈ insert 1 (Finset.univ.image (Module.finBasis ℚ k)) := fun j =>
    Fin.cases (by simp [RationalFrame.basisWithOne]) (fun j => by simp [RationalFrame.basisWithOne]) j
  let g : Fin (finrank ℚ k + 1) → F := fun j => RationalFrame.baseFieldHom z hk (RationalFrame.basisWithOne k j)
  let f' : Fin (r + 1) → Fin (r + 1) := fun l => if ξ l = 0 then o else l
  let w : Fin (r + 1) → F := fun l => z.val (ξ l)
  have hwo : w o = 1 := by simp only [w, hXiOne3]; exact RationalFrame.val_one2 z
  have hg0 : g 0 = 1 := by simp [g, RationalFrame.basisWithOne]
  have hFixOrigin : f' o = o := by simp [f', hXiOne3]
  have key : (fun i : Fin ((finrank ℚ k + 1) * (r + 1) + 1) => z.val ((rationalFramePair ξ o hXiOne3 hadj D).x i)) =
      (fun a : Fin (finrank ℚ k + 1) × Fin (r + 1) => g a.1 * (w ∘ f') a.2) ∘
        (Fin.cons (0, o) (fun t => finProdFinEquiv.symm t) :
          Fin ((finrank ℚ k + 1) * (r + 1) + 1) → Fin (finrank ℚ k + 1) × Fin (r + 1)) := by
    funext i
    refine Fin.cases ?_ (fun t => ?_) i
    · change z.val 1 = g 0 * w (f' o)
      rw [hFixOrigin, hwo, hg0, RationalFrame.val_one2, mul_one]
    · change z.val (basisScaledCoords ξ t) = g (finProdFinEquiv.symm t).1 * w (f' (finProdFinEquiv.symm t).2)
      unfold basisScaledCoords
      rw [RationalFrame.mapped_basis_with_one_apply, RationalFrame.val_algebra_map_mul z hk]
      congr 1
      simp only [w, f']
      split_ifs with h
      · rw [hXiOne3]
      · rfl
  show logHeight (fun i : Fin ((finrank ℚ k + 1) * (r + 1) + 1) => z.val ((rationalFramePair ξ o hXiOne3 hadj D).x i)) ≤ _
  rw [key]
  have hg : g ≠ 0 := fun h => by simpa [hg0] using congrFun h 0
  have hw : w ∘ f' ≠ 0 := fun h => by simpa [hFixOrigin, hwo] using congrFun h o
  have hgb : logHeight g ≤ 2 * finrank ℚ F * Real.log R :=
    RationalFrame.log_height_le_of_place_bounds2 hR g (fun v j => (hRb F _ _ (hc j)).1 v) fun v j => (hRb F _ _ (hc j)).2 v
  have := logHeight_comp_le (Fin.cons (0, o) (fun t => finProdFinEquiv.symm t) :
    Fin ((finrank ℚ k + 1) * (r + 1) + 1) → Fin (finrank ℚ k + 1) × Fin (r + 1))
    (fun a : Fin (finrank ℚ k + 1) × Fin (r + 1) => g a.1 * (w ∘ f') a.2)
  rw [logHeight_fun_mul_eq hg hw] at this
  have hcomp := logHeight_comp_le f' w
  linarith

end ArithmeticResults.LogCotangent2.LocalDerivativeReduction
