/- Reading edition
Uses linear algebra, derivations and evaluation of theta products to show that when the
index set exceeds (mM²)ᵍ, products of theta sections satisfy a nontrivial holomorphic
linear relation.
-/

module
public import P.AbelianHeights.E.ExtendedChartDerivationVanishing
public import P.AbelianHeights.T.ThetaProductCosetDecomposition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

theorem exists_independent_selection_of_span {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (hSpanTop7 : Submodule.span K (Set.range v) = ⊤) :
    ∃ γ : κ → L, ∀ u : κ → K, ∑ j, u j • v (γ j) = 0 → u = 0 := by
  classical
  obtain ⟨t, ht, hSpanEq, hti⟩ := exists_linearIndependent K (Set.range v)
  let B := Module.Basis.mk hti (by rw [Subtype.range_coe, hSpanEq, hSpanTop7])
  let _ := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card κ = Fintype.card t := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ t := Fintype.equivOfCardEq hcard
  choose γ hγ using fun j => ht (e j).2
  refine ⟨γ, fun u hu => funext fun j => Fintype.linearIndependent_iff.1 (hti.comp e e.injective) u ?_ j⟩
  simpa only [Function.comp_apply, ← hγ] using hu

theorem exists_annihilator_of_span_ne_top {K κ L : Type} [Field K] [Fintype κ] (v : L → κ → K)
    (hSpanTop7 : Submodule.span K (Set.range v) ≠ ⊤) :
    ∃ a : κ → K, a ≠ 0 ∧ ∀ l, ∑ i, a i * v l i = 0 := by
  classical
  obtain ⟨f, hfNeZero, hf⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hSpanTop7) inferInstance
  let a : κ → K := fun i => f fun j => if i = j then 1 else 0
  have hFAsSum : ∀ u : κ → K, f u = ∑ i, a i * u i := fun u => by
    rw [LinearMap.pi_apply_eq_sum_univ f u]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨a, fun ha0 => hfNeZero (LinearMap.ext fun u => ?_), fun l => ?_⟩
  · rw [hFAsSum u, ha0]
    simp
  · rw [← hFAsSum]
    have hm : f (v l) ∈ (Submodule.span K (Set.range v)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨l, rfl⟩)
    rwa [hf, Submodule.mem_bot] at hm

theorem exists_global_relation_of_pointwise {κ L : Type} [Fintype κ] (w : κ → L → SiegelChartAlgebra g)
    (h : ∀ y : siegelChartOpen g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l, ∑ i, c i * (w i l).1 y = 0) :
    ∃ q : κ → SiegelChartAlgebra g, q ≠ 0 ∧ ∀ l, ∑ i, q i * w i l = 0 := by
  classical
  have inj : Function.Injective (algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g))) :=
    IsFractionRing.injective _ _
  by_cases hSpanTop7 : Submodule.span (FractionRing (SiegelChartAlgebra g))
      (Set.range fun l i => algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) (w i l)) = ⊤
  · exfalso
    obtain ⟨γ, hγ⟩ := exists_independent_selection_of_span _ hSpanTop7
    let A : Matrix κ κ (SiegelChartAlgebra g) := Matrix.of fun i j => w i (γ j)
    have hA : A.det ≠ 0 := by
      intro h0
      obtain ⟨u, hu0, hMulVecZero⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      have hsum : ∑ j, algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) (u j) •
          (fun i => algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) (w i (γ j))) = 0 := by
        funext i
        have hi := congrArg (algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g))) (congrFun hMulVecZero i)
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, map_sum, map_mul,
          map_zero] at hi
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hi]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hu := hγ _ hsum
      refine hu0 (funext fun j => inj ?_)
      rw [Pi.zero_apply, map_zero]
      exact congrFun hu j
    obtain ⟨y, hy⟩ : ∃ y : siegelChartOpen g, A.det.1 y ≠ 0 := by
      by_contra hno
      push Not at hno
      refine hA (Subtype.ext ?_)
      funext y
      rw [hno y]
      rfl
    obtain ⟨c, hc, hCoeffRelation⟩ := h y
    have hEvalDetZero : (A.map fun f => f.1 y).det = 0 := by
      refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hc, funext fun j => ?_⟩
      simpa [Matrix.vecMul, dotProduct, A] using hCoeffRelation (γ j)
    have hy' : A.det.1 y = (A.map fun f => f.1 y).det := by
      have := AlgHom.map_det (holomorphicAlgebra.value2 y) A
      rw [AlgHom.mapMatrix_apply] at this
      exact this
    exact hy (hy'.trans hEvalDetZero)
  · obtain ⟨a, ha, hrel⟩ := exists_annihilator_of_span_ne_top _ hSpanTop7
    have hColumnRelation : ∀ l, ∑ i, a i * algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) (w i l) = 0 := hrel
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (SiegelChartAlgebra g)) Finset.univ a
    choose q hq using fun i => hb i (Finset.mem_univ i)
    have hMapBNeZero : algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) (b : SiegelChartAlgebra g) ≠ 0 :=
      (map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero b)
    refine ⟨q, fun hqProp4 => ha (funext fun i => ?_), fun l => inj ?_⟩
    · have hQAtI := hq i
      rw [hqProp4, Pi.zero_apply, map_zero, Algebra.smul_def] at hQAtI
      exact (mul_eq_zero.1 hQAtI.symm).resolve_left hMapBNeZero
    · rw [map_sum, map_zero]
      simp only [map_mul, hq, Algebra.smul_def, mul_assoc]
      rw [← Finset.mul_sum, hColumnRelation l, mul_zero]

theorem derivation_fold_linear_combination {κ : Type} [Fintype κ] (l : List (Fin g)) (a : κ → SiegelChartAlgebra g)
    (G : κ → ExtendedChartAlgebra g) :
    l.foldr (fun j G => normalizedCoordinateDerivation j G) (∑ i, basePullback g (a i) * G i) =
      ∑ i, basePullback g (a i) * l.foldr (fun j G => normalizedCoordinateDerivation j G) (G i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.foldr_cons, ih, map_sum, Derivation.leibniz, fiber_deriv_basePullback, mul_zero,
      add_zero, smul_eq_mul]

theorem derivation_vanish_of_fibre_vanish {G : ExtendedChartAlgebra g} {y : ExtendedSymmetricIndex g → ℂ}
    (hG : ∀ x : extendedChartOpen g, (fun s => x.1 (.inl s)) = y → G.1 x = 0) (j : Fin g) (x : extendedChartOpen g)
    (hx : (fun s => x.1 (.inl s)) = y) : (normalizedCoordinateDerivation j G).1 x = 0 := by
  have hl : ∀ t : ℂ, (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : ExtendedChartIndex g → ℂ) (.inl s)) =
      fun s => x.1 (.inl s) := fun t => funext fun s => by simp
  have hmem : ∀ t : ℂ, x.1 + t • Pi.single (.inr (some j)) 1 ∈ extendedChartOpen g := fun t => by
    show (fun s => (x.1 + t • Pi.single (.inr (some j)) 1 : ExtendedChartIndex g → ℂ) (.inl s)) ∈ siegelChartOpen g
    rw [hl]
    exact x.2
  have hD : (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (Pi.single (.inr (some j)) 1) G).1 x = 0 := by
    refine holomorphicAlgebra.directional_derivation_eq_line_deriv _ G (F := holomorphicAlgebra.extend2 G)
      (fun z => (holomorphicAlgebra.extend_apply2 G z).symm) x ?_
    have hc : (fun t : ℂ => holomorphicAlgebra.extend2 G (x.1 + t • Pi.single (.inr (some j)) 1)) = fun _ => 0 := by
      funext t
      rw [show x.1 + t • Pi.single (.inr (some j)) 1 = (⟨_, hmem t⟩ : extendedChartOpen g).1 from rfl,
        holomorphicAlgebra.extend_apply2]
      refine hG _ ?_
      rw [← hx]
      exact hl t
    rw [hc]
    exact hasDerivAt_const _ _
  show (2 * Real.pi * I : ℂ)⁻¹ * (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) (Pi.single (.inr (some j)) 1) G).1 x = 0
  rw [hD, mul_zero]

theorem eval_prod_thetaSections {M m : ℕ} (β : Fin m → ThetaCharacteristic g M) (x : extendedChartOpen g) :
    holomorphicAlgebra.value2 x (∏ j, scaledThetaGenerator M (β j)) = x.1 (.inr none) ^ m *
      ∏ j, weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k)))
        (β j) := by
  have hθ : ∀ c : ThetaCharacteristic g M, holomorphicAlgebra.value2 x (scaledThetaGenerator M c) = x.1 (.inr none) *
      weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates fun t => x.1 (.inl t)) ((1 : ℂ) • fun k => x.1 (.inr (some k))) c :=
    fun _ => rfl
  rw [map_prod]
  simp only [hθ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem exists_relation_of_card_gt {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {κ : Type} [Fintype κ]
    (hκ : (m * M ^ 2) ^ g < Fintype.card κ) (β : κ → Fin m → ThetaCharacteristic g M) :
    ∃ q : κ → SiegelChartAlgebra g, q ≠ 0 ∧ ∑ i, basePullback g (q i) * ∏ j, scaledThetaGenerator M (β i j) = 0 := by
  classical
  have hFoldRelation : ∀ (a : κ → SiegelChartAlgebra g) (l : List (Fin g)),
      restrictToChart g (l.foldr (fun j G => normalizedCoordinateDerivation j G)
        (∑ i, basePullback g (a i) * ∏ j, scaledThetaGenerator M (β i j))) =
        ∑ i, a i * restrictToChart g (l.foldr (fun j G => normalizedCoordinateDerivation j G) (∏ j, scaledThetaGenerator M (β i j))) := by
    intro a l
    rw [derivation_fold_linear_combination, map_sum]
    simp only [map_mul, restrict_basePullback]
  have hPointwiseDependence : ∀ y : siegelChartOpen g, ∃ c : κ → ℂ, c ≠ 0 ∧ ∀ l : List (Fin g), ∑ i, c i *
      (restrictToChart g (l.foldr (fun j G => normalizedCoordinateDerivation j G) (∏ j, scaledThetaGenerator M (β i j)))).1 y = 0 := by
    intro y
    have hτ : sourceSiegel (symmetricMatrixOfCoordinates y.1) := y.2
    choose lc hlc using fun i => theta_product_coset_decomposition hM hm hτ (β i)
    have hLcDependent : ¬ LinearIndependent ℂ lc := by
      intro hli
      have h1 := hli.fintype_card_le_finrank
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hLcDependent
    have hcu : ∀ u, ∑ i, c i * lc i u = 0 := fun u => by
      simpa [Finset.sum_apply] using congrFun hc u
    refine ⟨c, fun h => hi₀ (by simp [h]), fun l => ?_⟩
    have hH : ∀ x : extendedChartOpen g, (fun s => x.1 (.inl s)) = y.1 →
        (∑ i, basePullback g (algebraMap ℂ (SiegelChartAlgebra g) (c i)) * ∏ j, scaledThetaGenerator M (β i j)).1 x = 0 := by
      intro x hx
      have hWitness : ∀ G : ExtendedChartAlgebra g, G.1 x = holomorphicAlgebra.value2 x G := fun _ => rfl
      have ha : ∀ i, holomorphicAlgebra.value2 x (basePullback g (algebraMap ℂ (SiegelChartAlgebra g) (c i))) = c i := fun _ => rfl
      rw [hWitness, map_sum]
      simp only [map_mul, ha, eval_prod_thetaSections]
      rw [hx]
      simp only [hlc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h2 := congrArg (fun s => x.1 (.inr none) ^ m * s *
        weightedCosetThetaSum 0 (m * M) ((m : ℂ)⁻¹ • symmetricMatrixOfCoordinates y.1) (fun j => ((u j : ℕ) : ℝ) / M)
          ((1 : ℂ) • fun k => x.1 (.inr (some k)))) (hcu u)
      simp only [zero_mul, mul_zero, Finset.mul_sum, Finset.sum_mul] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hD : ∀ l : List (Fin g), ∀ x : extendedChartOpen g, (fun s => x.1 (.inl s)) = y.1 →
        (l.foldr (fun j G => normalizedCoordinateDerivation j G)
          (∑ i, basePullback g (algebraMap ℂ (SiegelChartAlgebra g) (c i)) * ∏ j, scaledThetaGenerator M (β i j))).1 x = 0 := by
      intro l
      induction l with
      | nil => exact hH
      | cons j l ih => exact derivation_vanish_of_fibre_vanish ih j
    have h1 : (restrictToChart g (l.foldr (fun j G => normalizedCoordinateDerivation j G)
        (∑ i, basePullback g (algebraMap ℂ (SiegelChartAlgebra g) (c i)) * ∏ j, scaledThetaGenerator M (β i j)))).1 y = 0 :=
      hD l ⟨Sum.elim y.1 fun t => t.elim (y.1 none) fun _ => 0, y.2⟩ rfl
    have hWitness : ∀ G : SiegelChartAlgebra g, G.1 y = holomorphicAlgebra.value2 y G := fun _ => rfl
    rw [hFoldRelation, hWitness, map_sum] at h1
    simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  obtain ⟨q, hqProp4, hq⟩ := exists_global_relation_of_pointwise _ hPointwiseDependence
  refine ⟨q, hqProp4, eq_zero_of_homogeneous_words_vanish (m := m) ?_ fun l => ?_⟩
  · intro x x' hxx'
    have hl : (fun s => x.1 (.inl s)) = fun s => x'.1 (.inl s) := funext fun s => hxx' _ (by simp)
    have hz : (fun k => x.1 (.inr (some k))) = fun k => x'.1 (.inr (some k)) :=
      funext fun k => hxx' _ (by simp)
    have hWitness : ∀ (z : extendedChartOpen g) (G : ExtendedChartAlgebra g), G.1 z = holomorphicAlgebra.value2 z G := fun _ _ => rfl
    have hb : ∀ (z : extendedChartOpen g) (G : SiegelChartAlgebra g),
        holomorphicAlgebra.value2 z (basePullback g G) = holomorphicAlgebra.extend2 G fun s => z.1 (.inl s) :=
      fun z G => (holomorphicAlgebra.extend_apply2 G ⟨_, z.2⟩).symm
    rw [hWitness x, hWitness x', map_sum, map_sum]
    simp only [map_mul, hb, eval_prod_thetaSections]
    rw [hl, hz, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [hFoldRelation]
    exact hq l

end ArithmeticCore.AbelianHeights2
