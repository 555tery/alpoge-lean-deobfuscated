/- Reading edition
Develops radius and comparison estimates for compatibility data, bounds matrix valuations
by pairwise sums, and constructs tagged matrix ranks with exponential scaling through
ultrafilter limits.
-/

module

public import P.Auxiliary.E.ExponentialWeightedTensorValuations
public import P.Auxiliary.M.MatrixRankModelsAndRayInfima
import P.Auxiliary.T.TaggedMatrixLimits
import P.Auxiliary.T.TaggedRankDualityAndScaling

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace Compatibility
section
set_option linter.unusedSectionVars false
theorem radius_nonneg (e : Compatibility A) : 0 ≤ e.radius2 := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_le_radius (e : Compatibility A) (l) : ‖e.d l‖ ≤ e.radius2 :=
  le_ciSup (f := fun l => ‖e.d l‖) (Finite.bddAbove_range _) l
theorem radius_mul (e : Compatibility A) (e' : Compatibility B) : (e.mul e').radius2 = max e.radius2 e'.radius2 := by
  refine le_antisymm (Real.iSup_le ?_ (le_max_of_le_left e.radius_nonneg)) (max_le ?_ ?_)
  · rintro (l | l)
    exacts [le_max_of_le_left (e.norm_le_radius l), le_max_of_le_right (e'.norm_le_radius l)]
  · exact Real.iSup_le (fun l => (e.mul e').norm_le_radius (.inl l)) (radius_nonneg _)
  · exact Real.iSup_le (fun l => (e.mul e').norm_le_radius (.inr l)) (radius_nonneg _)
theorem radius_stack_le_sum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, Compatibility (A p)) :
    (stack e).radius2 ≤ ∑ p, (e p).radius2 := by
  have h0 (p) : 0 ≤ (e p).radius2 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => le_trans ?_ (single_le_sum (fun p _ => h0 p) (mem_univ l.1)))
    (sum_nonneg fun p _ => h0 p)
  exact le_ciSup (f := fun l' => ‖(e l.1).d l'‖) (Finite.bddAbove_range _) l.2
theorem radius_scale (e : Compatibility A) {t : ℝ} (ht : 0 ≤ t) : (e.scale_transfer_props t).radius2 = t * e.radius2 :=
  Eq.symm ((Real.mul_iSup_of_nonneg ht _).trans (iSup_congr fun l => (norm_smul_of_nonneg ht (e.d l)).symm))
theorem radius_reflect (e : Compatibility A) : e.reflect2.radius2 = e.radius2 :=
  iSup_congr fun l => show ‖reflectY (e.d l)‖ = ‖e.d l‖ by simp [reflectY, EuclideanSpace.norm_eq]
omit [Fintype A] in
theorem Reaches.refl2 (e : Compatibility A) : e.Reaches e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem Reaches.trans {e e' e'' : Compatibility A} (h : e.Reaches e') (h' : e'.Reaches e'') : e.Reaches e'' :=
    Relation.ReflTransGen.trans h h'
theorem Reaches.of_local_factorization {e e' : Compatibility A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.UpperStack z ≤ e'.UpperStack fun l => r l (z (h l))) : e.Reaches e' :=
  (Loc.of_weighted_pullback _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
    (prod_mem_local_kernel_monoid _ fun l _ => DependsOnLabel.mem_hom_iff_intertwines (z := e.d l) fun _ _ _ _ hx _ =>
        congrArg (f l) (hx l rfl)) hT hw).commutant_bound_of_pow_sub hn
theorem Reaches.comap2 {e e' : Compatibility A} (h : e.Reaches e') (f : B → A) : (e.comap2 f).Reaches (e'.comap2 f) :=
  h.lift (Compatibility.comap2 · f) fun _ _ ho hl => ⟨ho, hl.comap2 f⟩
theorem Reaches.up {e e' : Compatibility A} (h : e.Reaches e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).Reaches (e'.up c') :=
  (h.lift (Compatibility.up · c) fun _ _ ho hl => ⟨ho,
      hl.up le_rfl⟩).trans (((Loc.refl2 e').up hc).commutant_bound_of_pow_sub (DirectionsIncluded.refl2 e'))
theorem Reaches.mul {e e' : Compatibility A} {f f' : Compatibility B} (h : e.Reaches e') (h' : f.Reaches f') :
    (e.mul f).Reaches (e'.mul f') :=
  (h.lift (Compatibility.mul · f) fun _ _ ho hl => ⟨ho.mul (DirectionsIncluded.refl2 f), hl.mul (Loc.refl2 f)⟩).trans
    (h'.lift e'.mul fun _ _ ho hl => ⟨(DirectionsIncluded.refl2 e').mul ho, (Loc.refl2 e').mul hl⟩)
theorem Reaches.reflect2 {e e' : Compatibility A} (h : e.Reaches e') : e.reflect2.Reaches e'.reflect2 :=
  h.lift Compatibility.reflect2 fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg reflectY h).trans reflect_plane_zero)
    fun ⟨l', h⟩ => ⟨l', congrArg reflectY h⟩, hl.reflect2⟩
theorem Reaches.scale_transfer_props {e e' : Compatibility A} (h : e.Reaches e') {t : ℝ} (ht : 0 ≤ t) :
    (e.scale_transfer_props t).Reaches (e'.scale_transfer_props t) :=
  h.lift (Compatibility.scale_transfer_props · t) fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h =>
      (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, hl.scale_transfer_props ht⟩

private theorem eqv_identity_of_indicator (e : Compatibility A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.UpperStack x =
    0) (φ : (∀ l, e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = ratIndicator (φ x = ω)) : e.IsBasis2 := by
  have hp (ω : A) (z) : (basis2 A).T ω z = ratIndicator (z () = ω) := (ite_eq_rat_indicator_mul 1).trans (mul_one _)
  have hp' (z) : (basis2 A).UpperStack z = 0 := (add_zero _).trans sum_const_zero
  constructor
  · exact (Loc.of_weighted_pullback (e' := basis2 A) (fun x _ => φ x) (fun _ _ _ h => congrArg φ (funext fun l => h l (hd l)))
      (fun _ => 1) (const_mem_local_kernel_monoid 1) (fun ω x => (hT ω x).trans ((one_mul _).trans (hp ω fun _ => φ x)).symm)
      fun _ x _ => ((hw x).trans (hp' _).symm).le).commutant_bound_of_pow_sub fun l => Or.inl (hd l)
  · exact (Loc.of_weighted_pullback (e := basis2 A) (fun x => φ.symm (x ())) (fun l _ _ h => by rw [h () (hd l).symm])
      (fun _ => 1) (const_mem_local_kernel_monoid 1) (fun ω x => by rw [hT, one_mul, φ.apply_symm_apply (x ())]; exact hp ω x)
      fun _ x _ => by rw [hw, hp']).commutant_bound_of_pow_sub fun _ => Or.inl rfl

theorem identity_mul_eqv_identity : ((basis2 A).mul (basis2 B)).IsBasis2 := by
  refine eqv_identity_of_indicator _ (by rintro (l | l) <;> rfl) (fun x => (upper_stack_mul ..).trans (by simp [UpperStack, basis2]))
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) fun _ => p.2,
      fun x => funext (by rintro (l | l) <;> rfl), fun _ => rfl⟩ fun ω x => ?_
  refine (congrArg₂ (· * ·) (ite_eq_rat_indicator_mul 1) (ite_eq_rat_indicator_mul 1)).trans ?_
  rw [mul_one, mul_one, ← rat_indicator_and]
  exact congrArg ratIndicator (propext ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
theorem identity_stack_eqv_identity {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (stack fun p => basis2 (A p)).IsBasis2 := by
  refine eqv_identity_of_indicator _ (fun _ => rfl) (fun x => (upper_stack_stack ..).trans (by simp [UpperStack, basis2]))
    ⟨fun x p => x ⟨p, ()⟩, fun ω l => ω l.1, fun _ => rfl, fun _ => rfl⟩ fun ω x => ?_
  refine (prod_congr rfl fun p _ => (ite_eq_rat_indicator_mul 1).trans (mul_one _)).trans ((rat_indicator_forall _).symm.trans ?_)
  exact congrArg ratIndicator (propext funext_iff.symm)
theorem identity_reflect_eqv_identity : (basis2 A).reflect2.IsBasis2 :=
  eqv_identity_of_indicator _ (fun _ => reflect_plane_zero) (fun _ => (add_zero _).trans sum_const_zero) (Equiv.funUnique Unit A)
    fun _ _ => (ite_eq_rat_indicator_mul 1).trans (mul_one _)
theorem identity_scale_eqv_identity (t : ℝ) : ((basis2 A).scale_transfer_props t).IsBasis2 :=
  eqv_identity_of_indicator _ (fun _ => smul_zero t) (fun _ => (upper_stack_scale ..).trans (by simp [UpperStack, basis2]))
    (Equiv.funUnique Unit A) fun _ _ => (ite_eq_rat_indicator_mul 1).trans (mul_one _)
end
end Compatibility

theorem pair_mono {s : ℝ} {t t' u u' : Compatibility A} (h : t.Reaches t') (h' : u.Reaches u') : (pair2 s t u).Reaches (pair2 s t' u') :=
  (kernel_pair_mono h h' _).up _
theorem matrix_pair_mono {s : ℝ} {b b' : κ → Compatibility A} {a a' : ι → Compatibility A} (h : ∀ k, (b k).Reaches (b' k))
    (h' : ∀ i, (a i).Reaches (a' i)) (m : Matrix κ ι ℚ) : (matrixPair s b a m).Reaches (matrixPair s b' a' m) :=
  (kernel_pair_mono (Compatibility.matrix_block_mono2 h) (Compatibility.matrix_block_mono2 h') _).up _
theorem ex_matrix_pair_comap_equiv (e : B ≃ A) (s G : ℝ) (b : κ → Compatibility A) (a : ι → Compatibility A) (m : Matrix κ ι ℚ) :
    (matrixPair s (fun k => (b k).comap2 e) (fun i => (a i).comap2 e) m).ex F G = (matrixPair s b a m).ex F G := by
  classical
  refine congrArg (WeightedTensor.ex F G) (congrArg₂ WeightedTensor.up ?_ (by rw [Fintype.card_congr e]))
  refine kernel_pair_comap s (Compatibility.matrixBlock b) (Compatibility.matrixBlock a) (Prod.map id e) (Prod.map id e) fun f => ?_
  refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
    Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  exact congrArg (· * _) (if_congr e.injective.eq_iff.symm rfl rfl)
theorem ex_unit_matrix_eq_pair (s G : ℝ) (t u : Compatibility A) :
    (matrixPair s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (pair2 s t u).ex F G := by
  refine WeightedTensor.ex_eq_of_mutual_reachability F G ?_ ?_
  · convert matrix_pair_single_reaches_pair (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () () 1
    ext
    simp
  · convert pair_reaches_matrix_pair_single_one (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()
    ext
    simp
theorem ex_identity_pair_eq_one [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (pair2 s (Compatibility.basis2 A) (Compatibility.basis2 A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → EuclideanPlane := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hT (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) * (if c' = α then 1 else 0) =
      if c = c' then 1 else 0 := by simp [eq_comm]
  have hU (z : Unit ⊕ Unit → A) : (WeightedTensor.scaleParameter A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 := by
    refine if_congr ⟨fun h => h _ _, fun h => ?_⟩ rfl rfl
    rintro (l | l) (l' | l')
    exacts [rfl, h, h.symm, rfl]
  have hw (z) : (WeightedTensor.scaleParameter A y).UpperStack z = 0 := (add_zero _).trans sum_const_zero
  have hw' (k z) : (contract2 s (Compatibility.basis2 A) (Compatibility.basis2 A) k).UpperStack z = 0 :=
    (kernel_pair_upper_stack ..).trans (by simp [Compatibility.UpperStack, Compatibility.basis2])
  have h0 : (WeightedTensor.scaleParameter A y).T ≠ 0 := fun h =>
    one_ne_zero (((hU _).trans (ite_eq_left rfl)).symm.trans (congrFun h fun _ => Classical.arbitrary A))
  have hV : Flat.halfSupportIntegral y = s := by
    rw [halfSupport_congr_range y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), halfSupport_pair]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [pair2, WeightedTensor.ex_up, WeightedTensor.ex_eq_of_mutual_reachability F G (b :=
      WeightedTensor.scaleParameter A y), WeightedTensor.ex, ite_eq_right h0, WeightedTensor.value_diagonal,
      hV, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero]
  · refine WeightedTensor.Reaches.of_local_factorization id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ =>
      id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw' _ z).trans (hw _).symm).le
    rw [prod_const_one, one_mul]
    exact Eq.symm ((hU _).trans (hT _ _).symm)
  · refine WeightedTensor.Reaches.of_local_factorization id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ =>
      id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw z).trans (hw' _ _).symm).le
    rw [prod_const_one, one_mul]
    exact (hU _).trans (hT _ _).symm
theorem ex_matrix_pair_scale (hF : F.PositivelyHomogeneous) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ →
    Compatibility A) (a : ι → Compatibility A)
    (m : Matrix κ ι ℚ) : (matrixPair (t * s) (fun k => (b k).scale_transfer_props t) (fun i =>
        (a i).scale_transfer_props t) m).ex F (t * G) =
      (matrixPair s b a m).ex F G := by
  refine Eq.trans (congrArg (WeightedTensor.ex F (t * G)) ?_) (WeightedTensor.ex_scale F hF (matrixPair s b a m) ht)
  have h {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (matrixPair s b a m).withGeometry y w c = (matrixPair s b a m).withGeometry y' w' c' := by rw [hy, hw, hc]
  refine h (funext ?_) (funext ?_) ?_
  · have e : (!₂[0, t * s] : EuclideanPlane) = t • !₂[0, s] := by
      ext i
      fin_cases i <;> simp
    rintro ((_ | l) | (_ | l))
    · exact (congrArg₂ (· + ·) (smul_zero t).symm e).trans (smul_add ..).symm
    · exact (congrArg _ e).trans (smul_add ..).symm
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l))
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
  · change 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem reflect_matrix_block (a : ι → Compatibility A) : (Compatibility.matrixBlock a).reflect2 =
    Compatibility.matrixBlock fun i => (a i).reflect2 := by
  simp only [Compatibility.reflect2, Compatibility.matrixBlock]
  congr 1
  funext o
  cases o
  exacts [Compatibility.reflect_plane_zero, rfl]
theorem ex_matrix_pair_reflect_transpose {F F' : Flat} (h : IsVerticalReflection F F') (s G : ℝ) (b : κ →
    Compatibility A) (a : ι → Compatibility A)
    (m : Matrix κ ι ℚ) : (matrixPair s b a m).ex F' G =
      (matrixPair s (fun i => (a i).reflect2) (fun k => (b k).reflect2) m.transpose).ex F G := by
  classical
  rw [matrixPair, matrixPair, WeightedTensor.ex_up, WeightedTensor.ex_up, WeightedTensor.ex_eq_reflected_ex h,
      reflect_kernel_pair, kernel_pair_ex_swap, neg_neg, reflect_matrix_block, reflect_matrix_block]
  congr 3
  exact funext₂ fun α β => if_congr eq_comm rfl rfl
theorem ex_matrix_pair_le_sum_pairs {s R G : ℝ} (hs : 0 ≤ s) (b : κ → Compatibility A) (a : ι → Compatibility A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).radius2 ≤ R) (ha : ∀ i, (a i).radius2 ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (matrixPair s b a m).ex F G ≤ ∑ k, ∑ i, (pair2 s (b k) (a i)).ex F G :=
  matrix_pair_ex_le_sum_pair_ex F b a hs m hR (fun k l => ((b k).norm_le_radius l).trans (hb k))
    (fun i l => ((a i).norm_le_radius l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem exists_eigen_rank_ultralimit (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, Compatibility (𝒜 σ)) (t : R →
    ∀ σ, Compatibility (𝒜 σ))
    (hu : VanishingRadius (𝒰 : Filter S) u) (ht : VanishingRadius (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (pair2 s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : TaggedMatrixRank C R, ConvergesToForm F 𝒰 s u t r ∧ r.IsEigen := by
  refine TaggedMatrixLimits.exists_eigen_of_tagged_limits hs hu ht (fun b a m => (exists_ultrafilter_limit 𝒰 fun σ =>
      (TaggedMatrixLimits.scaledGermValuation s u t b a m σ).ex F s).toNNReal)
    fun b a m => ?_
  obtain ⟨B, hB⟩ := TaggedMatrixLimits.eventually_abs_ex_le_of_pair_bounds hs hu ht hb b a m
  have h := tendsto_ultrafilterLimit_of_bounded 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto' h fun _ => WeightedTensor.ex_nonneg ..)]

theorem ConvergesToForm.one2 {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Compatibility (𝒜 σ)} {t : R →
    ∀ σ, Compatibility (𝒜 σ)} {r : TaggedMatrixRank C R}
    (h : ConvergesToForm F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (pair2 s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.one2 ⟨k, 0⟩ ⟨c, 0⟩)) :=
  (h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1).congr fun σ => by simp [ex_unit_matrix_eq_pair, pair_ex_up]

theorem ConvergesToForm.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, Compatibility (𝒜 σ)} {t t' : R →
    ∀ σ, Compatibility (𝒜 σ)}
    {r : TaggedMatrixRank C R} (h : ConvergesToForm F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : ConvergesToForm F 𝒰 s u' t' r := by
  have _ := hs
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ hσ hσ'
  exact WeightedTensor.ex_eq_of_mutual_reachability F s (matrix_pair_mono (fun k => (hσ' k).1.up le_rfl) (fun i => (hσ i).1.up le_rfl) m)
    (matrix_pair_mono (fun k => (hσ' k).2.up le_rfl) (fun i => (hσ i).2.up le_rfl) m)

def Tag.mapLattice {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem ConvergesToForm.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Compatibility (𝒜 σ)} {t : R →
    ∀ σ, Compatibility (𝒜 σ)} {r : TaggedMatrixRank C R}
    (h : ConvergesToForm F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    ConvergesToForm F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.mapLattice f) (Tag.mapLattice g)) :=
  fun b a m => h (Tag.map g ∘ b) (Tag.map f ∘ a) m

theorem ConvergesToForm.reflect2 {F F' : Flat} (hm : IsVerticalReflection F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Compatibility (𝒜 σ)}
    {t : R → ∀ σ, Compatibility (𝒜 σ)} {r : TaggedMatrixRank C R} (h : ConvergesToForm F 𝒰 s u t r) :
    ConvergesToForm F' 𝒰 s (fun k σ => (t k σ).reflect2) (fun c σ => (u c σ).reflect2) r.reflect2 := by
  intro ι κ _ _ b a m
  rw [OrderedMatrixRank.dual_rank_apply]
  refine (h (Tag.neg2 ∘ a) (Tag.neg2 ∘ b) m.transpose).congr fun σ => ?_
  rw [ex_matrix_pair_reflect_transpose hm]
  simp only [TaggedRankDuality.dual_up, Compatibility.reflect_reflect2, Function.comp, Tag.neg2, mul_neg, neg_neg]

end AuxiliaryTheory.PlanarValuation
