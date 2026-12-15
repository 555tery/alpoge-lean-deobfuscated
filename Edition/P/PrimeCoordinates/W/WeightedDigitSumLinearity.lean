/- Reading edition
Studies weighted digit sums of p-adic digit vectors, showing invariance under invertible
digit combinations, additivity in weights with orthogonal gram splitting, and that
truncated weights yield a splitting structure.
-/

module

public import P.PrimeCoordinates.G.GeneralPositionPartitionSplitting
public import P.PrimeCoordinates.D.DigitSumInvarianceAndShiftBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace

section Prod
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
def vectorTimesRow (x : (SampleDomain → Γ) → W.M.F) (y : (SampleDomain → Δ) → W.M.F) (e : SampleDomain → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem nondegenerate_prod_components {e : SampleDomain → Γ × Δ} (he : Uniform2 e) :
    Uniform2 (Prod.fst ∘ e) ∧ Uniform2 (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) := nondegenerate_pair_iff.1 he

variable [W.IsDense]
theorem inFixedPolar_box_of_symmetric {x : (SampleDomain → Γ) → W.M.F} {y : (SampleDomain → Δ) → W.M.F} (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) {e : SampleDomain → Γ}
    {e' : SampleDomain → Δ} (he : Uniform2 (pair2 e e')) : InFixedPolar (x e ⊞₂ y e') :=
  let ⟨u, u', i⟩ := nondegenerate_pair_iff.1 he
  (invariantPart_and_polar_box_of_indep i (hx.outputNode e u) (hx.eqv.perm_apply_eq_of_fixes_torsion u) (hy.eqv.perm_apply_eq_of_fixes_torsion u')).2 (hy.outputNode e' u')
omit [W.IsDense] in
theorem fixed_box_of_eqv {x : (SampleDomain → Γ) → W.M.F} {y : (SampleDomain → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {e : SampleDomain → Γ}
    {e' : SampleDomain → Δ} (he : Uniform2 (pair2 e e')) : Invariant2 (pair2 e e') (x e ⊞₂ y e') :=
  let ⟨u, u', _⟩ := nondegenerate_pair_iff.1 he
  (stabilizer_fixed_closed_subcone _).1.box _ ((hx.perm_apply_eq_of_fixes_torsion u).mono (fst_factors_through_pair e e')) _ ((hy.perm_apply_eq_of_fixes_torsion u').mono (snd_factors_through_pair e e'))

theorem symmetric_vectorTimesRow {x : (SampleDomain → Γ) → W.M.F} {y : (SampleDomain → Δ) → W.M.F} (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) : EquivariantPolarFamily (vectorTimesRow x y) where
  eqv g e he := by
    rw [vectorTimesRow, smul_box2, hx.eqv g _ (nondegenerate_prod_components he).1, hy.eqv g _ (nondegenerate_prod_components he).2.1]; rfl
  outputNode e he := inFixedPolar_box_of_symmetric hx hy he
omit [W.IsDense] in
theorem symmetric_smul {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (c : ℝ≥0) : EquivariantPolarFamily fun e => c • x e where
  eqv g e he := by rw [smul_comm, hx.eqv g e he]
  outputNode e he := (hx.outputNode e he).smul c

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem le_vectorTimesRow {x x' : (SampleDomain → Γ) → W.M.F} {y y' : (SampleDomain → Δ) → W.M.F} (hx : EquivariantPolarFamily x) (hx' : EquivariantPolarFamily x') (hy : Eqv y)
    (hy' : Eqv y') (h : Le x x') (h' : Le y y') : Le (vectorTimesRow x y) (vectorTimesRow x' y') := by
  have box_box_comm : ∀ e e', Uniform2 (pair2 e e') → vectorTimesRow x y e ⊞₂ vectorTimesRow x' y' e' =
      (x (Prod.fst ∘ e) ⊞₂ x' (Prod.fst ∘ e')) ⊞₂ (y (Prod.snd ∘ e) ⊞₂ y' (Prod.snd ∘ e')) ∧
      Uniform2 (pair2 (Prod.fst ∘ e) (Prod.fst ∘ e')) ∧ Uniform2 (pair2 (Prod.snd ∘ e) (Prod.snd ∘ e')) := fun e e' he => by
    obtain ⟨u, u', i⟩ := nondegenerate_prod_components (he.comp (uniform_fibers_equiv (Equiv.prodProdProdComm Γ Δ Γ Δ)))
    change Uniform2 (pair2 (Prod.fst ∘ e) (Prod.fst ∘ e')) at u
    change Uniform2 (pair2 (Prod.snd ∘ e) (Prod.snd ∘ e')) at u'
    exact ⟨(indep_product_formulas i (hx.outputNode _ (nondegenerate_prod_components u).1) (hx'.outputNode _ (nondegenerate_prod_components u).2.1) (inFixedPolar_box_of_symmetric hx hx' u)
      ((hx.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_prod_components u).1).mono (determined_comp _ _)) ((hx'.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_prod_components u).2.1).mono (determined_comp _ _))
      ((hy.perm_apply_eq_of_fixes_torsion (nondegenerate_prod_components u').1).mono (determined_comp _ _))
      ((hy'.perm_apply_eq_of_fixes_torsion (nondegenerate_prod_components u').2.1).mono (determined_comp _ _))).2.2, u, u'⟩
  intro e e' he
  obtain ⟨u, u', i⟩ := nondegenerate_pair_iff.1 he
  have sh := Indep.shearMatrix u i fun z => Equiv.addRight z
  obtain ⟨e₂, u₁, hBoxSecond⟩ := box_box_comm e e' he
  rw [e₂, (box_box_comm (fun ω => e ω + e' ω) e' (nondegenerate_pair_iff.2 ⟨sh.1, u', sh.2⟩)).1, ← h _ _ u₁, ← h' _ _ hBoxSecond]
  rfl

theorem ThetaSplitting.vectorTimesRow {θ : ℝ≥0} {M P : (SampleDomain → Γ) → W.M.F} {M' P' : (SampleDomain → Δ) → W.M.F} (h : ThetaSplitting θ M P)
    (h' : ThetaSplitting θ M' P') : ThetaSplitting θ (vectorTimesRow M M') (vectorTimesRow P P') := by
  have top : ∀ e : SampleDomain → Γ × Δ, Uniform2 e → DigitPartitions.vectorTimesRow (fun e => θ • partitionValue W e) (fun e => θ • partitionValue W e) e = θ • partitionValue W e :=
    fun e he => by rw [DigitPartitions.vectorTimesRow, ← smul_box, ← (partitionElement_pair_of_indep (nondegenerate_prod_components he).2.2).1]; rfl
  refine ⟨symmetric_vectorTimesRow h.equivariantM h'.equivariantM, symmetric_vectorTimesRow h.goodPrimeCount h'.goodPrimeCount, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · obtain ⟨u, u', i⟩ := nondegenerate_prod_components he
    rw [← top e he, DigitPartitions.vectorTimesRow, DigitPartitions.vectorTimesRow, DigitPartitions.vectorTimesRow, ← h.sum _ u, ← h'.sum _ u']
    exact (indep_product_formulas i (h.goodPrimeCount.outputNode _ u) (h.equivariantM.outputNode _ u) (h.sum _ u ▸ (polar_partitionElement u.1).smul θ) (h.goodPrimeCount.eqv.perm_apply_eq_of_fixes_torsion u)
      (h.equivariantM.eqv.perm_apply_eq_of_fixes_torsion u) (h'.goodPrimeCount.eqv.perm_apply_eq_of_fixes_torsion u') (h'.equivariantM.eqv.perm_apply_eq_of_fixes_torsion u')).2.2
  · beta_reduce
    rw [← top e' (nondegenerate_prod_components he).2.1]
    exact le_vectorTimesRow h.equivariantM (symmetric_smul partition_equivariant_polar θ) h'.equivariantM.eqv (symmetric_smul partition_equivariant_polar θ).eqv h.le h'.le e e' he
  · rw [DigitPartitions.vectorTimesRow, DigitPartitions.vectorTimesRow, ← h.neg _ (nondegenerate_prod_components he).1, ← h'.neg _ (nondegenerate_prod_components he).2.1]; rfl
end Prod

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}
def digitsEquiv (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (digits_bijective n)
def bracket2 (c c' : ZMod p) (L L' : SampleDomain → ZMod (p ^ n)) : SampleDomain → ZMod (p ^ n) := fun ω =>
  (digitsEquiv p n).symm (c • digitsEquiv p n (L ω) + c' • digitsEquiv p n (L' ω))

theorem slot_compression_digit_equiv_symm (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) : slotCompression p i ((digitsEquiv p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((digitsEquiv p n).apply_symm_apply v) ⟨i, hi⟩
theorem slot_digitLinearCombo (c c' : ZMod p) (L L' : SampleDomain → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    slotCompression p i ∘ bracket2 c c' L L' = fun ω => c * slotCompression p i (L ω) + c' * slotCompression p i (L' ω) :=
  funext fun _ => slot_compression_digit_equiv_symm _ hi
theorem nondegenerate_combo_pair {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) :
    Uniform2 (pair2 (bracket2 c c' L L') L') :=
  nondegenerate_comp_bijective h (f := fun x => ((digitsEquiv p n).symm (c • digitsEquiv p n x.1 + c' • digitsEquiv p n x.2), x.2))
    (Finite.injective_iff_bijective.1 fun x y e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      replace e₂ : x.2 = y.2 := e₂
      have e₃ := (digitsEquiv p n).symm.injective e₁
      rw [e₂, add_left_inj] at e₃
      exact Prod.ext ((digitsEquiv p n).injective (smul_right_injective _ hc e₃)) e₂)
theorem nondegenerate_pair_swap {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : SampleDomain → Γ} {e' : SampleDomain → Δ} (h : Uniform2 (pair2 e e')) :
    Uniform2 (pair2 e' e) := nondegenerate_comp_bijective h Prod.swap_bijective
theorem nondegenerate_slot_pair {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) {i : ℕ} (hi : i < n) :
    Uniform2 (pair2 (slotCompression p i ∘ L) (slotCompression p i ∘ L')) :=
  let ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 h
  nondegenerate_pair_iff.2 ⟨u.comp (balanced_digit hi), u'.comp (balanced_digit hi), ind.mono (determined_comp _ _) (determined_comp _ _)⟩
theorem nondegenerate_fin_two {Γ : Type} [Fintype Γ] {e e' : SampleDomain → Γ} (h : Uniform2 (pair2 e e')) :
    Uniform2 fun ω (α : Fin 2) => ![e, e'] α ω := by
  convert h.comp (uniform_fibers_equiv (finTwoArrowEquiv Γ).symm) using 2 with ω
  funext α
  fin_cases α <;> rfl

variable [W.IsDense] (D : WeightedSupportSystem W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0} {L L' : SampleDomain → ZMod (p ^ n)}
theorem weightedSupport_combo_eq {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : SampleDomain → ZMod p} (he : Uniform2 (pair2 e e')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : D.fibre_interp_indicator_eq_box_add γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.fibre_interp_indicator_eq_box_add γ' e' = D.fibre_interp_indicator_eq_box_add γ e ⊞₂ D.fibre_interp_indicator_eq_box_add γ' e' := by
  obtain ⟨u, u', i⟩ := nondegenerate_pair_iff.1 he
  have sh := Indep.shearMatrix u i fun _ => Equiv.mulLeft₀ c hc
  have := (D.le hγ hγ' h).shift_nsmul (D.eqv γ hγ) (D.eqv γ' hγ') c'.val (nondegenerate_pair_iff.2 ⟨sh.1, u', sh.2⟩)
  simpa [D.scaleParameter hγ u hc] using this

theorem weighted_digit_sum_pair_eq_box_sum (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i)) (h : Uniform2 (pair2 L L')) :
    weightedDigitConeSum D n γ L ⊞₂ weightedDigitConeSum D n γ' L' =
      coneSum (Finset.range n) fun i => D.fibre_interp_indicator_eq_box_add (γ i) (slotCompression p i ∘ L) ⊞₂ D.fibre_interp_indicator_eq_box_add (γ' i) (slotCompression p i ∘ L') := by
  have u := h.comp (uniform_fibers_equiv (((digitsEquiv p n).prodCongr (digitsEquiv p n)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm))
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (σ := Fin n ⊕ Fin n)
    (E := Sum.elim (fun i => slotCompression p i ∘ L) fun i => slotCompression p i ∘ L') (by
      convert u using 2 with ω
      funext α
      cases α <;> rfl)
  exact finsetBoxSum_box flat (fun i hi => mem _ (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i))
    fun i hi => mem _ (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)

theorem weighted_digit_sum_combo_eq (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : Uniform2 (pair2 L L')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : weightedDigitConeSum D n γ (bracket2 c c' L L') ⊞₂ weightedDigitConeSum D n γ' L' = weightedDigitConeSum D n γ L ⊞₂ weightedDigitConeSum D n γ' L' := by
  rw [weighted_digit_sum_pair_eq_box_sum D hγ hγ' h, weighted_digit_sum_pair_eq_box_sum D hγ hγ' (nondegenerate_combo_pair hc c' h)]
  refine finsetBoxSum_congr fun i hi => ?_
  rw [slot_digitLinearCombo c c' L L' (Finset.mem_range.1 hi)]
  exact weightedSupport_combo_eq D (hγ i) (hγ' i) (hle i) (nondegenerate_slot_pair h (Finset.mem_range.1 hi)) hc c'

theorem weighted_digit_sum_congr (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : Uniform2 L) : weightedDigitConeSum D n γ L = weightedDigitConeSum D n γ' L := by
  refine finsetBoxSum_congr fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (balanced_digit (Finset.mem_range.1 hi))) ?_
  filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae D.m from D.measure_finite_support_mass.2.1] with μ hμ using h i (Finset.mem_range.1 hi) μ hμ

theorem weightedDigitSum_single {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : Uniform2 L) :
    weightedDigitConeSum D n (fun i => if i = m then a else 0) L = D.fibre_interp_indicator_eq_box_add a (slotCompression p m ∘ L) := by
  rw [weightedDigitConeSum, finsetBoxSum_eq_single (Finset.mem_range.2 hm) fun i hi hINe => by
    rw [ite_eq_right hINe, D.topPath (hL.comp (balanced_digit (Finset.mem_range.1 hi)))], ite_eq_left rfl]

theorem weighted_digit_sum_zero (hL : Uniform2 L) : weightedDigitConeSum D n 0 L = 0 :=
  finsetBoxSum_eq_zero fun _ hi => D.topPath (hL.comp (balanced_digit (Finset.mem_range.1 hi)))

theorem weighted_digit_sum_const (θ : ℝ≥0) (hL : Uniform2 L) : weightedDigitConeSum D n (fun _ _ => θ) L = θ • partitionValue W L := by
  have one : ∀ _ : ℕ, isAdmissibleWeight p 1 := fun _ => isAdmissibleWeight.const 1
  rw [← weighted_digit_sum_one (D := D) hL, ← (weighted_digit_sum_linear_and_gram one one θ hL).2.1]
  congr 1
  funext i μ
  simp

theorem weighted_digit_sum_add_split (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i)) (hδ : ∀ i, isAdmissibleWeight p (δ i))
    (hDiffPos : ∀ i, isAdmissibleWeight p (δ' i)) (h : Uniform2 (pair2 L L')) :
    weightedDigitConeSum D n (γ + δ) L ⊞₂ weightedDigitConeSum D n (γ' + δ') L' =
      (weightedDigitConeSum D n γ L ⊞₂ weightedDigitConeSum D n γ' L') ⊞₂ (weightedDigitConeSum D n δ L ⊞₂ weightedDigitConeSum D n δ' L') ∧
    pairing2 (weightedDigitConeSum D n γ L ⊞₂ weightedDigitConeSum D n γ' L') (weightedDigitConeSum D n δ L ⊞₂ weightedDigitConeSum D n δ' L') =
      pairing2 (weightedDigitConeSum D n γ L) (weightedDigitConeSum D n δ L) + pairing2 (weightedDigitConeSum D n γ' L') (weightedDigitConeSum D n δ' L') := by
  obtain ⟨u, u', i⟩ := nondegenerate_pair_iff.1 h
  have e := (weighted_digit_sum_linear_and_gram (D := D) hγ hδ 1 u).1
  have := indep_product_formulas i ((weighted_digit_sum_symmetric hγ).outputNode L u) ((weighted_digit_sum_symmetric hδ).outputNode L u)
    (e ▸ (weighted_digit_sum_symmetric (γ := γ + δ) fun i => (hγ i).add (hδ i)).outputNode L u) ((weighted_digit_sum_symmetric (D := D) hγ).eqv.perm_apply_eq_of_fixes_torsion u)
    ((weighted_digit_sum_symmetric (D := D) hδ).eqv.perm_apply_eq_of_fixes_torsion u) ((weighted_digit_sum_symmetric (D := D) hγ').eqv.perm_apply_eq_of_fixes_torsion u') ((weighted_digit_sum_symmetric (D := D) hDiffPos).eqv.perm_apply_eq_of_fixes_torsion u')
  exact ⟨by rw [this.2.2, e, (weighted_digit_sum_linear_and_gram hγ' hDiffPos 1 u').1], this.2.1⟩

def digitVectorSum (D : WeightedSupportSystem W) (γ : ℕ → ℝ → ℝ≥0) (e : SampleDomain → Fin n → ZMod p) : W.M.F := weightedDigitConeSum D n γ ((digitsEquiv p n).symm ∘ e)

theorem symmetric_digitVectorSum (hγ : ∀ i, isAdmissibleWeight p (γ i)) : EquivariantPolarFamily (digitVectorSum (n := n) D γ) :=
  ⟨(weighted_digit_sum_symmetric hγ).eqv.comp (uniform_fibers_equiv _), fun _ he => (weighted_digit_sum_symmetric hγ).outputNode _ (he.comp (uniform_fibers_equiv _))⟩

theorem splitting_digitVectorSum (hγ : ∀ i, isAdmissibleWeight p (γ i)) (θ : ℝ≥0) :
    ThetaSplitting θ (digitVectorSum (n := n) D (γ ⊓ fun _ _ => θ)) (digitVectorSum D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, isAdmissibleWeight p ((γ ⊓ fun _ _ => θ) i) := fun i => (hγ i).min measurable_const
  have hP : ∀ i, isAdmissibleWeight p (((fun _ _ => θ) - γ : ℕ → ℝ → ℝ≥0) i) := fun i => (isAdmissibleWeight.const θ).sub2 (hγ i).1
  have top : ∀ e : SampleDomain → Fin n → ZMod p, Uniform2 e → weightedDigitConeSum D n (fun _ _ => θ) ((digitsEquiv p n).symm ∘ e) = θ • partitionValue W e :=
    fun e he => by
      rw [weighted_digit_sum_const D θ (he.comp (uniform_fibers_equiv _)),
        partitionElement_eq_of_refines (determined_comp e _) fun _ _ h => (digitsEquiv p n).symm.injective h]
  refine ⟨symmetric_digitVectorSum D hM, symmetric_digitVectorSum D hP, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · rw [digitVectorSum, digitVectorSum, ← (weighted_digit_sum_linear_and_gram hP hM 1 (he.comp (uniform_fibers_equiv _))).1, ← top e he]
    congr 1
    funext i μ
    simp [min_comm (γ i μ), tsub_add_min]
  · have := weighted_digit_sum_combo_eq D (L := (digitsEquiv p n).symm ∘ e) (L' := (digitsEquiv p n).symm ∘ e') hM (fun _ => isAdmissibleWeight.const θ)
      (fun _ _ _ => inf_le_right)
      (he.comp (uniform_fibers_equiv ((digitsEquiv p n).symm.prodCongr (digitsEquiv p n).symm))) one_ne_zero 1
    rwa [top e' (nondegenerate_prod_components he).2.1, show bracket2 1 1 ((digitsEquiv p n).symm ∘ e) ((digitsEquiv p n).symm ∘ e') =
      (digitsEquiv p n).symm ∘ fun ω => e ω + e' ω from funext fun ω => by simp [bracket2]] at this
  · refine finsetBoxSum_congr fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [← D.scaleParameter (hM i) ((he.comp (uniform_fibers_equiv (digitsEquiv p n).symm)).comp (balanced_digit hi))
      (neg_ne_zero.2 one_ne_zero)]
    congr 1
    funext ω
    simp [slot_compression_digit_equiv_symm _ hi]

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
