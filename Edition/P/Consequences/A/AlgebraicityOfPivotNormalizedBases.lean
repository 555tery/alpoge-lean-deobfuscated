/- Reading edition
Expresses pivot-normalized basis vectors using coefficients in the generators’
intermediate field and bounds their coordinate algebraicity by three growth iterations.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialBasisReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem det_mem_intermediate_field {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K) (h : ∀ i j, A i j ∈ L) : A.det ∈ L := by
  rw [Matrix.det_apply]
  refine sum_mem fun π _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

private theorem algOfSize_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, h0⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, h0⟩

theorem pivot_basis_mem_and_alg_of_size {G : ℕ → ℕ} (hG : Size2.BoxEstimates G) (hgGrowth : Good G) {K : Type} [Field K] [CharZero K]
    {τ : Type} [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {m : ℕ} (L : IntermediateField ℚ K)
    {ι : Type} [Fintype ι] {d q : ℕ} (V : ι → Fin d → K) (hn : Fintype.card ι ≤ m) (hV : ∀ t a, V t a ∈ L ∧ AlgOfSize2 m y (V t a))
    (e : Fin q → Fin d → K) (σ : Fin q → Fin d) (he : ∀ s, e s ∈ Submodule.span K (Set.range V))
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hSpanExpansion : ∀ v ∈ Submodule.span K (Set.range V), v = ∑ s, v (σ s) • e s) :
    (∀ s, ∃ c : ι → K, (∀ t, c t ∈ L) ∧ e s = ∑ t, c t • V t) ∧
      ∀ s a, e s a ∈ L ∧ AlgOfSize2 (G^[3] m) y (e s a) := by
  classical
  let E : IndependentParameterField := { K := K, τ := τ, y := y, indep := hy }
  obtain ⟨hMAux8, hResult2, -⟩ := hG
  let p : ι → Fin q → K := fun t k => V t (σ k)
  have hp : Submodule.span K (Set.range p) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← (Pi.basisFun K (Fin q)).span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    have hm := Submodule.mem_map_of_mem (f := LinearMap.funLeft K K σ) (he s)
    rw [Submodule.map_span, ← Set.range_comp] at hm
    have hbs : (Pi.basisFun K (Fin q)) s = LinearMap.funLeft K K σ (e s) := by
      funext k
      simp [LinearMap.funLeft_apply, hδ, Pi.single_apply, eq_comm]
    have hr : (⇑(LinearMap.funLeft K K σ) ∘ V) = p := rfl
    rw [hr] at hm
    show _ ∈ Submodule.span K (Set.range p)
    rw [hbs]
    exact hm
  obtain ⟨κ, a, ha, homogeneous_eq_span_variable_pow, hli⟩ := exists_linearIndependent' K p
  let b : Module.Basis κ K (Fin q → K) := Module.Basis.mk hli (by rw [homogeneous_eq_span_variable_pow, hp])
  let f : Fin q ≃ κ := (Pi.basisFun K (Fin q)).indexEquiv b
  let t : Fin q → ι := a ∘ f
  have ht : Function.Injective t := ha.comp f.injective
  have hqm : Fintype.card (Fin q) ≤ m := (Fintype.card_le_of_injective t ht).trans hn
  let N : Matrix (Fin q) (Fin q) K := Matrix.of fun j k => V (t j) (σ k)
  have hNSpec2 : IsUnit N := Matrix.linearIndependent_rows_iff_isUnit.1 (hli.comp f f.injective)
  have hNBound2 : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).1 hNSpec2
  have hNLe : ∀ j k, N j k ∈ L := fun j k => (hV _ _).1
  have hDetRelation : N.det ∈ L := det_mem_intermediate_field L N hNLe
  have hinv : ∀ s j, N⁻¹ s j = N.det⁻¹ * N.adjugate s j := fun s j => by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hEntry5 : ∀ s j, N⁻¹ s j ∈ L := fun s j => by
    rw [hinv, Matrix.adjugate_apply]
    refine mul_mem (inv_mem hDetRelation) (det_mem_intermediate_field L _ fun i k => ?_)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs
      exacts [one_mem _, zero_mem _]
    · exact hNLe _ _
  have hrep : ∀ s, e s = ∑ j, N⁻¹ s j • V (t j) := fun s => by
    have hw : ∑ j, N⁻¹ s j • V (t j) ∈ Submodule.span K (Set.range V) :=
      sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t j, rfl⟩)
    rw [hSpanExpansion _ hw]
    have hVal2 : ∀ s', (∑ j, N⁻¹ s j • V (t j)) (σ s') = if s = s' then 1 else 0 := fun s' => by
      have := congrFun (congrFun (Matrix.nonsing_inv_mul N hNBound2) s) s'
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simpa [Finset.sum_apply, N] using this
    simp [hVal2]
  refine ⟨fun s => ⟨fun i => ∑ j, if t j = i then N⁻¹ s j else 0,
    fun i => sum_mem fun j _ => ?_, ?_⟩, fun s c => ?_⟩
  · split_ifs
    exacts [hEntry5 s j, zero_mem _]
  · rw [hrep s]
    simp only [ite_smul, zero_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp
  let u : Fin q → K := fun j => V (t j) c
  have hEntryBound : e s c = N.det⁻¹ * (N.updateCol s u).det := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hrep s, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hinv, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, u]
  have hMG : G m ≤ G (G m) :=
    hgGrowth.1 ((Nat.le_add_right m 2).trans ((Nat.le_self_pow (by omega) _).trans (hgGrowth.2 m)))
  have hD : AlgOfSize2 (G m) y N.det := (hResult2 E m (Fin q)).2 N hqm fun j k => (hV _ _).2
  have hD' : AlgOfSize2 (G m) y (N.updateCol s u).det := (hResult2 E m (Fin q)).2 _ hqm fun j k => by
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [(hV _ _).2, (hV _ _).2]
  have hNondeg4 : AlgOfSize2 (G (G m)) y N.det⁻¹ := (hMAux8 E (G m) _ _ hD hD).2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [hEntryBound]
    refine mul_mem (inv_mem hDetRelation) (det_mem_intermediate_field L _ fun j k => ?_)
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [(hV _ _).1, hNLe _ _]
  · rw [hEntryBound]
    exact (hMAux8 E (G (G m)) _ _ hNondeg4 (algOfSize_mono hMG hD')).2.1

end ArithmeticResults.LogCotangent2.DifferentialBasisReduction
