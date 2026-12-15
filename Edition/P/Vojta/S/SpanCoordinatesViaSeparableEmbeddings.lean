/- Reading edition
Uses embeddings of finite separable extensions and bounded linear solutions to control the
algebraic size of coordinates in a linearly independent family.
-/

module

public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

namespace ArithmeticCore.V.Vojta.Size2

open MvPolynomial Module

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, h0⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, h0⟩

private theorem alg_of_size_map_iff {τ K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K')
    (hφ : Function.Injective φ) {y : τ → K} {y' : τ → K'} (hy : ∀ i, φ (y i) = y' i) (x : K)
    {g : ℕ} : AlgOfSize2 g y' (φ x) ↔ AlgOfSize2 g y x := by
  have key (H : MvPolynomial (Option τ) ℤ) : aeval (fun o : Option τ => o.elim (φ x) y') H =
      φ (aeval (fun o : Option τ => o.elim x y) H) := by
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => cases i <;> simp [hp, hy]
  refine exists_congr fun H => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [key, map_eq_zero_iff φ hφ]

private theorem is_algebraic_of_alg_of_size_of_mem {K τ : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {L : IntermediateField ℚ K} (hyL : ∀ i, y i ∈ L) {g : ℕ}
    {x : K} (hx : AlgOfSize2 g y x) : IsAlgebraic L x := by
  obtain ⟨H, hH, -, hHSpec⟩ := hx
  have hNotAlgIndep : ¬ AlgebraicIndependent ℚ (fun o : Option τ => o.elim x y) := fun h => by
    have h0 := h.eq_zero_of_aeval_eq_zero (map (algebraMap ℤ ℚ) H)
      (by rw [aeval_map_algebraMap]; exact hHSpec)
    exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm))
  have hadj : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x :=
    not_not.1 fun ht => hNotAlgIndep ((hy.option_iff_transcendental x).2 ht)
  exact hadj.tower_top_of_subalgebra_le (B := L.toSubalgebra)
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hyL i))

private theorem eq_zero_of_sum_mul_embeddings_eq_zero {L F Ω : Type} [Field L] [Field F] [Field Ω]
    [Algebra L F] [Algebra L Ω] [FiniteDimensional L F] [Algebra.IsSeparable L F] [IsAlgClosed Ω]
    {κ : Type} [Fintype κ] {z : κ → F} (hz : LinearIndependent L z) {d : κ → Ω}
    (h : ∀ σ : F →ₐ[L] Ω, ∑ k, d k * σ (z k) = 0) : d = 0 := by
  classical
  have : Nonempty (F →ₐ[L] Ω) := ⟨IsAlgClosed.lift⟩
  let Λ : (F →ₗ[L] Ω) →ₗ[Ω] Ω :=
    { toFun := fun ψ => ∑ k, d k * ψ (z k)
      map_add' := fun ψ χ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ => by simp [Finset.mul_sum, mul_left_comm] }
  have hSpanTop15 : Submodule.span Ω (Set.range (AlgHom.toLinearMap : (F →ₐ[L] Ω) → F →ₗ[L] Ω)) = ⊤ :=
    (linearIndependent_toLinearMap L F Ω).span_eq_top_of_card_eq_finrank
      (by rw [AlgHom.card, finrank_linearMap_self])
  have hTopLeKer : ⊤ ≤ LinearMap.ker Λ :=
    hSpanTop15 ▸ Submodule.span_le.2 (by rintro _ ⟨σ, rfl⟩; exact h σ)
  ext k₀
  obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Basis.span hz).coord k₀)
  have hfz (k : κ) : f (z k) = if k = k₀ then 1 else 0 := by
    simpa [Basis.span_apply, Finsupp.single_apply] using congrArg (· (Basis.span hz k)) hf
  simpa [Λ, hfz] using hTopLeKer (Submodule.mem_top (x := (Algebra.linearMap L Ω) ∘ₗ f))

private theorem alg_of_size_independent_coordinates {G : ℕ → ℕ} (hDegreeBound29 : BoundedLinearSystemSolution G) {E : IndependentParameterField} {g : ℕ}
    {L : IntermediateField ℚ E.K} (hyL : ∀ i, E.y i ∈ L) {κ : Type} [Fintype κ] {w : κ → E.K}
    (hw : E.StructuralData g w) (hli : LinearIndependent L w) {x : E.K} (hx : AlgOfSize2 g E.y x)
    {c : κ → L} (hc : ∑ k, c k • w k = x) (k : κ) : AlgOfSize2 (G g) E.y (c k : E.K) := by
  classical
  let Ω := AlgebraicClosure E.K
  have hind : AlgebraicIndependent ℚ (algebraMap E.K Ω ∘ E.y) :=
    E.indep.map' (f := IsScalarTower.toAlgHom ℚ E.K Ω) (algebraMap E.K Ω).injective
  let E' : IndependentParameterField := { K := Ω, τ := E.τ, y := algebraMap E.K Ω ∘ E.y, indep := hind }
  let : Algebra L Ω := ((algebraMap E.K Ω).comp (algebraMap L E.K)).toAlgebra
  let F := IntermediateField.adjoin L (Set.range w)
  have : FiniteDimensional L F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨k, rfl⟩
    exact (is_algebraic_of_alg_of_size_of_mem E.indep hyL (hw.2.2 k)).isIntegral)
  let wF (k : κ) : F := ⟨w k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
  let yF (i : E.τ) : F := algebraMap L F ⟨E.y i, hyL i⟩
  have hσ (σ : F →ₐ[L] Ω) (f : F) (hf : AlgOfSize2 g E.y (f : E.K)) : AlgOfSize2 g E'.y (σ f) :=
    (alg_of_size_map_iff σ.toRingHom σ.toRingHom.injective (y := yF) (fun i => σ.commutes _) f).2
      ((alg_of_size_map_iff (algebraMap F E.K) (algebraMap F E.K).injective (y := yF)
        (fun i => rfl) f).1 hf)
  let xF : F := ∑ k, c k • wF k
  have hxF : (xF : E.K) = x := by simp [xF, wF, ← hc]
  have hc' (σ : F →ₐ[L] Ω) : ∑ k, σ (wF k) * algebraMap L Ω (c k) = σ xF := by
    simp [xF, map_sum, Algebra.smul_def, mul_comm]
  obtain ⟨d, hd, hSpec⟩ := hDegreeBound29 E' g ⊤ (F →ₐ[L] Ω) κ (fun σ k => σ (wF k)) (fun σ => σ xF) hw.2.1
    (fun σ => ⟨⟨trivial, hσ σ xF (hxF ▸ hx)⟩, fun k => ⟨trivial, hσ σ (wF k) (hw.2.2 k)⟩⟩)
    ⟨fun k => algebraMap L Ω (c k), hc'⟩
  have hdc : d = fun k => algebraMap L Ω (c k) := by
    refine sub_eq_zero.1 (eq_zero_of_sum_mul_embeddings_eq_zero (F := F) (z := wF)
      (LinearIndependent.of_comp F.val.toLinearMap hli) fun σ => ?_)
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    simp_rw [mul_comm _ (σ _)]
    rw [hSpec σ, hc' σ]
  have hk := (hd k).2
  rw [hdc] at hk
  exact (alg_of_size_map_iff (algebraMap E.K Ω) (algebraMap E.K Ω).injective (fun i => rfl) _).1 hk

theorem span_coordinate_bound_of_lift : ParameterSpanOfCramerBound := by
  intro G G' hGG' hAux hDegreeBound29 E g L ι _ z x hyL hz hx hxz
  classical
  have hIdLeG : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hGG'.1.2 b))
  have hGLe : G g ≤ G' g := by
    refine le_trans ?_ (hGG'.2 g)
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le hIdLeG 98 (G g)
  obtain ⟨κ, a, ha, hSpanTop15, hli⟩ := exists_linearIndependent' L z
  have : Fintype κ := Fintype.ofInjective a ha
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 (by rwa [← hSpanTop15] at hxz)
  have hsize := alg_of_size_independent_coordinates hDegreeBound29 hyL
    ⟨hz.1, (Fintype.card_le_of_injective a ha).trans hz.2.1, fun k => hz.2.2 (a k)⟩ hli hx hc
  refine ⟨Function.extend a (fun k => (c k : E.K)) 0, fun j => ?_, ?_⟩
  · by_cases hj : ∃ k, a k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [ha.extend_apply]
      exact ⟨(c k).2, alg_of_size_mono2 hGLe (hsize k)⟩
    · rw [Function.extend_apply' _ _ _ hj]
      refine ⟨zero_mem L, alg_of_size_mono2 hGLe ?_⟩
      simpa using (hAux E g x x hx hx).2.2.2.2.2 0 (by simp)
  · rw [← hc]
    refine Fintype.sum_of_injective a ha _ _ (fun j hj => ?_) fun k => ?_
    · rw [Function.extend_apply' _ _ _ (by simpa using hj), Pi.zero_apply, zero_mul]
    · rw [ha.extend_apply]
      simp [Algebra.smul_def]

end ArithmeticCore.V.Vojta.Size2
