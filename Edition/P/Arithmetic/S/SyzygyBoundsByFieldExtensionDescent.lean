/- Reading edition
Transfers degree bounds for solutions of polynomial linear systems along renamings, ring
maps with retractions and infinite field extensions, then inducts on variable count to get
uniform syzygy bounds over every field.
-/

module
public import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial Matrix

section Bounds25

variable {k K σ τ μ ι : Type} [Field k] [Field K] [Fintype ι]

theorem SyzygyDegreeBound2.of_map_with_retraction (A : Matrix μ ι (MvPolynomial σ k)) {β : ℕ}
    (φ : MvPolynomial σ k →+* MvPolynomial τ K) (Λ : MvPolynomial τ K →+ MvPolynomial σ k)
    (hΛ : ∀ a p, Λ (φ a * p) = a * Λ p) (hLeftInverse2 : ∀ a, Λ (φ a) = a)
    (hφ : ∀ a, (φ a).totalDegree ≤ a.totalDegree) (hLambdaEq2 : ∀ p, (Λ p).totalDegree ≤ p.totalDegree)
    (D : Set (MvPolynomial τ K)) (hD : ∀ d ∈ D, ∀ p, (d * p).totalDegree ≤ p.totalDegree)
    (hgen : ∀ c, c ∈ AddSubmonoid.closure {x | ∃ a, ∃ d ∈ D, x = φ a * d})
    (h : SyzygyDegreeBound2 (A.map φ) β) : SyzygyDegreeBound2 A β := by
  have key : ∀ w : ι → MvPolynomial τ K,
      (A *ᵥ fun i => Λ (w i)) = fun m => Λ ((A.map φ *ᵥ w) m) := by
    intro w; funext m
    simp only [mulVec, dotProduct, map_apply, map_sum, hΛ]
  have back : ∀ x : ι → MvPolynomial σ k,
      (A.map φ *ᵥ fun i => φ (x i)) = fun m => φ ((A *ᵥ x) m) := by
    intro x; funext m; exact (RingHom.map_mulVec φ A x m).symm
  refine ⟨fun x hx => ?_, fun x e he => ?_⟩
  · have h0 : (A.map φ *ᵥ fun i => φ (x i)) = 0 := by
      rw [back, hx]; funext m; simp
    have gen : ∀ v : ι → MvPolynomial τ K, A.map φ *ᵥ v = 0 → (∀ i, (v i).totalDegree ≤ β) → ∀ c,
        (fun i => Λ (c * v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro v hv hw c
      refine AddSubmonoid.closure_induction
        (motive := fun c _ => (fun i => Λ (c * v i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}) ?_ ?_ ?_ (hgen c)
      · rintro z ⟨a, d, hd, rfl⟩
        have hz : (fun i => Λ (φ a * d * v i)) = a • fun i => Λ (d * v i) := by
          funext i; simp [mul_assoc, hΛ]
        rw [hz]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, fun i => ?_⟩)
        · have hSmulMul : (A.map φ *ᵥ fun i => d * v i) = d • (A.map φ *ᵥ v) := by
            rw [← mulVec_smul]; rfl
          rw [key, hSmulMul, hv]; funext m; simp
        · exact (hLambdaEq2 _).trans ((hD d hd _).trans (hw i))
      · convert Submodule.zero_mem _ using 1; funext i; simp
      · intro z z' _ _ hz hz'
        convert Submodule.add_mem _ hz hz' using 1; funext i; simp [add_mul]
    have hSpanClosed : ∀ y ∈ Submodule.span (MvPolynomial τ K)
        {v | A.map φ *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}, ∀ c,
        (fun i => Λ (c * y i)) ∈
          Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β} := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem v hv => exact gen v hv.1 hv.2
      | zero => intro c; convert Submodule.zero_mem _ using 1; funext i; simp
      | add y y' _ _ hy hy' =>
        intro c; convert Submodule.add_mem _ (hy c) (hy' c) using 1; funext i; simp [mul_add]
      | smul a y _ hy =>
        intro c; convert hy (c * a) using 1; funext i; simp [mul_assoc]
    simpa [hLeftInverse2] using hSpanClosed _ (h.1 _ h0) 1
  · obtain ⟨x', hx', hDegZero5⟩ := h.2 (fun i => φ (x i)) e (by
      intro m; rw [back]; exact (hφ _).trans (he m))
    refine ⟨fun i => Λ (x' i), ?_, fun i => (hLambdaEq2 _).trans (hDegZero5 i)⟩
    rw [key, hx', back]; funext m; simp [hLeftInverse2]

theorem SyzygyDegreeBound2.of_rename (e : σ ≃ τ) (A : Matrix μ ι (MvPolynomial σ k)) {β : ℕ}
    (h : SyzygyDegreeBound2 (A.map (rename e)) β) : SyzygyDegreeBound2 A β := by
  refine SyzygyDegreeBound2.of_map_with_retraction A (rename e).toRingHom (rename e.symm).toRingHom.toAddMonoidHom ?_ ?_ ?_ ?_ {1} ?_ ?_ h
  · intro a p; simp [rename_rename]
  · intro a; simp [rename_rename]
  · intro a; exact totalDegree_rename_le _ _
  · intro p; exact totalDegree_rename_le _ _
  · rintro d rfl p; simp
  · intro c
    exact AddSubmonoid.subset_closure ⟨rename e.symm c, 1, rfl, by simp [rename_rename]⟩

theorem totalDegree_le_of_support_subset2 {p : MvPolynomial τ K} {q : MvPolynomial τ k}
    (h : p.support ⊆ q.support) : p.totalDegree ≤ q.totalDegree :=
  Finset.sup_mono h

def mapCoeffLinear2 [Algebra k K] (l : K →ₗ[k] k) : MvPolynomial τ K →+ MvPolynomial τ k where
  toFun p := AddMonoidAlgebra.map l.toAddMonoidHom p
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

theorem coeff_map_coeff_linear2 [Algebra k K] (l : K →ₗ[k] k) (p : MvPolynomial τ K) (m : τ →₀ ℕ) :
    (mapCoeffLinear2 l p).coeff m = l (p.coeff m) :=
  coeff_addMonoidAlgebraMap _ _ _

theorem SyzygyDegreeBound2.of_map_algebraMap [Algebra k K] (l : K →ₗ[k] k) (hl : ∀ r, l (algebraMap k K r) = r)
    (A : Matrix μ ι (MvPolynomial τ k)) {β : ℕ} (h : SyzygyDegreeBound2 (A.map (map (algebraMap k K))) β) :
    SyzygyDegreeBound2 A β := by
  classical
  refine SyzygyDegreeBound2.of_map_with_retraction A (map (algebraMap k K)) (mapCoeffLinear2 l) ?_ ?_ ?_ ?_ (Set.range C) ?_ ?_ h
  · intro a p; ext m
    simp only [coeff_map_coeff_linear2, coeff_mul, map_sum, coeff_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  · intro a; ext m; simp [coeff_map_coeff_linear2, coeff_map, hl]
  · intro a; exact totalDegree_le_of_support_subset2 (support_map_subset _ _)
  · intro p
    refine totalDegree_le_of_support_subset2 fun m hm => ?_
    rw [mem_support_iff, coeff_map_coeff_linear2] at hm
    rw [mem_support_iff]
    intro h0; exact hm (by rw [h0, map_zero])
  · rintro _ ⟨b, rfl⟩ p
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_C])
  · intro c
    induction c using MvPolynomial.induction_on' with
    | monomial u b =>
      exact AddSubmonoid.subset_closure ⟨monomial u 1, C b, ⟨b, rfl⟩, by
        rw [map_monomial, map_one, mul_comm, C_mul_monomial, mul_one]⟩
    | add p q hp hq => exact AddSubmonoid.add_mem _ hp hq

end Bounds25

theorem syzygy_bound_zero_vars : SyzygyBoundInDim 0 fun _ => 0 := by
  intro g k μ ι _ _ _ _ A _ _
  have hDegZero5 : ∀ p : MvPolynomial (Fin 0) k, p.totalDegree = 0 := fun p => by
    rw [p.eq_C_of_isEmpty]; exact totalDegree_C _
  exact ⟨fun x hx => Submodule.subset_span ⟨hx, fun i => by simp [hDegZero5]⟩,
    fun x e _ => ⟨x, rfl, fun i => by simp [hDegZero5]⟩⟩

theorem syzygy_bound_of_step (h : SyzygyInductionStep) (n : ℕ) : SyzygyBoundInDim n (recursiveDegreeBound n) := by
  induction n with
  | zero => exact syzygy_bound_zero_vars
  | succ n ih => exact h n _ ih

theorem exists_infinite_extension_with_retraction (k : Type) [Field k] : ∃ (K : Type) (_ : Field K) (_ : Infinite K)
    (_ : Algebra k K) (l : K →ₗ[k] k), ∀ r, l (algebraMap k K r) = r := by
  have : Infinite (FractionRing (Polynomial k)) :=
    Infinite.of_injective (algebraMap (Polynomial k) (FractionRing (Polynomial k)))
      (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)))
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap k (FractionRing (Polynomial k)))
    (LinearMap.ker_eq_bot.mpr (algebraMap k (FractionRing (Polynomial k))).injective)
  exact ⟨_, inferInstance, this, inferInstance, l, fun r => by simpa using LinearMap.congr_fun hl r⟩

theorem syzygy_bound_of_step_all_fields : SyzygyAllDimsFromStep := by
  intro hExt g k σ μ ι _ _ _ _ A hcard hDegZero5
  obtain ⟨K, _, _, _, l, hl⟩ := exists_infinite_extension_with_retraction k
  have hB := syzygy_bound_of_step hExt (Fintype.card σ) g K μ ι
    ((A.map (rename (Fintype.equivFin σ))).map (map (algebraMap k K))) hcard fun m i =>
      (totalDegree_le_of_support_subset2 (support_map_subset _ _)).trans
        ((totalDegree_rename_le _ _).trans (hDegZero5 m i))
  exact SyzygyDegreeBound2.of_rename (Fintype.equivFin σ) A (SyzygyDegreeBound2.of_map_algebraMap l hl _ hB)

end ArithmeticCore.Specialization12
