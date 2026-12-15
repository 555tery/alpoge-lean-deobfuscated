/- Reading edition
Relates compatible integer matrices to complex lattice homotheties and proves transport
formulas for Weierstrass values, torsion coordinates, and conjugate lattices.
-/

module
public import P.AdditionalResults.L.LargeGaloisImageFramework
public import P.Consequences.G.GaloisConjugateIsogenyUniformizationPart2
public import P.Consequences.C.ComplexEmbeddingsAreConjugatePart2
public import P.Consequences.G.GaloisDescentOfPolynomialCoefficientsPart2
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers
public import P.Consequences.C.ComplexAutomorphismsAndFiniteOrbits

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace LargeGaloisImages.C

theorem exists_algebraicClosure_extension {K : Type} [Field K] (ι : K →+* ℂ) :
    ∃ f : AlgebraicClosure K →+* ℂ, f.comp (algebraMap K _) = ι := by
  let := ι.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    RingHom.ext (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes⟩

theorem ext : Ext := fun K _ _ ι => ⟨complex_embeddings_conjugate ι, fun z h => by
  obtain ⟨f, rfl⟩ := exists_algebraicClosure_extension ι
  obtain ⟨y, rfl⟩ := ThetaRealizationOfModularData.TensorValuationExtension.mem_range_of_finite_aut_orbit f z {z} (Set.finite_singleton z)
    fun σ s => h σ fun x => s _
  obtain ⟨x, rfl⟩ := mem_base_range_of_galois_fixed (x := y) fun g => by
    obtain ⟨σ, s⟩ := ThetaRealizationOfModularData.TensorValuationExtension.extend_algebraic_closure_aut f g
    exact f.injective ((s y).symm.trans (h σ fun x => by simp [s]))
  exact ⟨x, rfl⟩⟩

theorem weierstrassP_eq_of_sub_mem_lattice {L : PeriodPair} {z w : ℂ} (h : z - w ∈ L.lattice) : L.weierstrassP z = L.weierstrassP w := by
  simpa using L.weierstrassP_add_coe w ⟨_, h⟩

theorem lattice_and_weierstrassP_of_map (σ : ℂ →+* ℂ) {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : IsCompatiblePeriodPair W L)
    (hM : IsCompatiblePeriodPair (W.map σ) M) {t u : ℂ}
    (h : weierstrassPoint (W.map σ) M u = mapAffinePoint σ (weierstrassPoint W L t)) :
    (t ∈ L.lattice ↔ u ∈ M.lattice) ∧ (t ∉ L.lattice → M.weierstrassP u = σ (L.weierstrassP t)) := by
  have hF := weierstrassP_surjective_and_fibers
  have k : t ∈ L.lattice ↔ u ∈ M.lattice := by
    rw [← weierstrassPoint_eq_zero_iff hF hL, ← weierstrassPoint_eq_zero_iff hF hM, h]
    exact (map_eq_zero_iff (mapAffinePointTo σ rfl) (map_affine_point_to_injective σ rfl)).symm
  refine ⟨k, fun ht => ?_⟩
  obtain ⟨h₁, e₁⟩ := weierstrassPoint_exists_some hF hL ht
  obtain ⟨h₂, e₂⟩ := weierstrassPoint_exists_some hF hM (k.not.1 ht)
  rw [e₁, e₂] at h
  simp only [mapAffinePoint] at h
  injection h with hx
  simp only [uniformizationX, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem galois_conjugate_lattice_map (σ : ℂ →+* ℂ) {L₁ L₂ M₁ M₂ : PeriodPair} (a₂ : M₁.g₂ = σ L₁.g₂) (a₃ : M₁.g₃ = σ L₁.g₃)
    (b₂ : M₂.g₂ = σ L₂.g₂) (b₃ : M₂.g₃ = σ L₂.g₃) {β : ℂ} (hBetaPos : β ≠ 0)
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) : (∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice) ∧
    ∀ z ∉ L₁.lattice, ∀ u ∉ M₁.lattice, M₁.weierstrassP u = σ (L₁.weierstrassP z) →
      (β * z ∈ L₂.lattice ↔ σ β * u ∈ M₂.lattice) ∧
      (β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * u) = σ (L₂.weierstrassP (β * z))) := by
  have hF := weierstrassP_surjective_and_fibers
  let W : WeierstrassCurve ℂ := ⟨0, 0, 0, -L₁.g₂ / 4, -L₁.g₃ / 4⟩
  have hL : IsCompatiblePeriodPair W L₁ := by
    constructor <;> simp [W, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆] <;> ring
  have hM : IsCompatiblePeriodPair (W.map σ) M₁ :=
    ⟨by rw [a₂, hL.1, W.map_c₄, map_div₀, map_ofNat], by rw [a₃, hL.2, W.map_c₆, map_div₀, map_ofNat]⟩
  obtain ⟨L', hL', c₂, c₃, -⟩ := exists_rescaled_period_pair L₂ hBetaPos
  obtain ⟨s, hs⟩ := exists_nonzero_lattice_coset_reps (L := L₁) (L' := L') fun ω hω => (hL' ω).2 (hβ ω hω)
  obtain ⟨M', s', hs', e, he⟩ := exists_mapped_coset_representatives hF σ hL hM hs
  have hSigmaNonneg := (map_ne_zero σ).2 hBetaPos
  obtain ⟨M₃, hMThree, d₂, d₃, -⟩ := exists_rescaled_period_pair M₂ hSigmaNonneg
  have hM' : ∀ z, z ∈ M'.lattice ↔ σ β * z ∈ M₂.lattice := fun z => by
    rw [← hMThree, lattice_eq_of_invariants_eq (L := M') (L' := M₃)]
    · rw [d₂, b₂, ← map_pow, ← map_mul, ← c₂, g2_eq_add_coset_sum hs', g2_eq_add_coset_sum hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂]
    · rw [d₃, b₃, ← map_pow, ← map_mul, ← c₃, g3_eq_add_coset_sum hs', g3_eq_add_coset_sum hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂, a₃]
  have m : ∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice := fun ω h => (hM' ω).1 (hs'.1 h)
  refine ⟨m, fun z hz u hu h => ?_⟩
  obtain ⟨z', hz'⟩ := weierstrassPoint_surjective hF hM (mapAffinePoint σ (weierstrassPoint W L₁ z))
  have P0 := lattice_and_weierstrassP_of_map σ hL hM hz'
  have CoordinateFamily := fun t : s => lattice_and_weierstrassP_of_map σ hL hM (t := z - t) (u := z' - e t) (by
    refine (map_sub (weierstrassUniformizationHom hF hM) _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (map_sub (weierstrassUniformizationHom hF hL) _ _)).symm
    refine Eq.trans ?_ (map_sub (mapAffinePointHom σ) _ _).symm
    exact congrArg₂ _ hz' (he t).2)
  have ker : β * z ∈ L₂.lattice ↔ σ β * z' ∈ M₂.lattice := by
    rw [← hL', ← hM']
    constructor
    · intro k
      obtain ⟨t, ht, k⟩ := (hs.2.2.2 z k).resolve_left hz
      simpa using add_mem (hs'.1 ((CoordinateFamily ⟨t, ht⟩).1.1 k)) (hs'.2.1 _ (e ⟨t, ht⟩).2).1
    · intro k
      obtain ⟨t', ht, k⟩ := (hs'.2.2.2 z' k).resolve_left (P0.1.not.1 hz)
      obtain ⟨t, r⟩ := e.surjective ⟨t', ht⟩
      simpa using add_mem (hs.1 ((CoordinateFamily t).1.2 (by rwa [r]))) (hs.2.1 _ t.2).1
  have val : β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * z') = σ (L₂.weierstrassP (β * z)) := fun k => by
    have Q := fun t : s => (CoordinateFamily t).2 fun h => k ((hL' z).1 (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1))
    rw [(scaled_wp_and_deriv_coset_sums hSigmaNonneg hM' hs' z').1, (scaled_wp_and_deriv_coset_sums hBetaPos hL' hs z).1,
      ← Finset.sum_coe_sort s', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, P0.2 hz, Q, fun t => (he t).1]
  rcases (hF M₁).2 u hu z' (P0.1.not.1 hz) (h.trans (P0.2 hz).symm) with k | k <;> have k := m _ k
  · rw [mul_sub] at k
    exact ⟨ker.trans ⟨fun a => by simpa using add_mem k a, fun a => by simpa using sub_mem a k⟩,
      fun a => (weierstrassP_eq_of_sub_mem_lattice k).trans (val a)⟩
  · rw [mul_add] at k
    exact ⟨ker.trans ⟨fun a => by simpa using sub_mem k a, fun a => by simpa using sub_mem k a⟩,
      fun a => (weierstrassP_eq_of_sub_mem_lattice (w := -(σ β * z')) (by simpa using k)).trans ((M₂.weierstrassP_neg _).trans (val a))⟩

def point2 (τ : ℍ) (w : Fin 2 → ℤ) : ℂ := w 0 - w 1 * τ
def IsLatticeScaling (β : ℂ) (X : EntrywiseBound) (τ τ' : ℍ) : Prop := ∀ w, β * point2 τ w = point2 τ' (X *ᵥ w)

variable {τ τ' : ℍ} {X : EntrywiseBound} {β : ℂ}

theorem mem_lattice_iff {z : ℂ} : z ∈ (periodPairOf τ).lattice ↔ ∃ w, point2 τ w = z :=
  PeriodPair.mem_lattice.trans ⟨fun ⟨m, n, e⟩ => ⟨![m, -n], by simpa [point2, periodPairOf] using e⟩,
    fun ⟨w, e⟩ => ⟨w 0, -w 1, by simpa [point2, periodPairOf, sub_eq_add_neg] using e⟩⟩

theorem lattice_coordinates_injective {w w' : Fin 2 → ℤ} (h : point2 τ w = point2 τ w') : w = w' := by
  have a : w 1 = w' 1 := by simpa [point2, τ.im_ne_zero] using congrArg Complex.im h
  have b : w 0 = w' 0 := by simpa [point2, a] using h
  exact funext (Fin.forall_fin_two.2 ⟨b, a⟩)

theorem IsLatticeScaling.mul_mem_lattice (h : IsLatticeScaling β X τ τ') : ∀ ω ∈ (periodPairOf τ).lattice,
    β * ω ∈ (periodPairOf τ').lattice := fun ω k => by
  obtain ⟨w, rfl⟩ := mem_lattice_iff.1 k
  exact mem_lattice_iff.2 ⟨_, (h w).symm⟩

theorem exists_scalar_of_compatible (h : IsMobiusTransform X τ τ') : ∃ β ≠ 0, IsLatticeScaling β X τ τ' := by
  refine ⟨point2 τ' ![X 0 0, X 1 0], fun z => ?_, fun w => ?_⟩
  · have := lattice_coordinates_injective (w' := 0) (z.trans (by simp [point2]))
    have a : X 0 0 = 0 := congrFun this 0
    have b : X 1 0 = 0 := congrFun this 1
    simpa [det_fin_two, a, b] using h.1
  · simp [point2, mulVec, dotProduct]
    linear_combination (-w 1 : ℂ) * h.2

theorem exists_matrix_of_lattice_map (hBetaPos : β ≠ 0) (h : ∀ ω ∈ (periodPairOf τ).lattice, β * ω ∈ (periodPairOf τ').lattice) :
    ∃ X, IsMobiusTransform X τ τ' ∧ IsLatticeScaling β X τ τ' := by
  obtain ⟨a, hFactorEq2⟩ := mem_lattice_iff.1 (h _ (mem_lattice_iff.2 ⟨![1, 0], rfl⟩))
  obtain ⟨b, hIdentity5⟩ := mem_lattice_iff.1 (h _ (mem_lattice_iff.2 ⟨![0, 1], rfl⟩))
  simp [point2] at hFactorEq2 hIdentity5
  refine ⟨!![a 0, b 0; a 1, b 1], ⟨?_, ?_⟩, fun w => ?_⟩
  · have a1 := congrArg Complex.re hFactorEq2
    have a2 := congrArg Complex.im hFactorEq2
    have b1 := congrArg Complex.re hIdentity5
    have b2 := congrArg Complex.im hIdentity5
    simp at a1 a2 b1 b2
    have k : ((a 0 : ℝ) * b 1 - b 0 * a 1) * τ'.im = Complex.normSq β * τ.im := by
      rw [Complex.normSq_apply]
      linear_combination (b 1 * τ'.im) * a1 - β.re * b2 - (a 1 * τ'.im) * b1 + (β.re * τ.re - β.im * τ.im) * -a2
    have := (mul_pos_iff_of_pos_right τ'.im_pos).1 (k ▸ mul_pos (Complex.normSq_pos.2 hBetaPos) τ.im_pos)
    simpa [det_fin_two] using (by exact_mod_cast this : (0 : ℤ) < a 0 * b 1 - b 0 * a 1)
  · simp
    linear_combination (τ : ℂ) * hFactorEq2 + hIdentity5
  · simp [point2, mulVec, dotProduct]
    linear_combination (-w 0 : ℂ) * hFactorEq2 - w 1 * hIdentity5

variable {N : ℕ} [NeZero N]

theorem div_mem_lattice_iff2 {w : Fin 2 → ℤ} : point2 τ w / N ∈ (periodPairOf τ).lattice ↔ ∀ i, (w i : ZMod N) = 0 := by
  have : (N : ℂ) ≠ 0 := NeZero.ne _
  simp only [mem_lattice_iff, eq_div_iff this, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨v, e⟩ i => ⟨v i, ?_⟩, fun h => ?_⟩
  · rw [← lattice_coordinates_injective (τ := τ) (w := (N : ℤ) • v) (w' := w) (by rw [← e]; simp [point2]; ring)]; simp
  · choose v hWitness using h
    exact ⟨v, by simp [point2, hWitness]; ring⟩

omit [NeZero N] in
theorem torsionPoint_eq (a : Fin 2 → ZMod N) : torsionPoint N a τ = point2 τ (fun i => (a i).val) / N := by
  simp only [torsionPoint, point2, Int.cast_natCast]

theorem torsionPoint_mem_lattice_iff {a : Fin 2 → ZMod N} : torsionPoint N a τ ∈ (periodPairOf τ).lattice ↔ a = 0 := by
  simp [torsionPoint_eq, div_mem_lattice_iff2, funext_iff]

theorem IsLatticeScaling.torsionPoint_scaling (h : IsLatticeScaling β X τ τ') (a : Fin 2 → ZMod N) :
    (β * torsionPoint N a τ ∈ (periodPairOf τ').lattice ↔ reduceMod N X *ᵥ a = 0) ∧
      (periodPairOf τ').weierstrassP (β * torsionPoint N a τ) = torsionWeierstrassP N (reduceMod N X *ᵥ a) τ' := by
  have k : β * torsionPoint N a τ - torsionPoint N (reduceMod N X *ᵥ a) τ' ∈ (periodPairOf τ').lattice := by
    have s : ∀ v w, point2 τ' v - point2 τ' w = point2 τ' (v - w) := fun v w => by simp [point2]; ring
    rw [torsionPoint_eq, torsionPoint_eq, ← mul_div_assoc, h, ← sub_div, s, div_mem_lattice_iff2]
    simp [mulVec, dotProduct]
  exact ⟨Iff.trans ⟨fun a => by simpa using sub_mem a k, fun a => by simpa using add_mem k a⟩ torsionPoint_mem_lattice_iff,
      weierstrassP_eq_of_sub_mem_lattice k⟩

end LargeGaloisImages.C
