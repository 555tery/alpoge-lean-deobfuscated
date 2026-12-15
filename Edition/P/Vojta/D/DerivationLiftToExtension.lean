/- Reading edition
Lifts a linearly independent vertical derivation family along a field extension by pushing
coordinate values and adjoining new dual derivations, proving independence, the span
characterization and preservation of Lie closure.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
public import P.Vojta.D.DerivationLiftsAlongEmbeddings

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2 MvPolynomial

private theorem derivation_sum_smul_apply4 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  simp

private theorem derivation_eq_zero_of_vanishes (hExp : DerivationBasisExpansion) (Y : GaussianRayAgreement) (d : Derivation ℚ Y.K Y.K)
    (hκ : ∀ x ∈ Y.κ, d x = 0) (hT : ∀ i, d (Y.T i) = 0) : d = 0 := by
  rw [hExp Y.K Y.κ Y.s Y.T Y.D Y.basis ⟨Y.vertical, Y.dual⟩ d hκ]
  simp [hT]

private theorem alg_of_size_succ {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} {x : K}
    (h : AlgOfSize2 g y x) : AlgOfSize2 (g + 1) y x := by
  obtain ⟨H, hH, ⟨hdeg, hsum⟩, hx⟩ := h
  exact ⟨H, hH, ⟨hdeg.trans (Nat.le_succ g),
    hsum.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ g))⟩, hx⟩

private theorem algOfSize_zero7 {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    AlgOfSize2 (g + 1) y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    omega
  · simp [support_X, Nat.one_le_two_pow]

open Classical in
private theorem algOfSize_one3 {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    AlgOfSize2 (g + 1) y (1 : K) := by
  have hNonzero : (Finsupp.single (none : Option τ) 1) ≠ 0 := by simp
  have hsupp : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆
      ({Finsupp.single none 1, 0} : Finset (Option τ →₀ ℕ)) := by
    intro m hm
    rw [mem_support_iff] at hm
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hm
    rw [coeff_sub, coeff_X, coeff_one, ite_eq_right (Ne.symm hnot.1), ite_eq_right (Ne.symm hnot.2), sub_zero]
  refine ⟨X none - 1, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have h0 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at h0
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · refine (Finset.sum_le_sum_of_subset hsupp).trans ?_
    have h2 : 1 + 1 ≤ 2 ^ (g + 1) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 1 ≤ 2 ^ (g + 1))
    rw [Finset.sum_pair hNonzero]
    simpa [coeff_sub, coeff_X, coeff_one, hNonzero, hNonzero.symm] using h2

private theorem exists_right_inverse_of_linearIndependent {K : Type} [Field K] {r s : ℕ} (M : Matrix (Fin r) (Fin s) K)
    (hM : LinearIndependent K M) : ∃ N : Matrix (Fin s) (Fin r) K, M * N = 1 := by
  have hrank : M.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hM).trans (Fintype.card_fin r)
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  have hx : ∀ a : Fin r, ∃ x : Fin s → K, Matrix.mulVec M x = Pi.single a 1 := by
    intro a
    obtain ⟨x, hx⟩ : Pi.single a 1 ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
    exact ⟨x, by simpa using hx⟩
  choose x hx using hx
  refine ⟨Matrix.of fun i a => x a i, ?_⟩
  ext b a
  have hb := congrFun (hx a) b
  simp only [Matrix.mulVec, dotProduct] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem eq_zero_of_linearIndependent_map {K L : Type} [Field K] [Field L] (j : K →+* L) {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) K) (hM : LinearIndependent K M) (α : Fin r → L)
    (h : ∀ i, ∑ a, α a * j (M a i) = 0) : α = 0 := by
  obtain ⟨N, hN⟩ := exists_right_inverse_of_linearIndependent M hM
  have h1 : M.map j * N.map j = 1 := by
    rw [← Matrix.map_mul, hN, Matrix.map_one _ (map_zero j) (map_one j)]
  have h0 : Matrix.vecMul α (M.map j) = 0 := by
    ext i
    simpa [Matrix.vecMul, dotProduct] using h i
  calc α = Matrix.vecMul α (M.map j * N.map j) := by rw [h1, Matrix.vecMul_one]
    _ = 0 := by rw [← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]

private theorem linearIndependent_values_on_T (hExp : DerivationBasisExpansion) (X : GaussianRayAgreement) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (hWitness : LinearIndependent X.K v) :
    LinearIndependent X.K (fun a i => v a (X.T i)) := by
  rw [Fintype.linearIndependent_iff] at hWitness ⊢
  intro β hβ
  apply hWitness β
  apply derivation_eq_zero_of_vanishes hExp X
  · intro x hx
    simp [hκ _ x hx]
  · intro i
    have hi := congrFun hβ i
    simpa using hi

private theorem lift_eq_of_coords {X X' : GaussianRayAgreement} (ε : GaussianRayAgreement.Extension3 X X') {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (u : Derivation ℚ X'.K X'.K)
    (hu : ∀ x ∈ X'.κ, u x = 0) (c : Fin r → X'.K)
    (hT : ∀ i, u (ε.j (X.T i)) = ∑ a, c a * ε.j (v a (X.T i))) (x : X.K) :
    u (ε.j x) = ∑ a, c a * ε.j (v a x) := by
  let d : X.K →+ X'.K :=
    { toFun := fun x => u (ε.j x) - ∑ a, c a * ε.j (v a x)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring }
  have hδ : ∀ x y, ∑ a, c a * ε.j (v a (x * y)) =
      ε.j x * ∑ a, c a * ε.j (v a y) + ε.j y * ∑ a, c a * ε.j (v a x) := by
    intro x y
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have hd : ∀ x y, d (x * y) = ε.j x * d y + ε.j y * d x := by
    intro x y
    show u (ε.j (x * y)) - ∑ a, c a * ε.j (v a (x * y)) =
      ε.j x * (u (ε.j y) - ∑ a, c a * ε.j (v a y)) + ε.j y * (u (ε.j x) - ∑ a, c a * ε.j (v a x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ]
    ring
  have hDerivZero : ∀ x ∈ X.κ, d x = 0 := by
    intro x hx
    show u (ε.j x) - ∑ a, c a * ε.j (v a x) = 0
    simp [hu _ (ε.const x hx), hκ _ x hx]
  have hCardLe : ∀ i, d (X.T i) = 0 := by
    intro i
    show u (ε.j (X.T i)) - ∑ a, c a * ε.j (v a (X.T i)) = 0
    rw [hT, sub_self]
  exact sub_eq_zero.mp (ArithmeticCore.V.AbcCriteria.stages2.DerivationFrameExtension.eq_zero_of_vanishes_on_transcendence_basis ε.j X.κ X.T X.basis hd hDerivZero hCardLe x)

private abbrev NewCoordinateIndex {X X' : GaussianRayAgreement} (ε : GaussianRayAgreement.Extension3 X X') : Type :=
  {k : Fin X'.s // ∀ i, ε.e i ≠ k}

private def lift {X X' : GaussianRayAgreement} (ε : GaussianRayAgreement.Extension3 X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ NewCoordinateIndex ε → Derivation ℚ X'.K X'.K
  | .inl a => ∑ i : Fin X.s, ε.j (v a (X.T i)) • X'.D (ε.e i)
  | .inr k => X'.D k.1

section Lift
variable {X X' : GaussianRayAgreement} (ε : GaussianRayAgreement.Extension3 X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)

private theorem lift_vanish_base (b : Fin r ⊕ NewCoordinateIndex ε) (y : X'.K) (hy : y ∈ X'.κ) : lift ε v b y = 0 := by
  rcases b with a | k
  · simp only [lift]
    rw [derivation_sum_smul_apply4]
    simp [X'.vertical _ y hy]
  · exact X'.vertical _ y hy

private theorem lift_inl_coord_image (a : Fin r) (i : Fin X.s) :
    lift ε v (.inl a) (X'.T (ε.e i)) = ε.j (v a (X.T i)) := by
  simp only [lift]
  rw [derivation_sum_smul_apply4]
  simp [X'.dual, ε.e.injective.eq_iff]

private theorem lift_inl_coord_new (a : Fin r) (k : NewCoordinateIndex ε) : lift ε v (.inl a) (X'.T k.1) = 0 := by
  simp only [lift]
  rw [derivation_sum_smul_apply4]
  exact Finset.sum_eq_zero fun i _ => by rw [X'.dual, ite_eq_right (k.2 i), mul_zero]

private theorem lift_inr_coord (k : NewCoordinateIndex ε) (l : Fin X'.s) :
    lift ε v (.inr k) (X'.T l) = if k.1 = l then 1 else 0 :=
  X'.dual _ _

private theorem lift_inr_coord_image (k : NewCoordinateIndex ε) (i : Fin X.s) : lift ε v (.inr k) (X'.T (ε.e i)) = 0 := by
  rw [lift_inr_coord, ite_eq_right (Ne.symm (k.2 i))]

private theorem lift_inl_map (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (a : Fin r) (x : X.K) :
    lift ε v (.inl a) (ε.j x) = ε.j (v a x) := by
  have h := lift_eq_of_coords ε v hκ (lift ε v (.inl a)) (lift_vanish_base ε v _) (fun a' => if a' = a then 1 else 0)
    (fun i => by
      rw [← ε.coord, lift_inl_coord_image]
      simp) x
  simpa using h

private theorem lift_inr_map (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (k : NewCoordinateIndex ε) (x : X.K) :
    lift ε v (.inr k) (ε.j x) = 0 := by
  have h := lift_eq_of_coords ε v hκ (lift ε v (.inr k)) (lift_vanish_base ε v _) 0
    (fun i => by
      rw [← ε.coord, lift_inr_coord_image]
      simp) x
  simpa using h

private theorem lift_linearIndependent (hExp : DerivationBasisExpansion) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (hWitness : LinearIndependent X.K v) : LinearIndependent X'.K (lift ε v) := by
  rw [Fintype.linearIndependent_iff]
  intro β hβ
  have hVal2 : ∀ l, ∑ a, β (.inl a) * lift ε v (.inl a) (X'.T l) +
      ∑ k : NewCoordinateIndex ε, β (.inr k) * lift ε v (.inr k) (X'.T l) = 0 := by
    intro l
    have h := congrArg (fun d : Derivation ℚ X'.K X'.K => d (X'.T l)) hβ
    simp only [Fintype.sum_sum_type] at h
    simpa using h
  have hnew : ∀ k : NewCoordinateIndex ε, β (.inr k) = 0 := by
    intro k
    have h := hVal2 k.1
    simp only [lift_inl_coord_new, mul_zero, Finset.sum_const_zero, zero_add, lift_inr_coord] at h
    rwa [Finset.sum_eq_single k (fun k' _ hk' => by
      rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one] at h
  have fiberSumTensor : (fun a => β (.inl a)) = 0 := by
    refine eq_zero_of_linearIndependent_map ε.j _ (linearIndependent_values_on_T hExp X v hκ hWitness) _ fun i => ?_
    have h := hVal2 (ε.e i)
    simpa only [lift_inl_coord_image, lift_inr_coord_image, mul_zero, Finset.sum_const_zero, add_zero] using h
  rintro (a | k)
  · exact congrFun fiberSumTensor a
  · exact hnew k

private theorem sum_lift_eq (hExp : DerivationBasisExpansion) (u : Derivation ℚ X'.K X'.K)
    (hu : ∀ x ∈ X'.κ, u x = 0) (c : Fin r → X'.K)
    (hc : ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    ∑ b : Fin r ⊕ NewCoordinateIndex ε, Sum.elim c (fun k : NewCoordinateIndex ε => u (X'.T k.1)) b • lift ε v b = u := by
  rw [← sub_eq_zero]
  apply derivation_eq_zero_of_vanishes hExp X'
  · intro y hy
    rw [Derivation.sub_apply, derivation_sum_smul_apply4]
    simp [lift_vanish_base ε v _ y hy, hu y hy]
  · intro l
    rw [Derivation.sub_apply, derivation_sum_smul_apply4, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hl : ∃ i, ε.e i = l
    · obtain ⟨i, rfl⟩ := hl
      simp only [lift_inl_coord_image, lift_inr_coord_image, mul_zero, Finset.sum_const_zero, add_zero]
      rw [ε.coord, hc, sub_self]
    · simp only [not_exists] at hl
      let k : NewCoordinateIndex ε := ⟨l, hl⟩
      have h0 : ∀ a, lift ε v (.inl a) (X'.T l) = 0 := fun a => lift_inl_coord_new ε v a k
      simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, lift_inr_coord]
      rw [Finset.sum_eq_single k (fun k' _ hk' => by
        rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one]
      exact sub_self _

private theorem lift_span_characterization (hExp : DerivationBasisExpansion) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) {r' : ℕ}
    (σ : Fin r' ≃ Fin r ⊕ NewCoordinateIndex ε) : DerivationExtensionCompatible ε v (lift ε v ∘ σ) := by
  intro u
  rw [σ.surjective.range_comp, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨fun y hy => ?_, fun a => β (.inl a), fun x => ?_⟩
    · rw [derivation_sum_smul_apply4]
      simp [lift_vanish_base ε v _ y hy]
    · rw [derivation_sum_smul_apply4, Fintype.sum_sum_type]
      simp [lift_inl_map ε v hκ, lift_inr_map ε v hκ]
  · rintro ⟨hu, c, hc⟩
    exact ⟨_, sum_lift_eq ε v hExp u hu c hc⟩

private theorem bracket_preserves_extension_condition (hWitness : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v))
    (u h : Derivation ℚ X'.K X'.K)
    (hu' : (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x))
    (hh' : (∀ x ∈ X'.κ, h x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, h (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    (∀ x ∈ X'.κ, ⁅u, h⁆ x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, ⁅u, h⁆ (ε.j x) = ∑ a, c a * ε.j (v a x) := by
  obtain ⟨hu, hAdmissible4, hcu⟩ := hu'
  obtain ⟨hh, ch, hch⟩ := hh'
  have hK : ∀ a b, ∃ k : Fin r → X.K, ∀ x, ⁅v a, v b⁆ x = ∑ e, k e * v e x := by
    intro a b
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).mp (hWitness a b)
    refine ⟨k, fun x => ?_⟩
    rw [← hk]
    simp
  choose K hK using hK
  refine ⟨fun x hx => by simp [Derivation.commutator_apply, hu x hx, hh x hx],
    fun e => u (ch e) - h (hAdmissible4 e) + ∑ a, ∑ b, ch a * hAdmissible4 b * ε.j (K b a e), fun x => ?_⟩
  have hQ : ∀ a b, ε.j (v b (v a x)) - ε.j (v a (v b x)) = ∑ e, ε.j (K b a e) * ε.j (v e x) := by
    intro a b
    rw [← map_sub, ← Derivation.commutator_apply, hK b a x, map_sum]
    simp only [map_mul]
  have hU : u (h (ε.j x)) = ∑ a, ch a * ∑ b, hAdmissible4 b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * u (ch a) := by
    rw [hch x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcu]
  have hH : h (u (ε.j x)) = ∑ a, hAdmissible4 a * ∑ b, ch b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * h (hAdmissible4 a) := by
    rw [hcu x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hch]
  have hAbsBound : ∑ e, (u (ch e) - h (hAdmissible4 e)) * ε.j (v e x) =
      ∑ a, ε.j (v a x) * u (ch a) - ∑ a, ε.j (v a x) * h (hAdmissible4 a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hLogLe : ∑ e, (∑ a, ∑ b, ch a * hAdmissible4 b * ε.j (K b a e)) * ε.j (v e x) =
      ∑ a, ∑ b, ch a * hAdmissible4 b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) := by
    simp_rw [hQ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  have hsplit : ∑ a, ∑ b, ch a * hAdmissible4 b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) =
      ∑ a, ch a * ∑ b, hAdmissible4 b * ε.j (v b (v a x)) - ∑ a, hAdmissible4 a * ∑ b, ch b * ε.j (v b (v a x)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Derivation.commutator_apply, hU, hH]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [hAbsBound, hLogLe, hsplit]
  ring

end Lift

theorem derivation_extension_holds : DerivationFrameExtensionReduction := by
  intro hExp _ X X' ε r g v hWitness
  let σ := (Fintype.equivFin (Fin r ⊕ NewCoordinateIndex ε)).symm
  have hP := lift_span_characterization ε v hExp hWitness.1 σ
  refine ⟨_, lift ε v ∘ σ, ⟨fun b y hy => lift_vanish_base ε v _ y hy,
    (lift_linearIndependent ε v hExp hWitness.1 hWitness.2.1).comp σ σ.injective, fun b l => ?_⟩, hP, fun c => ?_,
    fun hinv u hu h hh => ?_⟩
  · change AlgOfSize2 (g + 1) X'.y (lift ε v (σ b) (X'.T l))
    generalize σ b = c
    rcases c with a | k
    · by_cases hl : ∃ i, ε.e i = l
      · obtain ⟨i, rfl⟩ := hl
        rw [lift_inl_coord_image]
        exact alg_of_size_succ (ε.size g _ (hWitness.2.2 a i))
      · simp only [not_exists] at hl
        rw [lift_inl_coord_new ε v a ⟨l, hl⟩]
        exact algOfSize_zero7 _ g
    · rw [lift_inr_coord]
      split_ifs
      · exact algOfSize_one3 _ g
      · exact algOfSize_zero7 _ g
  · refine ⟨∑ a, c a • lift ε v (.inl a), (hP _).mpr ⟨fun y hy => ?_, c, fun x => ?_⟩, fun x => ?_⟩ <;>
      rw [derivation_sum_smul_apply4]
    · simp [lift_vanish_base ε v _ y hy]
    · simp [lift_inl_map ε v hWitness.1]
    · simp [lift_inl_map ε v hWitness.1]
  · exact (hP _).mpr (bracket_preserves_extension_condition ε v hinv.2 u h ((hP u).mp hu) ((hP h).mp hh))

end ArithmeticCore.V.Main7.stages2
