/- Reading edition
Develops block decompositions of period coordinates and constructs symplectic bases for
integral alternating forms to normalize full lattices with positive Hermitian pairings.
-/

import P.ExplicitBounds.H.HolomorphicLiftsFromAdditionLaws
import P.ExplicitBounds.T.ThetaProductReflectionIdentities

namespace ArithBounds.CoordinateBoundParameters.torsionInput

open Matrix Complex ComplexConjugate
variable {m n M M' κ κ' : ℕ} {σ : RingAut ℂ}
section
open Filter Topology

theorem smul_mem_of_rescaled_limit2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : AddSubgroup V}
    (hc : IsClosed (S : Set V)) {g : ℕ → V} (hg : ∀ n, g n ∈ S) {r : ℕ → ℝ} (hDivNe : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) {w : V} (hw : Tendsto (fun n => (r n)⁻¹ • g n) atTop (𝓝 w))
    (s : ℝ) : s • w ∈ S := by
  have t : Tendsto (fun n => (⌊s / r n⌋ : ℝ) * r n) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => s - r n) (h := fun _ => s)
      (by simpa using hr.const_sub s) tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have := (div_lt_iff₀ (hDivNe n)).1 (Int.lt_floor_add_one (s / r n))
      simp only
      linarith
    · exact (le_div_iff₀ (hDivNe n)).1 (Int.floor_le _)
  refine hc.mem_of_tendsto (t.smul hw) (Eventually.of_forall fun n => ?_)
  rw [smul_smul, mul_inv_cancel_right₀ (hDivNe n).ne', Int.cast_smul_eq_zsmul]
  exact S.zsmul_mem (hg n) _

end

end ArithBounds.CoordinateBoundParameters.torsionInput

namespace ArithBounds.CoordinateBoundParameters

open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def rationalBlockProjection (i : ι) : RationalCoordinatePair (Σ i, n i) →ₗ[ℚ] RationalCoordinatePair (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def assembleRationalBlocks (a : ∀ i, RationalCoordinatePair (n i)) : RationalCoordinatePair (Σ i, n i) :=
  (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

def vectorBlock3 {R : Type} (x : (Σ i, n i) → R) (i : ι) : n i → R := fun t => x ⟨i, t⟩

def pairBlock2 {R : Type} (a : ((Σ i, n i) → R) × ((Σ i, n i) → R)) (i : ι) :
    (n i → R) × (n i → R) :=
  (vectorBlock3 a.1 i, vectorBlock3 a.2 i)

omit [DecidableEq ι] [∀ i, DecidableEq (n i)] in
theorem dot_product_eq_sum_blocks {R : Type} [CommRing R] (x y : (Σ i, n i) → R) :
    x ⬝ᵥ y = ∑ i, vectorBlock3 x i ⬝ᵥ vectorBlock3 y i := Fintype.sum_sigma _

omit [∀ i, DecidableEq (n i)] in
theorem block_diagonal_mul_vec_block {R : Type} [CommRing R] (A : ∀ i,
    Matrix (n i) (n i) R) (x : (Σ i, n i) → R) (i) :
    vectorBlock3 (blockDiagonal' A *ᵥ x) i = A i *ᵥ vectorBlock3 x i := by
  funext t
  change blockDiagonal' A ⟨i, t⟩ ⬝ᵥ x = _
  rw [dot_product_eq_sum_blocks, Finset.sum_eq_single i (fun i' _ c => ?_) (by simp)]
  · exact congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_eq _ _ _ _)
  · exact (congrArg (· ⬝ᵥ _) (funext fun s => blockDiagonal'_apply_ne _ _ _ c.symm)).trans
      (zero_dotProduct _)

section
variable {Ω : ∀ i, Matrix (n i) (n i) ℂ}

omit [∀ i, DecidableEq (n i)] in
theorem period_block_diagonal (a : RealCoordinatePair (Σ i, n i)) (i) :
    vectorBlock3 (periodMap (blockDiagonal' Ω) a) i = periodMap (Ω i) (pairBlock2 a i) :=
  congrArg (· + complexifyVector (vectorBlock3 a.2 i)) (block_diagonal_mul_vec_block Ω
    (complexifyVector a.1) i)

omit [∀ i, DecidableEq (n i)] in
theorem siegel_block_diagonal (h : ∀ i, IsPeriodMatrix (Ω i)) :
    IsPeriodMatrix (blockDiagonal' Ω) := by
  have s : (blockDiagonal' Ω).IsSymm := by
    rw [IsSymm, blockDiagonal'_transpose]
    simp only [fun i => (h i).1.eq]
  refine ⟨s, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (s.map _)) fun x hx => ?_⟩
  obtain ⟨⟨i, t⟩, hi⟩ := Function.ne_iff.1 hx
  rw [blockDiagonal'_map _ _ Complex.zero_im, star_trivial, dot_product_eq_sum_blocks]
  simp only [block_diagonal_mul_vec_block]
  exact Finset.sum_pos' (fun i _ => (h i).2.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, (h i).2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨t, hi⟩)⟩

end

theorem character_finset_sum {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ}
    {E : ℚ → k}
    {θ : RationalCoordinatePair m → k} (h : RationalThetaLaws r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

theorem rational_block_decomposition (a b : RationalCoordinatePair (Σ i, n i)) (x : ∀ i, RationalCoordinatePair (n i)) :
    (∀ i, rationalBlockProjection i (assembleRationalBlocks x) = x i) ∧
    (assembleRationalBlocks fun i => rationalBlockProjection i a) = a ∧ rationalSymplecticPairing a b = ∑ i,
      rationalSymplecticPairing (rationalBlockProjection i a) (rationalBlockProjection i b) ∧
      (a ∈ integerLattice2 _ ↔ ∀ i, rationalBlockProjection i a ∈ integerLattice2 _) := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · simp only [rationalSymplecticPairing, dot_product_eq_sum_blocks, ← Finset.sum_sub_distrib]
    rfl
  · simp only [integerLattice2, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ,
      true_imp_iff,
      Sigma.forall, forall_and]
    rfl

theorem symplectic_eq_sum_blocks (a b : RationalCoordinatePair (Σ i, n i)) :
    rationalSymplecticPairing a b = ∑ i, rationalSymplecticPairing (rationalBlockProjection i a) (rationalBlockProjection i b) :=
  (rational_block_decomposition a b 0).2.2.1

theorem mem_lattice_iff_blocks {a : RationalCoordinatePair (Σ i, n i)} :
    a ∈ integerLattice2 _ ↔ ∀ i, rationalBlockProjection i a ∈ integerLattice2 _ :=
  (rational_block_decomposition a a 0).2.2.2

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem eq_of_block_projections_eq {a b : RationalCoordinatePair (Σ i, n i)} (h : ∀ i, rationalBlockProjection i a = rationalBlockProjection i b) :
    a = b :=
  congrArg assembleRationalBlocks (funext h)

def blockDiagonalMap (U : ∀ i, RationalCoordinatePair (n i) →ₗ[ℚ] RationalCoordinatePair (n i)) :
    RationalCoordinatePair (Σ i, n i) →ₗ[ℚ] RationalCoordinatePair (Σ i, n i) where
  toFun a := assembleRationalBlocks fun i => U i (rationalBlockProjection i a)
  map_add' a b := eq_of_block_projections_eq fun i => by
    rw [map_add]; exact (U i ∘ₗ rationalBlockProjection i).map_add a b
  map_smul' c a := eq_of_block_projections_eq fun i => by
    rw [map_smul]; exact (U i ∘ₗ rationalBlockProjection i).map_smul c a

noncomputable def periodHom {m : Type} [Fintype m] [DecidableEq m] (Ω : Matrix m m ℂ) :
    RationalCoordinatePair m →+ m → ℂ :=
  AddMonoidHom.mk' (fun a => periodMap Ω (rationalToRealPair a)) fun a b => by
    rw [← period_map_add]
    congr 1
    ext <;> simp [rationalToRealPair]

end ArithBounds.CoordinateBoundParameters

section

open ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r l : ℕ} {E : ℚ →
    k} {θ : RationalCoordinatePair n → k}
  {L : AddSubgroup (RationalCoordinatePair n)} {R : Finset (RationalCoordinatePair n)}

theorem character_map_zero (h : RationalThetaLaws r E θ) : E 0 = 1 := by
  simpa [h.add, h.one] using (h.add 1 0).symm

theorem character_map_nat_mul (h : RationalThetaLaws r E θ) (m : ℕ) (t : ℚ) :
    E (m * t) = E t ^ m := by
  induction m with
  | zero => simpa using character_map_zero h
  | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, ih, pow_succ]

theorem character_twice_int (h : RationalThetaLaws r E θ) (z : ℤ) : E (2 * z) = 1 := by
  have e : ∀ m : ℕ, E (2 * m) = 1 := fun m => by
    have := character_map_nat_mul h (2 * m) 1
    rw [h.one, pow_mul] at this
    simpa using this
  obtain ⟨m, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact e m
  · have := h.add (2 * (-m : ℤ)) (2 * m)
    rw [e, mul_one] at this
    rw [← this, ← character_map_zero h]
    congr 1
    push_cast
    ring

theorem theta_laws_map (h : RationalThetaLaws r E θ) {k' : Type} [Field k'] (g : k →+* k') :
    RationalThetaLaws r (fun t => g (E t)) fun a => g (θ a) :=
  RationalThetaLaws.map_of_injective_and_smul (f := RingHom.id k) (fun _ _ e => e) g one_ne_zero (by simpa using h)

theorem dot_product_nsmul_pair (m : ℕ) (x : RationalCoordinatePair n) :
    (m • x).1 ⬝ᵥ (m • x).2 = m ^ 2 * (x.1 ⬝ᵥ x.2) := by
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem exists_nsmul_eq_rational_pair {m : ℕ} (hm : m ≠ 0) (a : RationalCoordinatePair n) : ∃ b, a = m • b :=
    ⟨(m : ℚ)⁻¹ • a, by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]⟩

theorem exists_lattice_shift_trivial_phase2 (h : RationalThetaLaws r E θ) {U : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n}
    {m : ℕ} (hm : m ≠ 0)
    (hU : ∀ a, (2 * m ^ 2) • a ∈ integerLattice2 n → U a - a ∈ integerLattice2 n) {a : RationalCoordinatePair n}
      (ha : m • a ∈ integerLattice2 n) :
    ∃ y ∈ integerLattice2 n, U a = a + y ∧ E (y.1 ⬝ᵥ y.2 + rationalSymplecticPairing a y) = 1 := by
  obtain ⟨b, rfl⟩ := exists_nsmul_eq_rational_pair (m := 2 * m) (by positivity) a
  have hμ := hU b (by rwa [smul_smul, show m * (2 * m) = 2 * m ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := lattice_pairing_and_dot_integral2 ha hμ
  refine ⟨_, nsmul_mem hμ (2 * m), by rw [smul_sub, add_sub_cancel, map_nsmul], ?_⟩
  generalize (2 * m) • b = a at e1
  rw [← character_twice_int h (2 * m ^ 2 * t + s), dot_product_nsmul_pair, e2]
  congr 1
  simp only [rational_pairing_eq_form, map_nsmul, LinearMap.smul_apply] at e1 ⊢
  simp only [nsmul_eq_mul] at e1 ⊢
  push_cast
  linear_combination 2 * e1

end

theorem padic_norm_nat_eq_one_of_not_dvd2 {p D : ℕ} [Fact p.Prime] (h : ¬ p ∣ D) :
    ‖(D : PadicAlgCl p)‖ = 1 :=
  le_antisymm (IsUltrametricDist.norm_natCast_le_one _ D) (not_lt.1 fun l =>
    h (torsionInput.norm_natCast_lt_one_iff_dvd.1 l))

end ArithBounds.CoordinateBoundParameters

end

section

open ArithBounds.ThetaUniformization ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters.Torsion7

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : AlgebraicIntermediateField}
  {e : RationalAlgebraicClosure →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (RealCoordinatePair (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × RealCoordinatePair (Fin g))}
section
variable {W : Type} [AddCommGroup W] {β : W →ₗ[ℤ] W →ₗ[ℤ] ℤ}

structure PartialSymplecticBasis (β : W →ₗ[ℤ] W →ₗ[ℤ] ℤ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e f : κ → W) (d : κ → ℕ) : Prop where
  pos : ∀ i, d i ≠ 0
  hIdem4 : ∀ i j, β (e i) (e j) = 0
  thetaPowerProducts : ∀ i j, β (f i) (f j) = 0
  hEq6 : ∀ i j, β (e i) (f j) = if i = j then (d i : ℤ) else 0
  dec : ∀ w, ∃ (a b : κ → ℤ) (u : W), w = ∑ i, a i • e i + ∑ i, b i • f i + u ∧
    ∀ j, β u (e j) = 0 ∧ β u (f j) = 0

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e f : κ → W} {d : κ → ℕ}

theorem PartialSymplecticBasis.exists_extension_of_nonzero_orthogonal (alt : ∀ u v, β u v = -β v u) (nd : ∀ u,
    (∀ v, β u v = 0) → u = 0)
    (G : PartialSymplecticBasis β e f d) {w : W} (w0 : w ≠ 0) (hw : ∀ j, β w (e j) = 0 ∧
      β w (f j) = 0) :
    ∃ (e' f' : Option κ → W) (d' : Option κ → ℕ), PartialSymplecticBasis β e' f' d' := by
  classical
  let C : W → Prop := fun u => ∀ j, β u (e j) = 0 ∧ β u (f j) = 0
  have ex : ∃ n : ℕ, n ≠ 0 ∧ ∃ x y, C x ∧ C y ∧ β x y = n := by
    obtain ⟨y, hy⟩ := not_forall.1 (mt (nd w) w0)
    obtain ⟨a, b, u, rfl, hu⟩ := G.dec y
    replace hy : β w u ≠ 0 := by simpa [hw] using hy
    refine ⟨(β w u).natAbs, by simpa using hy, ?_⟩
    rcases Int.natAbs_eq (β w u) with c | c
    · exact ⟨w, u, hw, hu, c⟩
    · exact ⟨u, w, hu, hw, by rw [alt]; omega⟩
  obtain ⟨n0, x, y, hx, hy, hPairing12⟩ := Nat.find_spec ex
  have hVanishBelowMin : ∀ x y, C x → C y → 0 ≤ β x y → β x y < Nat.find ex → β x y = 0 := fun x y a b c l =>
    by_contra fun k => Nat.find_min ex (m := (β x y).toNat) (by omega)
      ⟨by omega, x, y, a, b, by omega⟩
  generalize Nat.find ex = n at *
  have z0 : ∀ u, β u u = 0 := fun u => by have := alt u u; omega
  have hPairZero : ∀ {v}, C v → ∀ j, β (e j) v = 0 ∧ β (f j) v = 0 := fun h j => by
    rw [alt (e j), alt (f j)]; simp [h j]
  have hClosedSub : ∀ {u v} (q : ℤ), C u → C v → C (u - q • v) := fun q a b j => by simp [a j, b j]
  have n1 : (0 : ℤ) < n := by omega
  refine ⟨(·.elim x e), (·.elim y f), (·.elim n d), ?_, ?_, ?_, ?_, fun w => ?_⟩
  · rintro (_ | i)
    exacts [n0, G.pos i]
  · rintro (_ | i) (_ | j) <;> simp [z0, hx _, hPairZero hx, G.hIdem4]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy _, hPairZero hy, G.thetaPowerProducts]
  · rintro (_ | i) (_ | j) <;> simp [hPairing12, hx _, hPairZero hy, G.hEq6]
  · obtain ⟨a, b, u, rfl, hu⟩ := G.dec w
    have e1 : β (u - (β u y / n) • x) y = β u y % n := by simp [hPairing12, Int.emod_def, mul_comm]
    have e2 : β x (u - (β x u / n) • y) = β x u % n := by simp [hPairing12, Int.emod_def, mul_comm]
    have hSubFirst := hVanishBelowMin _ _ (hClosedSub _ hu hx) hy (e1 ▸ Int.emod_nonneg _ n1.ne') (e1 ▸ Int.emod_lt_of_pos _ n1)
    have hSubSecond := hVanishBelowMin _ _ hx (hClosedSub _ hu hy) (e2 ▸ Int.emod_nonneg _ n1.ne') (e2 ▸ Int.emod_lt_of_pos _ n1)
    refine ⟨(·.elim (β u y / n) a), (·.elim (β x u / n) b), u - (β u y / n) • x - (β x u / n) • y,
      by simp only [Fintype.sum_option, Option.elim]; abel, ?_⟩
    rintro (_ | j)
    · constructor
      · rw [alt, neg_eq_zero]; simpa [z0] using hSubSecond
      · simpa [z0] using hSubFirst
    · exact hClosedSub _ (hClosedSub _ hu hx) hy j

theorem PartialSymplecticBasis.linear_independent_sum_elim (hSkew : ∀ u v,
    β u v = -β v u) (G : PartialSymplecticBasis β e f d) :
    LinearIndependent ℤ (Sum.elim e f) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.thetaPowerProducts, G.hEq6, G.pos] using congrArg (fun v => β v (f i)) ha
  · simpa [G.hIdem4, G.hEq6, G.pos] using congrArg (β (e i)) ha

theorem exists_integral_symplectic_basis [Module.Finite ℤ W] [Module.Free ℤ W] (alt : ∀ u v,
    β u v = -β v u)
    (nd : ∀ u, (∀ v, β u v = 0) → u = 0) (hc : Module.finrank ℤ W = 2 * g) :
    ∃ (e f : Fin g → W) (d : Fin g → ℕ), (∀ i, d i ≠ 0) ∧ (∀ i j, β (e i) (e j) = 0) ∧
      (∀ i j, β (f i) (f j) = 0) ∧ (∀ i j, β (e i) (f j) = if i = j then (d i : ℤ) else 0) ∧
      ∀ w, ∃ a b : Fin g → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := by
  obtain ⟨κ, _, _, e, f, d, G, full⟩ : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (e f : κ → W) (d : κ → ℕ), PartialSymplecticBasis β e f d ∧
        ∀ w, (∀ j, β w (e j) = 0 ∧ β w (f j) = 0) → w = 0 := by
    by_contra! h
    have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e f : κ → W)
        (d : κ → ℕ), PartialSymplecticBasis β e f d ∧ n ≤ Fintype.card κ := fun n => by
      induction n with
      | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, Empty.elim,
          ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
            fun w => ⟨0, 0, w, by simp, fun i => i.elim⟩⟩, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨κ, _, _, e, f, s, G, hn⟩ := ih
        obtain ⟨w, hw, w0⟩ := h κ _ _ e f s G
        obtain ⟨e', f', s', G'⟩ := G.exists_extension_of_nonzero_orthogonal alt nd w0 hw
        exact ⟨_, inferInstance, inferInstance, e', f', s', G', by simpa using hn⟩
    obtain ⟨κ, _, _, e, f, s, G, hn⟩ := key (Module.finrank ℤ W + 1)
    have := (G.linear_independent_sum_elim alt).fintype_card_le_finrank
    rw [Fintype.card_sum] at this
    omega
  have sp : ∀ w, ∃ a b : κ → ℤ, w = ∑ i, a i • e i + ∑ i, b i • f i := fun w => by
    obtain ⟨a, b, u, rfl, hu⟩ := G.dec w
    exact ⟨a, b, by rw [full u hu, add_zero]⟩
  have hk : Fintype.card κ = g := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk (G.linear_independent_sum_elim alt) fun w _ => by
      obtain ⟨a, b, rfl⟩ := sp w
      exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨.inl i, rfl⟩)) (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩)))
    rw [Fintype.card_sum] at this
    omega
  let ε := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨e ∘ ε, f ∘ ε, d ∘ ε, fun i => G.pos _, fun i j => G.hIdem4 _ _, fun i j => G.thetaPowerProducts _ _,
    fun i j => by simp [G.hEq6], fun w => ?_⟩
  obtain ⟨a, b, rfl⟩ := sp w
  exact ⟨a ∘ ε, b ∘ ε, by rw [← ε.sum_comp, ← ε.sum_comp]; rfl⟩

end

theorem exists_normalized_period_matrix (k : IsFullLattice Λ) (h : H.PosDef) (h₁ : ∀ l ∈ Λ,
    ∀ l' ∈ Λ, ∃ n : ℤ, (hermitianPairing H l l').im = n) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (m : ℕ) (x : ℝ), IsPeriodMatrix Ω ∧ N.det ≠ 0 ∧ m ≠ 0 ∧
      (∀ a, N *ᵥ periodMap Ω a ∈ Λ → a ∈ standardLattice g) ∧ (∀ a ∈ standardLattice g,
        N *ᵥ periodMap Ω (m • a) ∈ Λ) ∧
      (∀ a b, symplecticPairing3 a b = x * (hermitianPairing H (N *ᵥ periodMap Ω a)
        (N *ᵥ periodMap Ω b)).im) ∧
      ((∀ p : ℕ, p.Prime → ∀ l ∈ Λ, (∀ l' ∈ Λ, ∃ n : ℤ, (hermitianPairing H l l').im = p * n) →
        ∃ l' ∈ Λ, l = p • l') → m = 1 ∧ x = 1) := by
  classical
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := k.1
  have : IsZLattice ℝ L := ⟨k.2⟩
  let E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun z y => (hermitianPairing H z y).im)
    (fun _ _ _ => by simp [hermitianPairing, mulVec_add]) (fun _ _ _ => by
      simp [hermitianPairing, mulVec_smul])
    (fun _ _ _ => by simp [hermitianPairing]) (fun _ _ _ => by simp [hermitianPairing])
  have hE : ∀ z y, (hermitianPairing H z y).im = E z y := fun _ _ => rfl
  have alt : ∀ z y, E z y = -E y z := fun z y => by
    have : hermitianPairing H z y = star (hermitianPairing H y z) := by
      simp only [hermitianPairing]
      rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec, h.1.eq]
    rw [← hE, ← hE, this]; simp
  choose B hB using fun x y : L => h₁ x x.2 y y.2
  simp only [hE] at hB ⊢
  let β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ := LinearMap.mk₂ ℤ B
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB]))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB, -zsmul_eq_mul]; simp))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB]))
    (fun _ _ _ => Int.cast_injective (α := ℝ) (by simp [← hB, -zsmul_eq_mul]; simp))
  replace hB : ∀ x y : L, E x y = β x y := hB
  obtain ⟨e, f, d, d0, hIdem4, thetaPowerProducts, hEq6, sp⟩ := exists_integral_symplectic_basis (g := g) (β := β)
    (fun u v => Int.cast_injective (α := ℝ) (by rw [Int.cast_neg, ← hB, ← hB, alt])) (fun u hu => by
      have h1 : E u = 0 := LinearMap.ext_on k.2 fun y hy => by
        simpa [hu] using hB u ⟨y, hy⟩
      apply Subtype.ext
      by_contra h0
      have h2 := h.dotProduct_mulVec_pos h0
      have h3 : (hermitianPairing H u (Complex.I • u.1)).im = 0 := LinearMap.congr_fun h1 _
      simp only [hermitianPairing, star_smul, smul_dotProduct] at h3
      exact (Complex.pos_iff.1 h2).1.ne' (by simpa using h3))
    (by rw [ZLattice.rank ℝ, Module.finrank_pi_fintype]; simp [mul_comm])
  have d1 : ∀ i, (d i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (d0 i)
  let x : Fin g → Fin g → ℂ := fun i => e i
  let y : Fin g → Fin g → ℂ := fun i => (d i : ℝ)⁻¹ • (f i).1
  have hXIsotropic : ∀ i j, E (x i) (x j) = 0 := fun i j => by simp [x, hB, hIdem4]
  have hYIsotropic : ∀ i j, E (y i) (y j) = 0 := fun i j => by simp [y, hB, thetaPowerProducts]
  have hPairing12 : ∀ i j, E (x i) (y j) = if i = j then 1 else 0 := fun i j => by
    simp only [x, y, map_smul, hB, hEq6]
    split_ifs with c <;> simp [c, d1]
  have yx : ∀ i j, E (y i) (x j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, hPairing12]; split_ifs <;> simp
  have gram : ∀ (x y : Fin g → Fin g → ℂ) i j, (((of y)ᵀᴴ * H * (of x)ᵀ) i j).im = E (x j) (y i) :=
    fun x y i j => by
      rw [← hE, Matrix.mul_assoc]
      simp [hermitianPairing, mul_apply, dotProduct, mulVec]
  obtain ⟨n0, sg⟩ := det_ne_zero_and_period_matrix2 (N := (of y)ᵀ) (E := (of x)ᵀ) h one_pos
    (fun i j => by rw [gram, hYIsotropic]) (fun i j => by rw [gram, hXIsotropic])
    (fun i j => by rw [gram, hPairing12]; simp only [eq_comm])
  have hInvCancel := mul_nonsing_inv_cancel_left _ (of x)ᵀ n0.isUnit
  generalize (of y)ᵀ⁻¹ * (of x)ᵀ = Ω at sg hInvCancel
  have col : ∀ (x : Fin g → Fin g → ℂ) (a : Fin g → ℝ), (of x)ᵀ *ᵥ complexifyVector a = ∑ i,
    a i • x i :=
    fun x a => by
      ext i
      simp [mulVec, dotProduct, complexifyVector, mul_comm]
  have pl : ∀ a, (of y)ᵀ *ᵥ periodMap Ω a = ∑ i, a.1 i • x i + ∑ i, a.2 i • y i := fun a => by
    rw [periodMap, mulVec_add, mulVec_mulVec, hInvCancel, col, col]
  have hMulVecInj : Function.Injective (of y)ᵀ.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 n0.isUnit)
  refine ⟨Ω, (of y)ᵀ, ∏ i, d i, 1, sg, n0, Finset.prod_ne_zero_iff.2 fun i _ => d0 i,
    fun a ha => ?_, fun a ha => ?_, fun a b => ?_, fun u => ⟨Finset.prod_eq_one fun i _ => ?_, rfl⟩⟩
  · obtain ⟨s, t, hWitness⟩ := sp ⟨_, ha⟩
    have : (of y)ᵀ *ᵥ periodMap Ω a = (of y)ᵀ *ᵥ periodMap Ω (integerToRealPair (s, fun i =>
      t i * d i)) := by
      refine (congrArg Subtype.val hWitness).trans ?_
      rw [pl]
      simp [integerToRealPair, x, y, smul_smul, d1, Int.cast_smul_eq_zsmul]
    rw [period_map_injective2 sg (hMulVecInj this)]
    exact AddSubgroup.subset_closure ⟨_, rfl⟩
  · induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨l, rfl⟩ := ha
      rw [pl]
      refine add_mem (sum_mem fun i _ => ?_) (sum_mem fun i _ => ?_)
      · convert Λ.zsmul_mem (e i).2 ((∏ i, d i : ℕ) * l.1 i) using 1
        rw [← Int.cast_smul_eq_zsmul ℝ]
        simp [integerToRealPair, x]
      · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
        convert Λ.zsmul_mem (f i).2 (c * l.2 i) using 1
        rw [← Int.cast_smul_eq_zsmul ℝ, hc, smul_smul]
        congr 1
        have := d1 i
        simp [integerToRealPair]
        field_simp
    | zero => rw [smul_zero, pl]; simp
    | add a b _ _ ha hb => rw [smul_add, period_map_add, mulVec_add]; exact add_mem ha hb
    | neg a _ ha =>
      rw [smul_neg, period_map_neg, mulVec_neg]; exact neg_mem ha
  · simp [pl, symplecticPairing3, LinearMap.sum_apply, hXIsotropic, hYIsotropic, hPairing12, yx, dotProduct, mul_comm,
      sub_eq_add_neg]
  · by_contra c
    obtain ⟨p, hp, q, hq⟩ := Nat.exists_prime_and_dvd c
    obtain ⟨l, hl, k⟩ := u p hp _ (e i).2 fun l hl => by
      obtain ⟨s, t, hWitness⟩ := sp ⟨l, hl⟩
      refine ⟨q * t i, (hB (e i) ⟨l, hl⟩).trans ?_⟩
      simp [hWitness, hIdem4, hEq6, hq]
      ring
    obtain ⟨s, t, hWitness⟩ := sp ⟨l, hl⟩
    have := hEq6 i i
    rw [show e i = p • ⟨l, hl⟩ from Subtype.ext k, hWitness] at this
    replace this : (p * s i - 1 : ℤ) * d i = 0 := by
      simp [LinearMap.sum_apply, thetaPowerProducts, hEq6] at this
      linear_combination this
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨s i, (sub_eq_zero.1 ((mul_eq_zero.1
      this).resolve_right (Nat.cast_ne_zero.2 (d0 i)))).symm⟩)

end ArithBounds.CoordinateBoundParameters.Torsion7

end
