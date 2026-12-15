/- Reading edition
Bounds degrees of generated fields by finite data distinguishing automorphisms on
generators and extracts a nonzero element of prime order from a bounded finite subgroup.
-/

import Mathlib
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.IsMollifier
open IntermediateField Module

theorem exists_fiber_sum_ge_div {α C : Type} (P : Finset α) (t : Finset C) (f : α → C) (w : α → ℝ) (hf : ∀ p ∈ P, f p ∈ t) {Ω : ℝ} {N : ℕ} (hOmegaPos8 : 0 < Ω) (hN : t.card ≤ N)
    (h : Ω ≤ ∑ p ∈ P, w p) : ∃ p₀ ∈ P, ∃ P' : Finset α, Ω / N ≤ ∑ p ∈ P', w p ∧ ∀ p ∈ P', p ∈ P ∧ f p = f p₀ := by
  classical
  obtain ⟨q, hq⟩ := Finset.nonempty_of_sum_ne_zero (hOmegaPos8.trans_le h).ne'
  have hPos13 : (0 : ℝ) < N := Nat.cast_pos.2 ((Finset.card_pos.2 ⟨_, hf q hq⟩).trans_le hN)
  obtain ⟨y, -, hy⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum (w := w) (b := Ω / N) hf ⟨_, hf q hq⟩ (by
    rw [nsmul_eq_mul]
    exact ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (div_pos hOmegaPos8 hPos13).le).trans_eq (mul_div_cancel₀ _ hPos13.ne')).trans h)
  obtain ⟨p₀, h₀⟩ := Finset.nonempty_of_sum_ne_zero ((div_pos hOmegaPos8 hPos13).trans_le hy).ne'
  rw [Finset.mem_filter] at h₀
  exact ⟨p₀, h₀.1, _, hy, fun p m => ⟨(Finset.mem_filter.1 m).1, (Finset.mem_filter.1 m).2.trans h₀.2.symm⟩⟩

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem indexWeight [CharZero F] [IsAlgClosed E] [Algebra.IsAlgebraic F E] {G : Set E} (hG : G.Finite) {C : Type} (t : Finset C) (f : (E ≃ₐ[F] E) → C)
    (hf : ∀ γ, f γ ∈ t) (h : ∀ γ γ', f γ = f γ' → ∀ z ∈ G, γ z = γ' z) : FiniteDimensional F (adjoin F G) ∧ finrank F (adjoin F G) ≤ t.card := by
  have := hG.to_subtype
  have fd : FiniteDimensional F (adjoin F G) := finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : IsAlgClosure F E := ⟨inferInstance, inferInstance⟩
  have ex : ∀ φ : adjoin F G →ₐ[F] E, ∃ γ : E ≃ₐ[F] E, ∀ z : adjoin F G, γ z = φ z := fun φ =>
    ⟨AlgEquiv.ofBijective (φ.liftNormal E) (AlgHom.normal_bijective F E E _), fun z => φ.liftNormal_commutes E z⟩
  choose γ hγ using ex
  refine ⟨fd, ?_⟩
  rw [← AlgHom.card F (adjoin F G) E, ← Finset.card_univ]
  exact Finset.card_le_card_of_injOn (fun φ => f (γ φ)) (fun φ _ => hf _) fun φ _ φ' _ e =>
    adjoin_algHom_ext F fun x hx => (hγ φ _).symm.trans ((h _ _ e x hx).trans (hγ φ' ⟨x, subset_adjoin F G hx⟩))

theorem ringEquiv_eq_on_adjoin {G : Set E} (s s' : E ≃+* E) (h : ∀ c : F, s (algebraMap F E c) = s' (algebraMap F E c)) (h' : ∀ z ∈ G, s z = s' z) {z : E} (m : z ∈ adjoin F G) :
    s z = s' z := by
  induction m using adjoin_induction with
  | mem x m => exact h' x m
  | algebraMap c => exact h c
  | add x y _ _ p q => rw [map_add, map_add, p, q]
  | inv x _ p => rw [map_inv₀, map_inv₀, p]
  | mul x y _ _ p q => rw [map_mul, map_mul, p, q]

theorem exists_intermediate_field_finrank_le_card {k : IntermediateField F E} [CharZero F] [IsAlgClosed E] [Algebra.IsAlgebraic F E] [FiniteDimensional F k] {G : Set E} (hG : G.Finite) {C : Type} (t : Finset C)
    (f : ∀ γ : E ≃+* E, (∀ z ∈ k, γ z = z) → C) (hf : ∀ γ a, f γ a ∈ t) (h : ∀ γ a γ' a', f γ a = f γ' a' → ∀ z ∈ G, γ z = γ' z) :
    ∃ k' : IntermediateField F E, k ≤ k' ∧ G ⊆ k' ∧ FiniteDimensional F k' ∧ finrank F k' ≤ finrank F k * t.card ∧
      ∀ s s' : E ≃+* E, (∀ z ∈ k, s z = s' z) → (∀ z ∈ G, s z = s' z) → ∀ z ∈ k', s z = s' z := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.tower_top (K := F) k
  obtain ⟨fd, le⟩ := indexWeight (F := k) hG t (fun γ => f γ.toRingEquiv fun z m => γ.commutes ⟨z, m⟩) (fun _ => hf _ _) fun γ γ' e => h _ _ _ _ e
  have hFiniteDim : FiniteDimensional F (adjoin k G) := Module.Finite.trans k _
  have e : finrank F k * finrank k (adjoin k G) = finrank F (adjoin k G) := finrank_mul_finrank F k _
  exact ⟨(adjoin k G).restrictScalars F, fun z m => (adjoin k G).algebraMap_mem ⟨z, m⟩, subset_adjoin k G, hFiniteDim, e.ge.trans (Nat.mul_le_mul_left _ le),
    fun s s' a b z m => ringEquiv_eq_on_adjoin (F := k) s s' (fun c => a c c.2) b m⟩

theorem up {x y : ℕ} (h : 2 ≤ x) (e : (x ^ x ^ x ^ x ^ x).factorial ≤ y) : x ^ x ≤ y :=
  ((Nat.pow_le_pow_right (by omega) (Nat.le_self_pow (by positivity) x)).trans (Nat.self_le_factorial _)).trans e

theorem pow_mul_pow_le_of_self_pow_le {Z R β M a b x y l : ℕ} (hTwoLeZ2 : 2 ≤ Z) (h : M + β + 5 ≤ R) (h1 : R + 9 ≤ x) (h2 : a ≤ x) (h3 : b ≤ x) (h4 : 2 ^ R ≤ x) (h5 : x ^ x ≤ y)
    (hl : l ≤ (4 * (Z * 2 ^ (R + 1)) ^ a + β + 2) ^ 2 ^ M) : (Z * l ^ (R + 1)) ^ b ≤ Z ^ y := by
  have QuadrilateralValuationData : 0 < Z := by omega
  have p1 : Z * 2 ^ (R + 1) ≤ Z ^ x := (Nat.mul_le_mul_left Z (Nat.pow_le_pow_left hTwoLeZ2 _)).trans ((pow_succ' Z _).ge.trans (Nat.pow_le_pow_right QuadrilateralValuationData (by omega)))
  have p2 : (Z * 2 ^ (R + 1)) ^ a ≤ Z ^ (x * x) := (Nat.pow_le_pow_left p1 a).trans ((pow_mul Z x a).ge.trans (Nat.pow_le_pow_right QuadrilateralValuationData (Nat.mul_le_mul_left x h2)))
  have hStep16 : β + 2 ≤ Z ^ (x * x) := (Nat.lt_pow_self (by omega)).le.trans (Nat.pow_le_pow_right QuadrilateralValuationData (by nlinarith))
  have hSucc : 2 ^ 3 * Z ^ (x * x) ≤ Z ^ (x + x * x) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hTwoLeZ2 3).trans (Nat.pow_le_pow_right QuadrilateralValuationData (by omega)))
  have hAux12 : l ≤ Z ^ ((x + x * x) * x) := hl.trans ((Nat.pow_le_pow_left (by omega) _).trans ((pow_mul Z (x + x * x) _).ge.trans
    (Nat.pow_le_pow_right QuadrilateralValuationData (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right two_pos (by omega)).trans h4)))))
  have hScaledG : Z * l ^ (R + 1) ≤ Z ^ ((x + x * x) * x * x + 1) := by
    rw [pow_succ' Z, pow_mul]
    exact Nat.mul_le_mul_left Z ((Nat.pow_le_pow_left hAux12 _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  refine (Nat.pow_le_pow_left hScaledG b).trans ((pow_mul Z _ b).ge.trans (Nat.pow_le_pow_right QuadrilateralValuationData (le_trans ?_ ((Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ x)).trans h5))))
  obtain ⟨u, rfl⟩ : ∃ u, x = u + 3 := ⟨x - 3, by omega⟩
  calc _ ≤ ((u + 3 + (u + 3) * (u + 3)) * (u + 3) * (u + 3) + 1) * (u + 3) := Nat.mul_le_mul_left _ h3
    _ ≤ ((u + 3 + (u + 3) * (u + 3)) * (u + 3) * (u + 3) + 1) * (u + 3) + (u ^ 6 + 17 * u ^ 5 + 119 * u ^ 4 + 438 * u ^ 3 + 891 * u ^ 2 + 944 * u + 402) := Nat.le_add_right _ _
    _ = (u + 3) ^ 6 := by ring

theorem exists_prime_order_multiple {T : Type} [AddCommGroup T] {K : AddSubgroup T} {B : ℕ} (h : (K : Set T).encard ≤ B) {b : T} (m : b ∈ K) (hBNe9 : b ≠ 0) :
    ∃ l n : ℕ, l.Prime ∧ l ≤ B ∧ l • n • b = 0 ∧ n • b ≠ 0 := by
  have bounds_pull := Set.finite_of_encard_le_coe h
  have : Finite K := bounds_pull.to_subtype
  have c : Nat.card K ≤ B := by
    have := bounds_pull.cast_ncard_eq.trans_le h
    exact_mod_cast this
  have d : addOrderOf b ∣ Nat.card K := K.addOrderOf_dvd_natCard m
  have p : 0 < addOrderOf b := Nat.pos_of_dvd_of_pos d Nat.card_pos
  obtain ⟨l, pl, n, e⟩ := Nat.exists_prime_and_dvd (mt AddMonoid.addOrderOf_eq_one_iff.1 hBNe9)
  refine ⟨l, n, pl, ((Nat.le_of_dvd p ⟨n, e⟩).trans (Nat.le_of_dvd Nat.card_pos d)).trans c, by rw [smul_smul, ← e, addOrderOf_nsmul_eq_zero], ?_⟩
  have := pl.two_le
  exact nsmul_ne_zero_of_lt_addOrderOf (by rintro rfl; omega) (by rw [e] at p ⊢; nlinarith [Nat.pos_of_mul_pos_left p])

end CanonicalHeights2.P.IsMollifier
