/- Reading edition
Shows elements of bounded algebraic size lie in the specialization ring and that
specialization respects sums, products, powers, inverses and integer polynomial
evaluation.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.ParameterHeightAssembly
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

variable {τ K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

private theorem val_eq_of_mem6 {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem val_one3 : z.val 1 = 1 := by rw [val_eq_of_mem6 z (one_mem _)]; exact map_one z.φ

private theorem val_zero3 : z.val 0 = 0 := by rw [val_eq_of_mem6 z (zero_mem _)]; exact map_zero z.φ

theorem mem_ring_of_contains_bounded {e g : ℕ} {y : τ → K} (hz : ContainsAlgebraicElementsOfSize e y z) (hg : g ≤ e) {c : K} (hc : AlgOfSize2 g y c) :
    c ∈ z.A := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hWitness⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hWitness⟩

theorem mem_and_val_add {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [val_eq_of_mem6 z ha, val_eq_of_mem6 z hc, val_eq_of_mem6 z (add_mem ha hc), ← map_add]; rfl

theorem mem_and_val_mul {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_of_mem6 z ha, val_eq_of_mem6 z hc, val_eq_of_mem6 z (mul_mem ha hc), ← map_mul]; rfl

theorem val_pow2 {a : K} (ha : a ∈ z.A) (m : ℕ) : z.val (a ^ m) = z.val a ^ m := by
  rw [val_eq_of_mem6 z ha, val_eq_of_mem6 z (pow_mem ha m), ← map_pow]; rfl

theorem val_inv_and_val_ne_zero {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← mem_and_val_mul z ha ha', mul_inv_cancel₀ h0, val_one3]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem val_aeval3 {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (z.val ∘ ξ) p := by
  let xiSub : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval xiSub p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval xiSub p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval xiSub p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ xiSub) = z.val ∘ ξ := funext fun i => (val_eq_of_mem6 z (hξ i)).symm
  rw [val_eq_of_mem6 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem specialises_val {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) : Specialises2 ξ (z.val ∘ ξ) := by
  intro f hf
  rw [← val_aeval3 z hξ f, hf, val_zero3]

end ArithmeticCore.Complete2.ParameterHeightAssembly
