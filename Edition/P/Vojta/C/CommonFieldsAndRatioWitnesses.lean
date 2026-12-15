/- Reading edition
Realizes comparable tuples over a common field and proves that bounded ratio witnesses
respect field embeddings, increasing certificate bounds and coordinate truncation.
-/

import P.Vojta.H.HeightGapIntegralityCertificates
noncomputable section
namespace ArithmeticCore.Vojta.RatioWitnessTransfer
open MvPolynomial V.SchemeSetting2 SearchHeights2

theorem exists_common_field_realization {ι K K' : Type} [Field K] [Field K'] (w : ι → K) (w' : ι → K') (h : Vojta.MutuallyComparable w w') :
    ∃ (K0 : Type) (_ : Field K0) (φ : K0 →+* K) (ψ : K0 →+* K') (g : ι → K0), φ ∘ g = w ∧ ψ ∘ g = w' := by
  let f : MvPolynomial ι ℤ →+* K := (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K).toRingHom
  let I := RingHom.ker f
  have hI : ∀ q ∈ I, (aeval w' : MvPolynomial ι ℤ →ₐ[ℤ] K').toRingHom q = 0 := fun q hq =>
    (h q).1 (RingHom.mem_ker.1 hq)
  let hFirstCond : MvPolynomial ι ℤ ⧸ I →+* K := RingHom.kerLift f
  have h1 : Function.Injective hFirstCond := RingHom.kerLift_injective f
  let hSum8 : MvPolynomial ι ℤ ⧸ I →+* K' := Ideal.Quotient.lift I _ hI
  have h2 : Function.Injective hSum8 := by
    refine (injective_iff_map_eq_zero hSum8).2 fun a ha => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hq : aeval w' q = 0 := ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h q).2 hq))
  let _ : IsDomain (MvPolynomial ι ℤ ⧸ I) := h1.isDomain hFirstCond
  refine ⟨FractionRing (MvPolynomial ι ℤ ⧸ I), inferInstance, IsFractionRing.lift h1, IsFractionRing.lift h2,
    fun i => algebraMap _ _ (Ideal.Quotient.mk I (X i)), ?_, ?_⟩
  · funext i
    show IsFractionRing.lift h1 (algebraMap _ _ (Ideal.Quotient.mk I (X i))) = w i
    rw [IsFractionRing.lift_algebraMap]
    exact (RingHom.kerLift_mk f (X i)).trans (aeval_X w i)
  · funext i
    show IsFractionRing.lift h2 (algebraMap _ _ (Ideal.Quotient.mk I (X i))) = w' i
    rw [IsFractionRing.lift_algebraMap]
    exact (Ideal.Quotient.lift_mk I _ hI).trans (aeval_X w' i)

theorem map_val5 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : SearchProcedure2) :
    φ (p.val x) = p.val (φ ∘ x) := by
  unfold SearchProcedure2.val
  rw [map_list_sum]
  simp [List.map_map, map_list_prod, Function.comp_def, apply_ite]

theorem comp_prepend2 {R S : Type} (φ : R → S) (a : R) (x : ℕ → R) : φ ∘ prepend a x = prepend (φ a) (φ ∘ x) := by
  funext i
  cases i <;> rfl

theorem aeval_comp_int {ι R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (a : ι → R) (q : MvPolynomial ι ℤ) :
    aeval (φ ∘ a) q = φ (aeval a q) := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left, Function.comp_def]
  congr 1
  exact RingHom.ext_int _ _

def TwistedRatioWitness {k : Type} [Field k] (r n N : ℕ) (x γ : ℕ → k) (τ f : k) : Prop :=
  ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨ Vojta.ApproximationCondition N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else Vojta.truncateCoordinates r x u / x (2 * l + 1)

theorem ratio_condition_iff_exists_witness {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (n N : ℕ) (γ : ℕ → k) (τ : k) :
    Vojta.oddIntegralityCertificate r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ TwistedRatioWitness r n N x γ τ f := Iff.rfl

theorem map_ratio_witness_iff2 (uniformThetaSelfBound : Vojta.IntegralityBoundAxioms) {k k' : Type} [Field k] [Field k'] (φ : k →+* k') (r n N : ℕ)
    (x γ : ℕ → k) (τ f : k) : TwistedRatioWitness r n N (φ ∘ x) (φ ∘ γ) (φ τ) (φ f) ↔ TwistedRatioWitness r n N x γ τ f := by
  have key : ∀ l i e : ℕ, ((φ ∘ x) (2 * l + 1) = 0 ∨ Vojta.ApproximationCondition N (φ f * (φ ∘ x) (2 * i) ^ n * φ τ ^ e /
      (φ ∘ x) (2 * l + 1) ^ n) fun u => if u % 2 = 0 then (φ ∘ γ) (u / 2) else
        Vojta.truncateCoordinates r (φ ∘ x) u / (φ ∘ x) (2 * l + 1)) ↔ (x (2 * l + 1) = 0 ∨ Vojta.ApproximationCondition N
          (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u => if u % 2 = 0 then γ (u / 2) else
            Vojta.truncateCoordinates r x u / x (2 * l + 1)) := by
    intro l i e
    have hy : φ f * (φ ∘ x) (2 * i) ^ n * φ τ ^ e / (φ ∘ x) (2 * l + 1) ^ n =
        φ (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) := by simp [map_div₀]
    have hz : (fun u => if u % 2 = 0 then (φ ∘ γ) (u / 2) else Vojta.truncateCoordinates r (φ ∘ x) u / (φ ∘ x) (2 * l + 1)) =
        φ ∘ fun u => if u % 2 = 0 then γ (u / 2) else Vojta.truncateCoordinates r x u / x (2 * l + 1) := by
      funext u
      simp only [Function.comp_apply, Vojta.truncateCoordinates]
      split_ifs <;> simp [map_div₀]
    rw [hy, hz, uniformThetaSelfBound.map, Function.comp_apply, map_eq_zero]
  unfold TwistedRatioWitness
  simp only [key]

theorem ratio_condition_mono (uniformThetaSelfBound : Vojta.IntegralityBoundAxioms) {k : Type} [Field k] {r n N N' : ℕ} {x γ : ℕ → k} {τ : k} (h : N ≤ N')
    (hn : Vojta.oddIntegralityCertificate r x n N γ τ) : Vojta.oddIntegralityCertificate r x n N' γ τ := by
  obtain ⟨f, hf, hb⟩ := hn
  exact ⟨f, hf, fun l hl i hi e he => (hb l hl i hi e he).imp_right (uniformThetaSelfBound.mono h)⟩

theorem proj_truncate_iff (E : List SearchProcedure2) (r : ℕ) (x : ℕ → ℂ) : Vojta.Proj E r (Vojta.truncateCoordinates r x) ↔ Vojta.Proj E r x := by
  show (∃ y, _) ↔ ∃ y, _
  refine exists_congr fun y => ?_
  have e : (fun i => if i < 2 * r then Vojta.truncateCoordinates r x i else y i) = fun i => if i < 2 * r then x i else y i := by
    funext i
    unfold Vojta.truncateCoordinates
    split_ifs <;> rfl
  rw [e]

end ArithmeticCore.Vojta.RatioWitnessTransfer
