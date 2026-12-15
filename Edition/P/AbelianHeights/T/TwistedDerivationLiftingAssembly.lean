/- Reading edition
Shows twisted derivations negate through the carry polynomial and factor through a pair
ring with bijective coordinates, then assembles these facts into a lifting result for
twisted derivations.
-/

module

public import P.AbelianHeights.P.PDerivationChartStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

variable {p : ℕ} {A K V : Type} [CommRing A] [CommRing K] [CommRing V]

private theorem carry_mem_subring {T : Type} [SetLike T K] [SubringClass T K] (s : T) {a b : K}
    (ha : a ∈ s) (hb : b ∈ s) : wittCarrySubtrahend p a b ∈ s :=
  sum_mem fun _ _ => mul_mem (mul_mem (pow_mem ha _) (pow_mem hb _)) (natCast_mem _ _)

private theorem twistedDeriv_neg {π : A →+* K} {ε : K} {δ : A → K} (h : IsPDerivation p π ε δ) (a : A) :
    δ (-a) = ε * wittCarrySubtrahend p (π a) (π (-a)) - δ a := by
  have := h.map_add a (-a)
  rw [add_neg_cancel, h.map_zero5] at this
  linear_combination -this

private theorem exists_lift_to_pair_ring {first : V →+* K} {second : V → K} {ε : K}
    (hV : IsPDerivation p first ε second) (hbij : Function.Bijective fun v => (first v, second v))
    {π : A →+* K} {δ : A → K} (hδ : IsPDerivation p π ε δ) :
    ∃ ξ : A →+* V, ∀ a, first (ξ a) = π a ∧ second (ξ a) = δ a := by
  choose f hf using fun a => hbij.2 (π a, δ a)
  simp only [Prod.ext_iff] at hf
  have hExt7 {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
    hbij.1 (Prod.ext h₁ h₂)
  refine ⟨{
      toFun := f
      map_one' := hExt7 ?_ ?_
      map_mul' a b := hExt7 ?_ ?_
      map_zero' := hExt7 ?_ ?_
      map_add' a b := hExt7 ?_ ?_ }, hf⟩ <;>
  simp only [hf, map_one, map_mul, map_zero, map_add, hV.map_one2, hV.map_mul, hV.map_zero5,
    hV.map_add, hδ.map_one2, hδ.map_mul, hδ.map_zero5, hδ.map_add]

theorem exists_twisted_derivation_lift : TwistedDeltaTransportReduction := by
  intro hAuxA hAuxB p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 Γ φ t z δ ϖ hφ hPhiAux
  have hp : p.Prime := Fact.out
  obtain ⟨δ₀, hlift, heq⟩ := hPhiAux
  obtain ⟨V, _, first, second, hV, hbij⟩ := hAuxA p K 1
  have hExt7 {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
    hbij.1 (Prod.ext h₁ h₂)
  set K₀ := (algebraMap R K).range
  obtain ⟨τ₀, hTau0⟩ := hbij.2 (algebraMap R K t, algebraMap R K z)
  obtain ⟨τ₁, hτ₁⟩ := hbij.2
    (algebraMap R K ↑t⁻¹, algebraMap R K (-((↑t⁻¹ : R) ^ p * (↑t⁻¹ : R) ^ p * z)))
  simp only [Prod.ext_iff] at hTau0 hτ₁
  have hTauMul2 : τ₀ * τ₁ = 1 := by
    have ht : (t : R) ^ p * (↑t⁻¹ : R) ^ p = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    refine hExt7 ?_ ?_
    · rw [map_mul, hTau0.1, hτ₁.1, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [hV.map_mul, hTau0.1, hTau0.2, hτ₁.1, hτ₁.2, hV.map_one2, ← map_pow, ← map_pow, ← map_mul,
        ← map_mul, ← map_add]
      rw [show (t : R) ^ p * -((↑t⁻¹ : R) ^ p * (↑t⁻¹ : R) ^ p * z) + (↑t⁻¹ : R) ^ p * z = 0 by
        linear_combination (-((↑t⁻¹ : R) ^ p * z)) * ht, map_zero]
  let τ : Vˣ := ⟨τ₀, τ₁, hTauMul2, by rwa [mul_comm]⟩
  have hFirstPow (d : ℤ) : first ((τ ^ d : Vˣ) : V) = algebraMap R K ((t ^ d : Rˣ) : R) := by
    have h₁ : Units.map (first : V →* K) τ = Units.map (algebraMap R K : R →* K) t :=
      Units.ext hTau0.1
    have := congrArg (fun u : Kˣ => ((u ^ d : Kˣ) : K)) h₁
    simpa only [← map_zpow, Units.coe_map, MonoidHom.coe_coe] using this
  have hτ : (τ : V) = τ₀ := rfl
  have hτ' : ((τ⁻¹ : Vˣ) : V) = τ₁ := rfl
  have hK {x : R} : algebraMap R K x ∈ K₀ := ⟨x, rfl⟩
  have hSecondMem (d : ℤ) : second ((τ ^ d : Vˣ) : V) ∈ K₀ := by
    have hmul {v w : V} (hWitness : first v ∈ K₀) (hv' : second v ∈ K₀) (hw : first w ∈ K₀)
        (hw' : second w ∈ K₀) : second (v * w) ∈ K₀ := by
      rw [hV.map_mul]
      exact add_mem (mul_mem (pow_mem hWitness _) hw') (mul_mem (pow_mem hw _) hv')
    induction d using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, hV.map_one2]; exact zero_mem _
    | succ i hi =>
      rw [zpow_add_one, Units.val_mul]
      exact hmul (by rw [hFirstPow]; exact hK) hi (by rw [hτ, hTau0.1]; exact hK)
        (by rw [hτ, hTau0.2]; exact hK)
    | pred i hi =>
      rw [zpow_sub_one, Units.val_mul]
      exact hmul (by rw [hFirstPow]; exact hK) hi (by rw [hτ', hτ₁.1]; exact hK)
        (by rw [hτ', hτ₁.2]; exact hK)
  obtain ⟨ξ, hξ⟩ := exists_lift_to_pair_ring hV hbij (π := 𝒟.red) (δ := δ₀)
    (by simpa only [map_one] using hlift.isLift)
  obtain ⟨twistMap, hTwist⟩ := Γ.twist V ξ τ
  have hhom (d : ℤ) (v : S) (hWitness : v ∈ Γ.degree d) : first (twistMap v) = φ.onFun (𝒟.red v) ∧
      second (twistMap v) = algebraMap R K ((t ^ d : Rˣ) : R) ^ p * δ₀ v +
        𝒟.red v ^ p * second ((τ ^ d : Vˣ) : V) := by
    rw [hTwist d v hWitness, map_mul, hV.map_mul, hFirstPow, (hξ v).1, (hξ v).2, hφ d v hWitness,
      Algebra.smul_def]
    exact ⟨rfl, rfl⟩
  have hρ : ∀ v, first (twistMap v) = φ.onFun (𝒟.red v) := DFunLike.congr_fun
    (AddMonoidHom.eq_of_eqOn_dense (f := (first.comp twistMap).toAddMonoidHom)
      (g := (φ.onFun.comp 𝒟.red).toAddMonoidHom) Γ.span_eq_top2 fun v hWitness =>
        (hhom _ v (Set.mem_iUnion.1 hWitness).choose_spec).1)
  set η : S → K := fun v => second (twistMap v)
  have hEtaEq (d : ℤ) (v : S) (hWitness : v ∈ Γ.degree d) : η v = algebraMap R K ((t ^ d : Rˣ) : R) ^ p *
      δ₀ v + 𝒟.red v ^ p * second ((τ ^ d : Vˣ) : V) := (hhom d v hWitness).2
  have hη : IsPDerivation p (φ.onFun.comp 𝒟.red) 1 η := by
    rw [show φ.onFun.comp 𝒟.red = first.comp twistMap from RingHom.ext fun v => (hρ v).symm]
    exact hV.comp twistMap
  have hK₀ (b : B) : φ.onFun (𝒟.red (algebraMap B S b)) ∈ K₀ :=
    ⟨φ.onBase2 (𝒟.base b), by rw [𝒟.hCompat37, φ.mapAlgebraMap]⟩
  have hbase (b : B) : η (algebraMap B S b) ∈ K₀ := by
    have hb : b ∈ AddSubgroup.closure (⋃ d, Γ.baseDegree d) := Γ.closure_eq_top ▸ trivial
    induction hb using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      rw [hEtaEq d _ (Γ.algebraMap_mem d x hx), hlift.map_algebraMap, 𝒟.hCompat37]
      exact add_mem (mul_mem (pow_mem hK _) hK) (mul_mem (pow_mem hK _) (hSecondMem d))
    | zero => rw [map_zero, hη.map_zero5]; exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add, hη.map_add]
      exact sub_mem (add_mem hx hy) (mul_mem (one_mem _) (carry_mem_subring _ (hK₀ x) (hK₀ y)))
    | neg x _ hx =>
      rw [map_neg, twistedDeriv_neg hη]
      exact sub_mem (mul_mem (one_mem _) (carry_mem_subring _ (hK₀ x) (map_neg (algebraMap B S) x ▸
        hK₀ (-x)))) hx
  choose δ' hDeltaSpec13 using hbase
  refine ⟨δ', ⟨fun a b => 𝒟.injective ?_, fun a b => 𝒟.injective ?_⟩, fun b hb => 𝒟.injective ?_,
    η, by rw [map_one]; exact hη, fun b => (hDeltaSpec13 b).symm, ?_, ?_⟩
  · simp only [hDeltaSpec13, map_add, hη.map_add, map_sub, map_mul, map_one, RingHom.comp_apply,
      map_carry, 𝒟.hCompat37, φ.mapAlgebraMap]
  · simp only [hDeltaSpec13, map_mul, hη.map_mul, map_add, map_pow, RingHom.comp_apply,
      𝒟.hCompat37, φ.mapAlgebraMap]
  · rw [hDeltaSpec13, hEtaEq 1 _ (Γ.algebraMap_mem 1 b hb), zpow_one, zpow_one, hτ, hTau0.2,
      hlift.map_algebraMap, 𝒟.hCompat37]
    simp only [map_add, map_mul, map_pow]
    ring
  · intro c v hWitness
    have hRedMem (x : S) (hx : x ∈ 𝒟.baseAlg c) : φ.onFun (𝒟.red x) ∈ 𝒟.chart2 c :=
      φ.mapMem2 c _ (𝒟.good_of_mem c x hx)
    suffices ∀ x ∈ AddSubgroup.closure ((⋃ d, Γ.degree d) ∩ 𝒟.baseAlg c),
        x ∈ 𝒟.baseAlg c ∧ 𝒟.pole c ^ n * η x ∈ 𝒟.chart2 c from
      (this v (Γ.chartGenerated c v hWitness)).2
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hx.1
      obtain ⟨r, hr⟩ := hSecondMem d
      refine ⟨hx.2, ?_⟩
      rw [hEtaEq d x hd, ← hr]
      rw [mul_add, mul_left_comm]
      exact add_mem (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _)
        (hlift.poleBound c x hx.2)) (mul_mem (pow_mem (𝒟.hPoleMem c) _)
          (mul_mem (pow_mem (𝒟.good_of_mem c x hx.2) _) (Subalgebra.algebraMap_mem _ _)))
    | zero => exact ⟨zero_mem _, by rw [hη.map_zero5, mul_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      refine ⟨add_mem hx.1 hy.1, ?_⟩
      rw [hη.map_add, mul_sub, mul_add]
      exact sub_mem (add_mem hx.2 hy.2) (mul_mem (pow_mem (𝒟.hPoleMem c) _)
        (mul_mem (one_mem _) (carry_mem_subring _ (hRedMem x hx.1) (hRedMem y hy.1))))
    | neg x _ hx =>
      refine ⟨neg_mem hx.1, ?_⟩
      rw [twistedDeriv_neg hη, mul_sub]
      exact sub_mem (mul_mem (pow_mem (𝒟.hPoleMem c) _)
        (mul_mem (one_mem _) (carry_mem_subring _ (hRedMem x hx.1) (hRedMem _ (neg_mem hx.1))))) hx.2
  · intro v b
    set D := 𝒟.field b
    let F : S →+ K := AddMonoidHom.mk' (fun v => φ.onFun (𝒟.red v) ^ (p - 1) *
        D (φ.onFun (𝒟.red v)) + D (η v) - ∑ a, 𝒟.field a (φ.onFun (𝒟.red v)) ^ p *
          (ϖ a : Fin g → K) b) fun v w => by
      simp only [map_add, hη.map_add, map_sub, one_mul, RingHom.comp_apply,
        hAuxB p hp R K, add_pow_char, add_mul, Finset.sum_add_distrib]
      ring
    have hF : F = 0 := AddMonoidHom.eq_of_eqOn_dense Γ.span_eq_top2 fun v hWitness => by
      obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hWitness
      obtain ⟨r, hr⟩ := hSecondMem d
      have e := heq v b
      rw [map_one, one_mul] at e
      have hDerivSmul (f : Derivation R K K) (c : R) (x : K) :
          f (algebraMap R K c * x) = algebraMap R K c * f x := by
        rw [f.leibniz, f.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
      have hDZero : D (𝒟.red v ^ p * algebraMap R K r) = 0 := by
        rw [D.leibniz, D.map_algebraMap, D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero,
          zero_mul, smul_zero, smul_zero, zero_add]
      have hu : algebraMap R K ((t ^ d : Rˣ) : R) ^ (p - 1) * algebraMap R K ((t ^ d : Rˣ) : R) =
          algebraMap R K ((t ^ d : Rˣ) : R) ^ p := pow_sub_one_mul hp.ne_zero _
      simp only [F, AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, hEtaEq d v hd, ← hr,
        hφ d v hd, Algebra.smul_def]
      rw [map_add, hDZero, add_zero, ← map_pow, hDerivSmul, hDerivSmul, map_pow]
      simp only [hDerivSmul, mul_pow, mul_assoc, ← Finset.mul_sum]
      linear_combination algebraMap R K ((t ^ d : Rˣ) : R) ^ p * e +
        𝒟.red v ^ (p - 1) * D (𝒟.red v) * hu
    have := DFunLike.congr_fun hF v
    simp only [F, AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, sub_eq_zero] at this
    rw [map_one, one_mul]
    exact this

end ArithmeticCore.AbelianHeights2.SlotRelation
