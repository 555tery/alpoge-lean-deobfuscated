/- Reading edition
Extends the Weierstrass addition formula across exceptional pairs by avoiding countably
many shifts and constructs a surjective additive parametrization with the prescribed
lattice kernel.
-/

module

public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

open scoped Classical in
private noncomputable def uniformizationPoint
    (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (uniformizationX W L z) (uniformizationY W L z)) (z : ℂ) :
    W.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (hW z hz)

private def exceptionalShifts (L : PeriodPair) (z : ℂ) : Set ℂ :=
  {t | t ∈ L.lattice ∨ z + t ∈ L.lattice ∨ z - t ∈ L.lattice}

private lemma period_lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp (Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm)

private lemma exceptionalShifts_countable (L : PeriodPair) (z : ℂ) :
    (exceptionalShifts L z).Countable :=
  (period_lattice_countable L).union (((period_lattice_countable L).preimage (add_right_injective z)).union
    ((period_lattice_countable L).preimage sub_right_injective))

variable (hW : ∀ z ∉ L.lattice, W.toAffine.Nonsingular (uniformizationX W L z) (uniformizationY W L z))

private lemma weierstrassPoint_eq_zero_of_mem {z : ℂ} (hz : z ∈ L.lattice) : uniformizationPoint hW z = 0 := by
  simp [uniformizationPoint, hz]

private lemma weierstrassPoint_add_period (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    uniformizationPoint hW (z + l) = uniformizationPoint hW z := by
  have hX : uniformizationX W L (z + l) = uniformizationX W L z :=
    congrArg (· - W.b₂ / 12) (L.weierstrassP_add_coe z ⟨l, hl⟩)
  have hY : uniformizationY W L (z + l) = uniformizationY W L z := by
    unfold uniformizationY
    rw [hX]
    exact congrArg (fun u ↦ (u - W.a₁ * uniformizationX W L z - W.a₃) / 2)
      (L.derivWeierstrassP_add_coe z ⟨l, hl⟩)
  by_cases hz : z ∈ L.lattice
  · rw [weierstrassPoint_eq_zero_of_mem hW hz, weierstrassPoint_eq_zero_of_mem hW (add_mem hz hl)]
  · have hz4 : z + l ∉ L.lattice := fun h ↦ hz (by simpa using sub_mem h hl)
    simp only [uniformizationPoint, hz, hz4, dite_false, Point.some.injEq]
    exact ⟨hX, hY⟩

private lemma weierstrassPoint_add_of_good_shift (hF : WeierstrassPFiberDescription) (hCBound :
    UniformizationCoordinateAddition) (z : ℂ) {t : ℂ}
    (ht : t ∉ exceptionalShifts L z) :
    uniformizationPoint hW (z + t) = uniformizationPoint hW z + uniformizationPoint hW t := by
  simp only [exceptionalShifts, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨ht, hs, hd⟩ := ht
  by_cases hz : z ∈ L.lattice
  · rw [add_comm z t, weierstrassPoint_add_period hW t hz, weierstrassPoint_eq_zero_of_mem hW hz, zero_add]
  have hP : L.weierstrassP z ≠ L.weierstrassP t := fun h ↦
    ((hF L).2 z hz t ht h).elim hd hs
  have hX : uniformizationX W L z ≠ uniformizationX W L t := fun h ↦ hP (by simpa [uniformizationX] using h)
  obtain ⟨hx, hy⟩ := hCBound W L z t hz ht hP
  simp only [uniformizationPoint, hz, ht, hs, dite_false, Point.add_of_X_ne hX, Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma weierstrassPoint_add (hF : WeierstrassPFiberDescription) (hCBound : UniformizationCoordinateAddition) (z w : ℂ) :
    uniformizationPoint hW (z + w) = uniformizationPoint hW z + uniformizationPoint hW w := by
  obtain ⟨t, ht⟩ : ∃ t, t ∈ (exceptionalShifts L (z + w) ∪ exceptionalShifts L w ∪
      (w + ·) ⁻¹' exceptionalShifts L z)ᶜ :=
    ((((exceptionalShifts_countable L _).union (exceptionalShifts_countable L w)).union
      ((exceptionalShifts_countable L z).preimage (add_right_injective w))).dense_compl ℝ).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or] at ht
  have h := weierstrassPoint_add_of_good_shift hW hF hCBound z ht.2
  rw [← add_assoc, weierstrassPoint_add_of_good_shift hW hF hCBound _ ht.1.1, weierstrassPoint_add_of_good_shift hW hF hCBound w ht.1.2,
    ← add_assoc] at h
  exact add_right_cancel h

theorem uniformization_of_addition_formula : CoordinatesToUniformization := by
  intro hF hC hCBound W L hL
  obtain ⟨hW, hsurj⟩ := hC W L hL
  refine ⟨AddMonoidHom.mk' (uniformizationPoint hW) (weierstrassPoint_add hW hF hCBound), ?_, ?_, ?_⟩
  · rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, weierstrassPoint_eq_zero_of_mem hW L.lattice.zero_mem⟩
    · obtain ⟨z, hz, hx, hy⟩ := hsurj x y h.1
      refine ⟨z, ?_⟩
      simp only [AddMonoidHom.mk'_apply, uniformizationPoint, hz, dite_false, Point.some.injEq]
      exact ⟨hx, hy⟩
  · intro z
    by_cases hz : z ∈ L.lattice
    · simp [weierstrassPoint_eq_zero_of_mem hW hz, hz]
    · simp [uniformizationPoint, hz, Point.some_ne_zero]
  · intro z hz
    simp [uniformizationPoint, hz, Point.xRep_some, uniformizationX]

end ArithmeticResults
