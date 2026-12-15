/- Reading edition
Derives local bounds from a chart cover for a nonzero family of functions using finitely
many tuples with nonvanishing logarithmic Jacobians.
-/

module
public import P.Vojta.C.ChartBoundsAtNumberFieldPlaces

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.importedCharts
open StatementData NumberField MvPolynomial ArithmeticCore.V.importedCharts.AdmissibleBounds

theorem local_bounds_from_chart_cover : LocalBoundsFromChartCover := by
  classical
  intro P m k N f hf C
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (funext h)
  obtain ⟨j₀, hjZero⟩ := P.proper
  obtain ⟨Lr, hLr⟩ := exists_uniform_nat_aeval_bound C.r
  obtain ⟨paddedTensor, hLc⟩ := exists_uniform_nat_aeval_bound fun q : Fin C.hPair6 × Fin N × Fin C.pairing_radical_bound => C.c q.1 q.2.1 q.2.2
  let e := (Fintype.equivFin
    {q : Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m // P.logJacobian2 (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  let gen : (Fin (P.M + 1) ⊕ Fin (P.M + 1)) ⊕ (Fin N ⊕ Bool) ⊕
      ((Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m) ⊕ (Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m)) ⊕
      ((Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m × Fin P.n) ⊕ (Fin C.hPair6 × Fin C.pairing_radical_bound × Fin m × Fin P.n)) → P.K :=
    Sum.elim (Sum.elim P.x fun b => (P.x b)⁻¹) <|
      Sum.elim (Sum.elim f fun c => bif c then (f i₀)⁻¹ else (aeval P.x (P.g j₀))⁻¹) <|
        Sum.elim
          (Sum.elim (fun q => P.logJacobian2 (C.u q.1 q.2.1 q.2.2))
            fun q => (P.logJacobian2 (C.u q.1 q.2.1 q.2.2))⁻¹)
          (Sum.elim (fun q => C.u q.1 q.2.1 q.2.2.1 q.2.2.2) fun q => (C.u q.1 q.2.1 q.2.2.1 q.2.2.2)⁻¹)
  refine ⟨_, C.den * (C.hPair6 * C.pairing_radical_bound * Lr * paddedTensor + 1), fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2,
    Finset.univ.image gen, Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => (C.unit _ _ _ i).1,
    fun a => (e a).2, ?_⟩
  intro F _ _ z hG
  have mem : ∀ q, gen q ∈ z.A := fun q => hG _ (Finset.mem_image_of_mem gen (Finset.mem_univ q))
  have hx : ∀ b, P.x b ∈ z.A := fun b => mem (.inl (.inl b))
  have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => mem (.inl (.inr b))
  have hf : ∀ i, f i ∈ z.A := fun i => mem (.inr (.inl (.inl i)))
  have hfi : (f i₀)⁻¹ ∈ z.A := mem (.inr (.inl (.inr true)))
  have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A := mem (.inr (.inl (.inr false)))
  have hIndexJ : ∀ t a l, P.logJacobian2 (C.u t a l) ∈ z.A := fun t a l => mem (.inr (.inr (.inl (.inl (t, a, l)))))
  have hJi : ∀ t a l, (P.logJacobian2 (C.u t a l))⁻¹ ∈ z.A :=
    fun t a l => mem (.inr (.inr (.inl (.inr (t, a, l)))))
  have hu : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inl (t, a, l, i)))))
  have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A := fun t a l i => mem (.inr (.inr (.inr (.inr (t, a, l, i)))))
  have hy : z.val (f i₀) ≠ 0 := (val_inv_and_ne_zero3 z (hf i₀) hfi hi₀).2
  choose chosenPoint2 finiteUnit hFiniteBound5 hbF huF using fun w : FinitePlace F =>
    exists_finite_place_chart_bounds P C z hx hxi hf hIndexJ hu hui hy (R := C.den * (C.hPair6 * C.pairing_radical_bound * Lr * paddedTensor + 1))
      (Dvd.intro _ rfl) w
  choose infiniteChart aI hInfiniteBound4 hB7 using fun w : InfinitePlace F =>
    exists_infinite_place_chart_bounds P C z hx hxi hf hIndexJ hy (R := C.den * (C.hPair6 * C.pairing_radical_bound * Lr * paddedTensor + 1)) w
      (fun t ξ hξ => hLr t F w ξ hξ) (fun t i a ξ hξ => hLc (t, i, a) F w ξ hξ)
      (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
  refine ⟨fun h => hy (congrFun h i₀), fun a => (val_inv_and_ne_zero3 z (hIndexJ _ _ _) (hJi _ _ _) (e a).2).2,
    fun a i => (val_inv_and_ne_zero3 z (hu _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
    fun l w => e.symm ⟨(infiniteChart w, aI w, l), hInfiniteBound4 w l⟩, fun l w => e.symm ⟨(chosenPoint2 w, finiteUnit w, l), hFiniteBound5 w l⟩, ?_, ?_, ?_⟩
  · rw [← (aeval_mem_and_val_aeval27 z P.x hx (P.g j₀)).2]
    exact (val_inv_and_ne_zero3 z (aeval_mem_and_val_aeval27 z P.x hx (P.g j₀)).1 hgi hjZero).2
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hB7 w i
  · intro w i
    simpa only [Equiv.apply_symm_apply] using hbF w i
  · intro w hR hM l i
    simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end ArithmeticCore.V.importedCharts
