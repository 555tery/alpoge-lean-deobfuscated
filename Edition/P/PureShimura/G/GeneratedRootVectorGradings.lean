/- Reading edition
Shows that iterated brackets of raising generators are integral eigenvectors for the
Cartan elements and positively graded, and that lowering generators keep them inside
suitable additive subgroups.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT
open Matrix LieAlgebra LieModule LieSubalgebra Set
open AddSubgroup renaming closure → cl, subset_closure → sc, closure_le → span_subset_iff
variable {K 𝔤 ι : Type} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤] {H : LieSubalgebra K 𝔤} [Fintype ι] (b : Basis ι H) {x : 𝔤}

inductive polynomialGrowthLiftSubring (e : ι → 𝔤) : 𝔤 → Prop
  | g (i : ι) : polynomialGrowthLiftSubring e (e i)
  | s (i : ι) {x : 𝔤} : polynomialGrowthLiftSubring e x → polynomialGrowthLiftSubring e ⁅e i, x⁆
theorem exists_int_eigen_of_generated (m : polynomialGrowthLiftSubring b.e x) (j : ι) : ∃ c : ℤ, ⁅b.h j, x⁆ = c • x := by
  induction m with
  | g i => exact ⟨_, b.lie_h_e i j⟩
  | s i _ ih => exact ih.elim fun c e => ⟨b.A i j + c, by rw [leibniz_lie, b.lie_h_e, e, zsmul_lie, lie_zsmul, add_smul]⟩
omit [Fintype ι] in
theorem exists_nat_grading_of_generated {e : ι → 𝔤} {ρ : 𝔤} (a : ∀ i, ⁅ρ, e i⁆ = e i) (m : polynomialGrowthLiftSubring e x) : ∃ k : ℕ, ⁅ρ, x⁆ = (k + 1 : K) • x := by
  induction m with
  | g i => exact ⟨0, by simp [a]⟩
  | s i _ ih => exact ih.elim fun k e => ⟨k + 1, by rw [leibniz_lie, a, e, lie_smul]; push_cast; module⟩
theorem bracket_mem_of_closure {s : Set 𝔤} {T : AddSubgroup 𝔤} (h : ∀ y ∈ s, ⁅x, y⁆ ∈ T) : ∀ y ∈ cl s, ⁅x, y⁆ ∈ T :=
  (span_subset_iff (T.comap (LieAlgebra.ad ℤ 𝔤 x).toAddMonoidHom)).2 h
theorem lowering_bracket_mem {T : AddSubgroup 𝔤} (a : ∀ j, b.h j ∈ T) (a' : ∀ x, polynomialGrowthLiftSubring b.e x → x ∈ T) (m : polynomialGrowthLiftSubring b.e x) (j : ι) : ⁅b.f j, x⁆ ∈ T := by
  refine (span_subset_iff (k := range b.h ∪ {x | polynomialGrowthLiftSubring b.e x}) T).2 (union_subset (range_subset_iff.2 a) a') ?_
  have k : ∀ i, ⁅b.f j, b.e i⁆ = 0 ∨ ⁅b.f j, b.e i⁆ = -b.h j := fun i => (em' (j = i)).imp (b.symm.lie_e_f_ne j i)
    fun e : j = i => e ▸ (b.sl2 j).symm.lie_e_f
  induction m with
  | g i => exact (k i).elim (· ▸ zero_mem _) (· ▸ neg_mem (sc (.inl ⟨j, rfl⟩)))
  | s i m ih =>
    rw [leibniz_lie]
    refine add_mem ?_ (bracket_mem_of_closure ?_ _ ih)
    · obtain ⟨c, e⟩ := exists_int_eigen_of_generated b m j
      rcases k i with k | k <;> rw [k]
      exacts [by rw [zero_lie]; exact zero_mem _, by rw [neg_lie, e]; exact neg_mem (zsmul_mem (sc (.inr m)) c)]
    · rintro _ (⟨l, rfl⟩ | m)
      exacts [by rw [← lie_skew, b.lie_h_e]; exact neg_mem (zsmul_mem (sc (.inr (.g i))) _),
        sc (.inr (m.s i))]
variable [CharZero K] [FiniteDimensional K 𝔤] [IsKilling K 𝔤]
include b in
theorem exists_rational_basis_with_toral {n : ℕ} (d : Module.finrank K 𝔤 = n) : ∃ B : Module.Basis (Fin n) K 𝔤, (∀ i j k, ∃ q : ℚ, B.repr ⁅B i, B j⁆ k = q) ∧
    ∃ S : Set (Fin n), (∀ i ∈ S, ∀ j, ∃ c : ℤ, ⁅B i, B j⁆ = c • B j) ∧ ∀ j, j ∈ S ↔ ∀ i ∈ S, ⁅B i, B j⁆ = 0 := by
  classical
  obtain ⟨s, s1, s2, hFMemS, cs⟩ : ∃ s : Set 𝔤, range b.h ⊆ s ∧ (∀ x, polynomialGrowthLiftSubring b.e x → x ∈ s) ∧ (∀ x, polynomialGrowthLiftSubring b.f x → x ∈ s) ∧
    ∀ x ∈ s, (∃ i, b.h i = x) ∨ polynomialGrowthLiftSubring b.e x ∨ polynomialGrowthLiftSubring b.f x := ⟨_, fun _ => .inl, fun _ m => .inr (.inl m), fun _ m => .inr (.inr m),
      fun _ => id⟩
  have t1 := fun j => sc (s1 ⟨j, rfl⟩)
  have t2 := fun x m => sc (s2 x m)
  have hClosProp := fun x m => sc (hFMemS x m)
  have w : ∀ x ∈ s, ∀ j, ∃ c : ℤ, ⁅b.h j, x⁆ = c • x := fun x m j => by
    obtain ⟨i, rfl⟩ | m | m := cs x m
    exacts [⟨0, by rw [b.lie_h_h, zero_smul]⟩, exists_int_eigen_of_generated b m j, (exists_int_eigen_of_generated b.symm m j).elim fun c e => ⟨-c, by
      rw [neg_smul, ← e]; exact ((congrArg _ (neg_lie _ _)).trans (neg_neg _)).symm⟩]
  have hBracketHMem : ∀ x ∈ s, ∀ j, ⁅x, b.h j⁆ ∈ cl s := fun x m j => (w x m j).elim fun c e => by
    rw [← lie_skew, e]; exact neg_mem (zsmul_mem (sc m) c)
  have hBracketGenMem : ∀ e : ι → 𝔤, (∀ i, ∀ y ∈ cl s, ⁅e i, y⁆ ∈ cl s) → ∀ x, polynomialGrowthLiftSubring e x → ∀ y ∈ cl s, ⁅x, y⁆ ∈ cl s :=
    fun e a x m => by
    induction m with
    | g i => exact a i
    | s i _ ih => exact fun y k => lie_lie (e i) _ y ▸ sub_mem (a i _ (ih y k)) (ih _ (a i y k))
  have hBracketSMem : ∀ x ∈ s, ∀ y ∈ cl s, ⁅x, y⁆ ∈ cl s := fun x m => by
    obtain ⟨i, rfl⟩ | m | m := cs x m
    · exact bracket_mem_of_closure fun y m => lie_skew (b.h i) y ▸ neg_mem (hBracketHMem y m i)
    all_goals refine hBracketGenMem _ (fun i => bracket_mem_of_closure fun y k => ?_) x m; obtain ⟨j, rfl⟩ | k | k := cs y k
    exacts [hBracketHMem _ (s2 _ (.g i)) j, t2 _ (k.s i), lowering_bracket_mem b.symm (fun j => neg_mem (t1 j)) hClosProp k i, hBracketHMem _ (hFMemS _ (.g i)) j,
      lowering_bracket_mem b t1 t2 k i, hClosProp _ (k.s i)]
  have sp : ∀ x, (∀ y ∈ s, ⁅x, y⁆ ∈ Submodule.span K s) → ∀ y ∈ Submodule.span K s, ⁅y, x⁆ ∈ Submodule.span K s := fun x a y m =>
    lie_skew y x ▸ neg_mem ((Submodule.span_le (p := (Submodule.span K s).comap (LieAlgebra.ad K 𝔤 x))).2 a m :)
  have hTopLeSpanS : ⊤ ≤ Submodule.span K s := fun x _ => (lieSpan_le (K := ⟨Submodule.span K s, fun {x y} u v => sp y (fun x m => sp x
    (fun y k => (span_subset_iff (Submodule.span K s).toAddSubgroup).2 Submodule.subset_span (hBracketSMem x m y (sc k))) y v) x u⟩)).2
    (union_subset (range_subset_iff.2 fun i => Submodule.subset_span (s2 _ (.g i))) (range_subset_iff.2 fun i =>
      Submodule.subset_span (hFMemS _ (.g i)))) (b.span_ef.ge (mem_top x))
  obtain ⟨B, hRangeHSubset, hBasisMemS⟩ : ∃ B : Module.Basis (Fin n) K 𝔤, range b.h ⊆ range B ∧ ∀ j, B j ∈ s := by
    let B := Module.Basis.extendLe b.linInd.linearIndepOn_id s1 hTopLeSpanS
    exact ⟨B.reindex (B.indexEquiv (Module.finBasisOfFinrankEq K 𝔤 d)), (Module.Basis.subset_extendLe _ s1 hTopLeSpanS).trans
      (B.range_reindex _).ge, fun j => Module.Basis.extendLe_subset _ s1 hTopLeSpanS ((B.range_reindex _).le ⟨j, rfl⟩)⟩
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det (b.A.map (Int.cast : ℤ → K))).2
    (Int.cast_det (R := K) b.A ▸ Int.cast_ne_zero.2 b.nondegen.det_ne_zero).isUnit) 1
  replace hc : ∀ i, ∑ j, c j * b.A i j = 1 := fun i => by simpa [mulVec, dotProduct, mul_comm] using congrFun hc i
  have r : ∀ x, polynomialGrowthLiftSubring b.e x ∨ polynomialGrowthLiftSubring b.f x → ∃ k : K, k ≠ 0 ∧ ⁅∑ j, c j • b.h j, x⁆ = k • x := by
    rintro x (m | m)
    · exact (exists_nat_grading_of_generated (fun i => by simp [sum_lie, b.lie_h_e, ← Int.cast_smul_eq_zsmul K, smul_smul, ← Finset.sum_smul, hc]) m).elim
        fun k e => ⟨_, Nat.cast_add_one_ne_zero k, e⟩
    · exact (exists_nat_grading_of_generated (ρ := -∑ j, c j • b.h j) (fun i => by
        simp [sum_lie, b.lie_h_f, ← Int.cast_smul_eq_zsmul K, smul_smul, ← Finset.sum_smul, hc]) m).elim
        fun k e => ⟨_, neg_ne_zero.2 (Nat.cast_add_one_ne_zero k), by rw [neg_smul, ← e, neg_lie, neg_neg]⟩
  let Q := (Rat.castHom K).fieldRange
  have hKillingHMemQ : ∀ j, ∀ y ∈ cl s, killingForm K 𝔤 (b.h j) y ∈ Q := fun j =>
    (span_subset_iff (Q.toAddSubgroup.comap (killingForm K 𝔤 (b.h j)).toAddMonoidHom)).2 fun y m => by
      change killingForm K 𝔤 (b.h j) y ∈ Q
      obtain ⟨i, rfl⟩ | m := cs y m
      · choose z hz using fun k => w _ (hBasisMemS k)
        rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K B]
        exact sum_mem fun k _ => by simpa [LinearMap.toMatrix_apply, hz] using mul_mem (intCast_mem Q _) (intCast_mem Q _)
      · obtain ⟨k, n, e⟩ := r y m
        have := traceForm_apply_lie_apply K 𝔤 𝔤 (b.h j) (∑ j, c j • b.h j) y
        rw [e, show ⁅b.h j, ∑ j, c j • b.h j⁆ = 0 by simp [lie_sum, b.lie_h_h], map_zero, map_smul] at this
        exact ((smul_eq_zero.1 this.symm).resolve_left n).symm ▸ zero_mem Q
  have km : ∀ b' : Basis ι H, (∀ j, ∀ y ∈ cl s, killingForm K 𝔤 (b'.h j) y ∈ Q) → (∀ i, b'.e i ∈ s) → ∀ x, polynomialGrowthLiftSubring b'.e x →
      ∀ y ∈ cl s, killingForm K 𝔤 x y ∈ Q := fun b' a a' x m => by
    induction m with
    | g i =>
      intro y k
      have := div_mem (a i _ (hBracketSMem _ (a' i) y k)) (natCast_mem Q 2)
      rwa [← traceForm_apply_lie_apply, (b'.sl2 i).lie_h_e_smul K, map_smul, LinearMap.smul_apply, smul_eq_mul, Nat.cast_ofNat,
        mul_div_cancel_left₀ _ two_ne_zero] at this
    | s i _ ih => exact fun y k => traceForm_apply_lie_apply' K 𝔤 𝔤 (b'.e i) _ y ▸ neg_mem (ih _ (hBracketSMem _ (a' i) y k))
  have hKillingBasisRat : ∀ j, ∀ y ∈ cl s, ∃ q : ℚ, (q : K) = killingForm K 𝔤 (B j) y := fun j => by
    obtain ⟨i, e⟩ | m | m := cs _ (hBasisMemS j)
    exacts [e ▸ hKillingHMemQ i, km b hKillingHMemQ (fun i => s2 _ (.g i)) _ m, km b.symm (fun j y k => by simpa using hKillingHMemQ j y k)
      (fun i => hFMemS _ (.g i)) _ m]
  choose G g using fun i j => hKillingBasisRat i _ (sc (hBasisMemS j))
  have nd : ∀ y, (∀ j, killingForm K 𝔤 (B j) y = 0) → y = 0 := fun y k => (IsKilling.ker_killingForm_eq_bot K 𝔤).le
    (B.ext fun j => (traceForm_comm K 𝔤 𝔤 _ _).trans (k j))
  have hKillingSumEqMulVec : ∀ (u : Fin n → ℚ) j, killingForm K 𝔤 (B j) (∑ k, (u k : K) • B k) = (of G *ᵥ u) j := fun u j => by
    simp [mulVec, dotProduct, g, mul_comm]
  refine ⟨B, fun i j k => ?_, {i | B i ∈ range b.h}, fun i ⟨l, e⟩ j => e ▸ w _ (hBasisMemS j) l, fun j =>
    ⟨fun ⟨l, e⟩ i ⟨l', e'⟩ => e ▸ e' ▸ b.lie_h_h _ _, fun a => (cs _ (hBasisMemS j)).resolve_right fun m => ?_⟩⟩
  · choose v hWitness using fun k => hKillingBasisRat k _ (hBracketSMem _ (hBasisMemS i) _ (sc (hBasisMemS j)))
    obtain ⟨u, rfl⟩ := LinearMap.surjective_of_injective (f := (of G).mulVecLin) ((injective_iff_map_eq_zero _).2 fun u e =>
      funext fun k => Rat.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 B.linearIndependent _ (nd _ fun j =>
        (hKillingSumEqMulVec u j).trans (Rat.cast_eq_zero.2 (congrFun e j))) k)) v
    exact ⟨u k, by rw [sub_eq_zero.1 (nd (⁅B i, B j⁆ - ∑ k, (u k : K) • B k) fun l => by
      rw [map_sub, hKillingSumEqMulVec, ← hWitness]; exact sub_self _), B.repr_sum_self]⟩
  · obtain ⟨k, n, e⟩ := r _ m
    refine smul_ne_zero n (B.ne_zero j) (e.symm.trans ((sum_lie _ _ _).trans (Finset.sum_eq_zero fun l _ => ?_)))
    obtain ⟨i, o⟩ := hRangeHSubset ⟨l, rfl⟩
    rw [smul_lie, ← o, a i ⟨l, o.symm⟩, smul_zero]

end PureShimura2.LT
