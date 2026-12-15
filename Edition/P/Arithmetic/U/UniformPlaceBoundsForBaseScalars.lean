/- Reading edition
Establishes a uniform integer bound for the norm of a fixed number field element at every
place of every number field extension.
-/

module
public import P.Arithmetic.S.SmoothProperVarietiesAndHeights

@[expose] public section

namespace ArithmeticCore.Complete2.AdjoinBoundedReduction
open NumberField

private lemma finitePlace_integer_le_one3 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) (x : 𝓞 F) :
    v (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, RingOfIntegers.coe_eq_algebraMap]
  exact FinitePlace.norm_le_one F (v := v.maximalIdeal) x

theorem exists_bound_algebraMap_all_places (k : Type) [Field k] [NumberField k] (c : k) :
    ∃ N : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (w : IndexSet F),
      w.norm (algebraMap k F c) ≤ w.bound N := by
  have hc : IsAlgebraic ℤ c := IsFractionRing.isAlgebraic_iff ℤ _ _ |>.mpr (.of_finite ℚ c)
  obtain ⟨m, r, hm, hNsmulEq⟩ := hc.exists_nsmul_eq (𝓞 k)
  obtain ⟨H, hH⟩ := exists_nat_gt (Finset.univ.sup' Finset.univ_nonempty fun u : InfinitePlace k => u c)
  refine ⟨⟨(H + 1) * m, Nat.mul_pos H.succ_pos (Nat.pos_of_ne_zero hm)⟩, ?_⟩
  intro F _ _ _ w
  rcases w with v | v
  · have h1 : v (algebraMap k F c) ≤ (((H + 1) * m : ℕ) : ℝ) := by
      calc v (algebraMap k F c) = (v.comap (algebraMap k F)) c := rfl
        _ ≤ Finset.univ.sup' Finset.univ_nonempty fun u : InfinitePlace k => u c :=
          Finset.le_sup' (fun u : InfinitePlace k => u c) (Finset.mem_univ _)
        _ ≤ H := hH.le
        _ ≤ (((H + 1) * m : ℕ) : ℝ) := by
          exact_mod_cast (Nat.le_succ H).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm))
    simp only [IndexSet.bound, IndexSet.norm, PNat.mk_coe]
    refine le_max_of_le_left ?_
    rw [InfinitePlace.map_natCast]
    exact pow_le_pow_left₀ (apply_nonneg _ _) h1 _
  · have hpos : 0 < v (m : F) := FinitePlace.pos_iff.mpr (by exact_mod_cast hm)
    have hvPos : 0 < v (((H + 1) * m : ℕ) : F) :=
      FinitePlace.pos_iff.mpr (by exact_mod_cast Nat.mul_ne_zero H.succ_ne_zero hm)
    have hvNatLe : ∀ n : ℕ, v (n : F) ≤ 1 := fun n => by
      simpa using finitePlace_integer_le_one3 v (n : 𝓞 F)
    have hx : v (m : F) * v (algebraMap k F c) ≤ 1 := by
      rw [← map_mul]
      have : (m : F) * algebraMap k F c = algebraMap k F (r : k) := by
        rw [RingOfIntegers.coe_eq_algebraMap, ← hNsmulEq, nsmul_eq_mul, map_mul, map_natCast]
      rw [this]
      exact finitePlace_integer_le_one3 v ⟨_, (RingOfIntegers.isIntegral_coe r).algebraMap⟩
    have hN : v (((H + 1) * m : ℕ) : F) ≤ v (m : F) := by
      rw [Nat.cast_mul, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg _ _) (hvNatLe _)
    simp only [IndexSet.bound, IndexSet.norm, PNat.mk_coe]
    refine le_max_of_le_right ?_
    calc v (algebraMap k F c) ≤ (v (m : F))⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ hpos, mul_comm]
          exact hx
      _ ≤ (v (((H + 1) * m : ℕ) : F))⁻¹ := inv_anti₀ hvPos hN

end ArithmeticCore.Complete2.AdjoinBoundedReduction
