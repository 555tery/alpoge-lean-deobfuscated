/- Reading edition
Bounds simple numeric quantities by the base budget and checks simple-root and
nonvanishing transfer facts, then assembles them to construct a nonexceptional lift of
admissible tangent data.
-/

import P.Vojta.R.RegularSystemCoordinateElimination
import P.Vojta.E.EndpointWeightAndGermBasicsPart2

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial Module ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformSelection.PolyNorms (Small2)
open Fintype (card)

namespace LiftAssemblyStatement

theorem two_mul_add_le_pow_mul_succ (a β : ℕ) : 2 * a + β + 2 ≤ (a + 11) ^ 163 * (β + 1) := by
  have h1 : (a + 11) ^ 2 ≤ (a + 11) ^ 163 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : 2 * a + 2 ≤ (a + 11) ^ 2 := by nlinarith
  have e2 : β ≤ (a + 11) ^ 2 * β := Nat.le_mul_of_pos_left β (pow_pos (by omega) 2)
  have e3 : (a + 11) ^ 2 * (β + 1) = (a + 11) ^ 2 * β + (a + 11) ^ 2 := by ring
  have h2 : 2 * a + β + 2 ≤ (a + 11) ^ 2 * (β + 1) := by linarith
  exact h2.trans (Nat.mul_le_mul_right _ h1)

theorem two_pow_le_baseBudget (a β : ℕ) : 2 ^ (a + β + 1) ≤ baseBudget a β := by
  unfold baseBudget
  have := two_mul_add_le_pow_mul_succ a β
  exact Nat.pow_le_pow_right (by norm_num) (by linarith)

theorem linear_le_baseBudget {m r a β : ℕ} (hm : m ≤ a) (hr : r ≤ 2 ^ β) : m * a + m + r ≤ baseBudget a β := by
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  have h2 : 2 ^ a * 2 ^ a ≤ 2 ^ (2 * a + β) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ β ≤ 2 ^ (2 * a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ a ≤ 2 ^ (2 * a + β) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : m * a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul (by omega) (by omega)
  have h6 : 2 ^ (2 * a + β + 2) = 2 ^ (2 * a + β) * 4 := by rw [pow_add]; norm_num
  have h7 : 2 ^ (2 * a + β + 2) ≤ baseBudget a β := by
    unfold baseBudget; exact Nat.pow_le_pow_right (by norm_num) (two_mul_add_le_pow_mul_succ a β)
  linarith

theorem iterated_growth_le_baseBudget (hF : FourPointHypotheses.GrowthIterationProperties) (a β : ℕ) : (FourPointHypotheses.baseGrowth a)^[81] (2 ^ (a + β + 1)) ≤ baseBudget a β := by
  have h1 := (hF a).2.1 81 (2 ^ (a + β + 1))
  have ha : a + 2 ≤ 2 ^ (a + β + 1) := by
    have h0 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ (a + 1) ≤ 2 ^ (a + β + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
    linarith
  have h2 : a + 2 ^ (a + β + 1) + 2 ≤ 2 ^ (a + β + 2) := by rw [pow_succ 2 (a + β + 1)]; linarith
  have h3 : (a + β + 2) * (a + 11) ^ (2 * 81) ≤ (a + 11) ^ 163 * (β + 1) :=
    calc (a + β + 2) * (a + 11) ^ (2 * 81) ≤ (a + 11) * (β + 1) * (a + 11) ^ (2 * 81) :=
          Nat.mul_le_mul_right _ (by nlinarith)
      _ = (a + 11) ^ 163 * (β + 1) := by ring
  calc (FourPointHypotheses.baseGrowth a)^[81] (2 ^ (a + β + 1)) ≤ (a + 2 ^ (a + β + 1) + 2) ^ (a + 11) ^ (2 * 81) := h1
    _ ≤ (2 ^ (a + β + 2)) ^ (a + 11) ^ (2 * 81) := Nat.pow_le_pow_left h2 _
    _ = 2 ^ ((a + β + 2) * (a + 11) ^ (2 * 81)) := (pow_mul _ _ _).symm
    _ ≤ baseBudget a β := by unfold baseBudget; exact Nat.pow_le_pow_right (by norm_num) h3

theorem poly_bound_of_bounded_of_le {σ : Type} {X g N : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (hg : g ≤ N)
    (h : Bounded2 g P) : Small2 X N P :=
  ⟨h.1.trans hg, h.2.trans ((Nat.pow_le_pow_left hX g).trans (Nat.pow_le_pow_right (by omega) hg))⟩

theorem aeval_ne_zero_of_val_ne_zero {K F ι : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) (y : ι → K)
    (hy : ∀ i, y i ∈ z.A) (Q : MvPolynomial ι ℤ) (h : aeval (z.val ∘ y) Q ≠ 0) : aeval y Q ≠ 0 := by
  intro h0
  apply h
  rw [← (aeval_mem_and_val_aeval12 z y hy Q).2, h0, val_zero2]

theorem aeval_monicTemplate_congr {K σ τ τ' : Type} [CommRing K] (d n : ℕ) (s : σ) (p : σ × Fin d → K) {v : τ} {v' : τ'}
    (w : τ → K) (w' : τ' → K) (h : w v = w' v') :
    aeval (Sum.elim p w) (truncatedMonicPoly d n s v) = aeval (Sum.elim p w') (truncatedMonicPoly d n s v') := by
  simp [truncatedMonicPoly, h]

theorem tangent_specialized_root_simple {σ F : Type} [Fintype σ] [DecidableEq σ] [Field F] {r : ℕ} {R : Fin r → MvPolynomial (Option σ) ℤ}
    {x : σ ⊕ Fin r → F} {V : σ → σ ⊕ Fin r → F} (hT : IsTangentData (off_lines_criterion R) x V) (l : Fin r) :
    aeval (fun o : Option σ => o.elim (x (.inr l)) (x ∘ .inl)) (R l) = 0 ∧
      aeval (fun o : Option σ => o.elim (x (.inr l)) (x ∘ .inl)) (pderiv none (R l)) ≠ 0 := by
  have hg : ∀ i : Fin r, Function.Injective (fun o : Option σ => o.elim (Sum.inr i) Sum.inl : Option σ → σ ⊕ Fin r) := by
    intro i o o' h
    cases o <;> cases o' <;> simp_all
  have hcomp : ∀ i : Fin r, x ∘ (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (x (.inr i)) (x ∘ .inl) := by
    intro i; funext o; cases o <;> rfl
  have hM : (Matrix.of fun i j : Fin r => aeval x (pderiv (.inr j) (off_lines_criterion R i))) =
      Matrix.diagonal fun i => aeval (fun o : Option σ => o.elim (x (.inr i)) (x ∘ .inl)) (pderiv none (R i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have key : pderiv (Sum.inr i) (rename (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) (R i)) =
          rename (fun o : Option σ => o.elim (Sum.inr i) Sum.inl) (pderiv none (R i)) := pderiv_rename (hg i) none (R i)
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, off_lines_criterion, key, aeval_rename, hcomp]
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, off_lines_criterion, pderiv_eq_zero_of_notMem_vars, map_zero]
      intro hWitness
      obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hWitness)
      cases o <;> simp_all
  refine ⟨?_, ?_⟩
  · have h := hT.1 l
    rwa [off_lines_criterion, aeval_rename, hcomp] at h
  · have h := hT.2.1
    rw [hM, Matrix.det_diagonal] at h
    exact Finset.prod_ne_zero_iff.1 h l (Finset.mem_univ l)

end LiftAssemblyStatement

open LiftAssemblyStatement in
theorem nonexceptional_lift_exists : LiftAssemblyStatement := by
  intro hF hB hE _ hG F σ _ _ _ _ a β a' X L r R x V 𝒢 c hT hsize hs hLimitEq hX hc
  obtain ⟨hcard, hr, hRb, hx0, hWittDegree⟩ := hT
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  let n : σ → ℕ := fun s => (minpoly ℚ ((x ∘ Sum.inl) s)).natDegree
  have hn : ∀ s, n s ≤ finrank ℚ F := fun s => minpoly.natDegree_le (A := ℚ) _
  have hRBounded : ∀ l, Bounded2 (2 ^ (a + β + 1)) (R l) := fun l =>
    (hB _ Unit _ _ _ 0).1 (Nat.pow_le_pow_right (by norm_num) (by omega)) (hRb l)
  have hDegreeAux4 : 2 * finrank ℚ F + 1 ≤ 2 ^ (a + β + 1) := by
    have h0 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ (a + 1) ≤ 2 ^ (a + β + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
    have h4 : finrank ℚ F ≤ a := by omega
    linarith
  have hSumIndex : ∀ {ν : Type} [Fintype ν] (f : ν → Fin r) (i : σ ⊕ ν),
      Bounded2 (2 ^ (a + β + 1)) (jacobianMatrix (finrank ℚ F) r R n f i) := fun f i =>
    combined_equations_bounded _ _ R n f hB hn hRBounded hDegreeAux4 i
  have hPowLeSize : 2 ^ (a + β + 1) ≤ size L := ((two_pow_le_baseBudget a β).trans (hsize.trans hLimitEq)).trans (le_size L)
  let p0 : σ × Fin (finrank ℚ F) → F := fun k => algebraMap ℚ F ((minpoly ℚ ((x ∘ Sum.inl) k.1)).coeff k.2)
  have hRBound := tangent_specialized_root_simple hWittDegree
  have hvAux6 : (fun k => algebraMap ℚ F (𝒢.z.val (c k))) = p0 := funext fun k => by rw [(hc k).2]; rfl
  have het : IsRegularSystemAt ∅ (fun i => subst (fun k => algebraMap ℚ F (𝒢.z.val (c k))) (jacobianMatrix (finrank ℚ F) r R n id i)) x := by
    rw [hvAux6]
    have hm0 : ∀ s, aeval (Sum.elim p0 x) (truncatedMonicPoly (finrank ℚ F) (n s) s (.inl s)) = 0 := fun s =>
      aeval_truncatedMonicPoly_minpoly (x ∘ Sum.inl) s (Sum.inl s) x rfl
    have hm1 : ∀ s, aeval (Sum.elim p0 x) (pderiv (.inr (.inl s)) (truncatedMonicPoly (finrank ℚ F) (n s) s (.inl s))) ≠ 0 :=
      fun s => aeval_pderiv_truncatedMonicPoly_ne_zero (x ∘ Sum.inl) s (Sum.inl s) x rfl
    exact is_regular_system_at_of_simple_roots _ _ R n id p0 x hm0 hm1 (fun u => (hRBound u).1) (fun u => (hRBound u).2)
  have hCardEq2 : card (σ × Fin (finrank ℚ F)) + card (σ ⊕ Fin r) ≤ 2 ^ a' := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 := linear_le_baseBudget (m := card σ) (a := a) (β := β) (by omega) hr
    have h2 : card σ * finrank ℚ F ≤ card σ * a := Nat.mul_le_mul_left _ (by omega)
    have h3 : a' < 2 ^ a' := Nat.lt_two_pow_self
    linarith
  obtain ⟨𝒢', ε, ξ, e, hξ, he, -, heq⟩ := hG ℚ F 𝒢 a' X L (σ × Fin (finrank ℚ F)) (σ ⊕ Fin r) c ∅
    (jacobianMatrix (finrank ℚ F) r R n id) x hs hLimitEq hX hCardEq2 (fun k => (hc k).1)
    (fun i => poly_bound_of_bounded_of_le hX hPowLeSize (hSumIndex id i)) het
  have hA : ∀ k, ε.j (c k) ∈ 𝒢'.z.A ∧ 𝒢'.z.val (ε.j (c k)) = p0 k := fun k => by
    obtain ⟨h1, h2⟩ := ε.val (c k) (hc k).1.1
    exact ⟨h1, by rw [h2, (hc k).2]; rfl⟩
  have key : ∀ {ν : Type} [Fintype ν] (f : ν → Fin r) (t : σ ⊕ ν), card ν ≤ 1 →
      ∃ P : MvPolynomial ((σ × Fin (finrank ℚ F)) ⊕ Option (Fin 0)) ℤ, Bounded2 (baseBudget a β) P ∧
        subst (ε.j ∘ c) P ≠ 0 ∧
        aeval (Sum.elim (ε.j ∘ c) fun o : Option (Fin 0) => o.elim (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f) t) Fin.elim0) P = 0 := by
    intro ν _ f t hν
    have hwAux5 : ∀ i, Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f) i ∈ 𝒢'.z.A := by
      rintro (s | u) <;> exact (hξ _).1.1
    have hwv : 𝒢'.z.val ∘ Sum.elim (ε.j ∘ c) (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f)) =
        Sum.elim p0 (Sum.elim (x ∘ .inl) (x ∘ .inr ∘ f)) := by
      funext i
      rcases i with k | s | u
      exacts [(hA k).2, (hξ _).2, (hξ _).2]
    have hRegular6 : IsRegularSystemAt ∅ (fun i => subst (ε.j ∘ c) (jacobianMatrix (finrank ℚ F) r R n f i))
        (Sum.elim (ξ ∘ .inl) (ξ ∘ .inr ∘ f)) := by
      refine is_regular_system_at_of_simple_roots _ _ R n f (ε.j ∘ c) _ (fun s => ?_) (fun s => ?_) (fun u => ?_) (fun u => ?_)
      · rw [aeval_monicTemplate_congr (finrank ℚ F) (n s) s (ε.j ∘ c) (v := Sum.inl s) (v' := Sum.inl s)
          (Sum.elim (ξ ∘ Sum.inl) (ξ ∘ Sum.inr ∘ f)) ξ rfl]
        exact heq (.inl s) (Finset.notMem_empty _)
      · refine aeval_ne_zero_of_val_ne_zero 𝒢'.z _ ?_ _ ?_
        · rintro (k | i)
          exacts [(hA k).1, hwAux5 i]
        · rw [hwv]
          exact aeval_pderiv_truncatedMonicPoly_ne_zero (x ∘ Sum.inl) s (Sum.inl s) (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ f)) rfl
      · have h := heq (.inr (f u)) (Finset.notMem_empty _)
        have e : (Sum.elim (ε.j ∘ c) ξ ∘ Sum.inr) ∘ (fun o : Option σ => o.elim (Sum.inr (f u)) Sum.inl) =
            fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl) := by
          funext o; cases o <;> rfl
        rw [show jacobianMatrix (finrank ℚ F) r R n id (Sum.inr (f u)) = rename Sum.inr
          (rename (fun o : Option σ => o.elim (Sum.inr (f u)) Sum.inl) (R (f u))) from rfl, aeval_rename,
          aeval_rename, e] at h
        exact h
      · refine aeval_ne_zero_of_val_ne_zero 𝒢'.z _ ?_ _ ?_
        · rintro (_ | s) <;> exact (hξ _).1.1
        · have e : 𝒢'.z.val ∘ (fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl)) =
              fun o : Option σ => o.elim (x (Sum.inr (f u))) (x ∘ Sum.inl) := by
            funext o; cases o <;> exact (hξ _).2
          show aeval (𝒢'.z.val ∘ fun o : Option σ => o.elim (ξ (Sum.inr (f u))) (ξ ∘ Sum.inl)) (pderiv none (R (f u))) ≠ 0
          rw [e]
          exact (hRBound (f u)).2
    obtain ⟨P, hPb, hP0, hPe⟩ := exists_bounded_coordinate_relation _ _ R n f (hE a) (ε.j ∘ c) _ (by omega) (hSumIndex f)
      Nat.one_le_two_pow hRegular6 t
    exact ⟨P, (hB _ Unit _ _ _ 0).1 (iterated_growth_le_baseBudget hF a β) hPb, hP0, hPe⟩
  refine ⟨𝒢', ε, ξ, ?_, ⟨?_, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx0 l⟩⟩, funext fun l => (hξ l).2,
    fun l => ?_, ?_⟩
  · intro k
    obtain ⟨i | ⟨t, ht⟩, hk⟩ := e.surjective k
    · exact ⟨i, by rw [← he i]; exact hk⟩
    · exact absurd ht (Finset.notMem_empty t)
  · rw [Fintype.card_sum, Fintype.card_fin]
    have h1 := linear_le_baseBudget (m := card σ) (a := a) (β := β) (by omega) hr
    have h2 := Nat.zero_le (card σ * a)
    linarith
  · have h := heq (.inr l) (Finset.notMem_empty _)
    simp only [jacobianMatrix, aeval_rename] at h
    rw [off_lines_criterion, aeval_rename]
    exact h
  · rintro (s | j)
    · exact key (ν := Empty) Empty.elim (.inl s) (by simp)
    · exact key (ν := Unit) (fun _ => j) (.inr ()) (by simp)

end ArithmeticCore.V.AtlasAssembly
