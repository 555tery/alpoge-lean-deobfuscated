/- Reading edition
Defines stacked and Boolean-shifted pairing systems, shows rank subadditivity over sum
types, and derives a polynomial inequality relating limits of stacked exponential values
to single-copy limits.
-/

module

public import P.Auxiliary.P.PairValueScalingAndConvexity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BoostedLimit

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixRank C R) {ι μ : Type} [Fintype ι] [Fintype μ]

theorem rank_le_inl_add_inr (b : R) (a : μ ⊕ ι → C) :
    r.onesRank (fun _ : Unit => b) a ≤ r.onesRank (fun _ : Unit => b) (a ∘ .inl) + r.onesRank (fun _ : Unit => b) (a ∘ .inr) := by
  have diag := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr) (fun _ _ => 1)
    (fun _ _ => 1) 0).1
  have row := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b) a
    (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1) (Matrix.of fun _ _ => 1)
    fun _ k _ => by cases k <;> exact le_rfl
  have prod : (Matrix.of fun (_ : Unit) (_ : Unit ⊕ Unit) => (1 : ℚ)) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) = fun _ _ => 1 := by
    ext k i
    cases i <;> simp [Matrix.mul_apply, Matrix.fromBlocks]
  rw [Sum.elim_comp_inl_inr] at diag
  rw [prod, diag] at row
  exact_mod_cast row

theorem rank_add_sum_le_comp_injective (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.onesRank (fun _ : Unit => b) a + ∑ m, r.one2 b (a (e m)) ≤
      r.onesRank (fun _ : Unit => b) (a ∘ e) + ∑ i, r.one2 b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have h1 : r.onesRank (fun _ : Unit => b) (a ∘ E) = r.onesRank (fun _ : Unit => b) a :=
    congrArg NNReal.toReal (r.reindex3 (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _))
  have h2 := rank_le_inl_add_inr r b (a ∘ E)
  have h3 := r.rank_le_sum_one (fun _ : Unit => b) ((a ∘ E) ∘ .inr) fun _ _ => 1
  have h4 : ∑ i, r.one2 b (a i) = ∑ m, r.one2 b (a (e m)) + ∑ i, r.one2 b (((a ∘ E) ∘ .inr) i) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]
    rfl
  have h5 : (a ∘ E) ∘ .inl = a ∘ e := rfl
  rw [Fintype.sum_unique] at h3
  rw [h1, h5] at h2
  unfold OrderedMatrixRank.onesRank at h2 ⊢
  linarith
end rank

theorem eigen_tag_shift_eq_exp_mul {C R : Type} {r : TaggedMatrixRank C R} (hr : r.IsEigen) (b : Tag R) (c : C) (h : ℝ) :
    r.one2 b ⟨c, h⟩ = Real.exp h * r.one2 b ⟨c, 0⟩ := by
  have key := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [Function.comp_def, Tag.up, OrderedMatrixRank.one2] using key

def stackedSystem {A : Type} [Fintype A] (l : ℝ) (c : Compatibility A) (n : ℕ) : WeightedTensor :=
  matrixPair l (fun _ : Unit => Compatibility.stack fun _ : Fin (n + 1) => Compatibility.basis2 A)
    (fun i : Fin (n + 1) => Compatibility.stack fun p => if p = i then Compatibility.basis2 A else c) fun _ _ => 1

def boolShiftSystem {A : Type} [Fintype A] (l : ℝ) (c : Compatibility A) (β : ℝ) : WeightedTensor :=
  matrixPair l (fun _ : Unit => Compatibility.basis2 A) (fun o : Bool => if o then c.up β else Compatibility.basis2 A) fun _ _ => 1

def selectiveStack {A P : Type} [Fintype A] [Fintype P] (c : Compatibility A) (f : P → Bool) : Compatibility (P → A) :=
  Compatibility.stack fun p => if f p then c else Compatibility.basis2 A

theorem selective_stack_up_eq {A P : Type} [Fintype A] [Fintype P] (c : Compatibility A) (f : P → Bool) (l β : ℝ) :
    (selectiveStack c f).up (l * ∑ p, if f p then β else 0) =
      Compatibility.stack fun p => if f p then c.up (l * β) else Compatibility.basis2 A := by
  rw [selectiveStack, mul_sum, ← stack_up_eq_up_sum]
  congr 1
  funext p
  cases f p <;> simp [up_zero]

theorem selective_stack_radius_le {A P : Type} [Fintype A] [Fintype P] (c : Compatibility A) (f : P → Bool) :
    (selectiveStack c f).radius2 ≤ Fintype.card P * c.radius2 := by
  refine (Compatibility.radius_stack_le_sum _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [basis_radius] using c.radius_nonneg
  · simp

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, Compatibility (𝒜 σ)}

theorem tendsto_selective_stack_ex {ι : Type} [Fintype ι] [DecidableEq ι] (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ))
    (hl : 0 < l) (hP : Tendsto (fun σ => (pair2 l (Compatibility.basis2 _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (pair2 l (Compatibility.stack fun _ : ι => Compatibility.basis2 (𝒜 σ)) (selectiveStack (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [selectiveStack, pair_ex_stack]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · exact tendsto_const_nhds.congr' (hA.mono fun σ hσ => (ex_identity_pair_eq_one F hl.le l).symm)
  · exact hP

theorem exists_stack_limit_inequality (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).radius2) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (pair2 l (Compatibility.basis2 _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (boolShiftSystem l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (stackedSystem l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤ Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have hFamilyAux := tendsto_selective_stack_ex F 𝒰 (ι := Fin (n + 1)) hA hl hP
  obtain ⟨r, hr, hshift⟩ := exists_eigen_rank_ultralimit F 𝒰 hl (fun (f : Fin (n + 1) → Bool) σ => selectiveStack (c σ) f)
    (fun (_ : Unit) σ => Compatibility.stack fun _ : Fin (n + 1) => Compatibility.basis2 (𝒜 σ))
    (fun f => squeeze_zero (fun _ => Compatibility.radius_nonneg _) (fun σ => selective_stack_radius_le _ f)
        (by simpa using hc.const_mul _))
    (fun _ => squeeze_zero (fun _ => Compatibility.radius_nonneg _) (fun σ => Compatibility.radius_stack_le_sum _)
        (by simp [basis_radius]))
    fun f _ => ⟨_, (hFamilyAux f).eventually_le_const (lt_add_one _)⟩
  let a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool) := fun f => ⟨f, ∑ p, if f p then β else 0⟩
  let e : Fin (n + 1) → Fin (n + 1) → Bool := fun i p => !decide (p = i)
  have he : Function.Injective e := fun i i' h => by simpa [e] using congrFun h i
  have hOneEqProd (f) : r.one2 ⟨(), 0⟩ (a f) = ∏ p, if f p then Real.exp β * P else 1 := by
    rw [eigen_tag_shift_eq_exp_mul hshift, tendsto_nhds_unique (hr.one2 F f ()) (hFamilyAux f), Real.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by cases f p <;> simp
  have hSumOneEqPow : ∑ f, r.one2 ⟨(), 0⟩ (a f) = (Real.exp β * P + 1) ^ (n + 1) := by
    simp only [hOneEqProd]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ (o : Bool) => if o then Real.exp β * P else 1]
    simp
  have hsome : ∑ i, r.one2 ⟨(), 0⟩ (a (e i)) = (n + 1) * (Real.exp β * P) ^ n := by
    have h (i) : r.one2 ⟨(), 0⟩ (a (e i)) = (Real.exp β * P) ^ n := by
      rw [hOneEqProd, Fin.prod_univ_succAbove _ i]
      simp [e]
    simp [h]
  have hTPowLower : T ^ (n + 1) ≤ r.onesRank (fun _ : Unit => ⟨(), 0⟩) a := by
    refine le_of_tendsto_of_tendsto' (hT.pow _) (hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1) fun σ => ?_
    have h := matrix_pair_ex_pow_le_stack F (P := Fin (n + 1)) l hl (Compatibility.basis2 (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else Compatibility.basis2 _
    simpa only [Fintype.card_fin, mul_zero, neg_zero, up_zero, a, selective_stack_up_eq, boolShiftSystem] using h
  refine ⟨r.onesRank (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, ?_, ?_⟩
  · refine (hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1).congr fun σ => ?_
    simp [up_zero, stackedSystem, selectiveStack, e]
  · have hCompTagUp : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := by
      funext i
      simp only [Function.comp, a, Tag.up, Fin.sum_univ_succAbove _ i]
      simp [e]
    have hcol := hshift.col (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) (fun _ _ => 1) (n * β)
    have split := rank_add_sum_le_comp_injective r ⟨(), 0⟩ a he
    rw [hSumOneEqPow, hsome, hCompTagUp] at split
    rw [Real.exp_nat_mul] at hcol
    unfold OrderedMatrixRank.onesRank at split hTPowLower ⊢
    linarith

theorem stack_limit_lower_bound_of_ineq {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P) (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  set Q := E * P with hQ
  have hQPos : 0 < Q := mul_pos hE hP
  set u := (n + 1 : ℝ) / Q with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hQPos).2 hn
  have hUMulQEq : u * Q = n + 1 := div_mul_cancel₀ _ hQPos.ne'
  have lower : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    simpa using pow_add_mul_le_add_pow (b := T - Q) hQPos.le (by linarith) (n + 1)
  have upper : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have h1 : 1 + 1 / Q ≤ Real.exp (1 / Q) := by linarith [Real.add_one_le_exp (1 / Q)]
    have h2 : Real.exp (1 / Q) ^ (n + 1) = Real.exp u := by
      rw [← Real.exp_nat_mul, hu]
      congr 1
      push_cast
      ring
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0]))).2
    calc (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ Q ^ (n + 1) * Real.exp (1 / Q) ^ (n + 1) := by gcongr
      _ ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
          rw [h2]
          gcongr
          linarith
  have expand : Q ^ (n + 1) * (1 + u + u ^ 2) = Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [← hUMulQEq]
    ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  have hPowProductExpansion : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q) - (n + 1) * Q ^ n * u := by
    rw [hQ, mul_pow]
    ring
  linarith

end AuxiliaryTheory.PlanarValuation.BoostedLimit
