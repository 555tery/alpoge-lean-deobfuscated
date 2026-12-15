/- Reading edition
Decomposes pairings and lattice quotients into blocks and proves that products of nonzero
lattice sections give nonzero sections for the block diagonal period matrix.
-/

import P.Periods.S.SemilinearGaloisActionOnThetaSections

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Matrix

variable {g h q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ}

def blockPeriodMatrix (Ω : I → Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin h) (Fin h) ℂ := (blockDiagonal Ω).submatrix ε ε

def blockComponent {R : Type} (i : I) (a : (Fin h → R) × (Fin h → R)) : (Fin g → R) × (Fin g → R) :=
  (fun k => a.1 (ε.symm (k, i)), fun k => a.2 (ε.symm (k, i)))

omit [DecidableEq I] in
theorem dotProduct_eq_sum_blocks2 {R : Type} [CommRing R] (x y : Fin h → R) :
    x ⬝ᵥ y = ∑ i, (fun k => x (ε.symm (k, i))) ⬝ᵥ fun k => y (ε.symm (k, i)) := by
  simp only [dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type_right]

theorem blockDiagonal_submatrix_mulVec_block {R : Type} [CommRing R] (M : I → Matrix (Fin g) (Fin g) R) (x : Fin h → R) (i : I) :
    (fun k => ((blockDiagonal M).submatrix ε ε *ᵥ x) (ε.symm (k, i))) = M i *ᵥ fun k => x (ε.symm (k, i)) := by
  funext k
  simp only [mulVec, dotProduct]
  rw [← ε.symm.sum_comp, Fintype.sum_prod_type]
  simp [blockDiagonal_apply]

omit [Fintype I] [DecidableEq I] in
theorem blockComponent_surjective {R : Type} (x : I → (Fin g → R) × (Fin g → R)) : ∃ a, ∀ i, blockComponent ε i a = x i :=
  ⟨(fun j => (x (ε j).2).1 (ε j).1, fun j => (x (ε j).2).2 (ε j).1), fun i => by simp [blockComponent]⟩

omit [Fintype I] [DecidableEq I] in
theorem mem_intLattice_iff_blockComponent (a : RatCharSpace (Fin h)) : a ∈ intLattice (Fin h) ↔ ∀ i, blockComponent ε i a ∈ intLattice (Fin g) := by
  simp only [intLattice, blockComponent, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]
  exact ⟨fun H i => ⟨fun k => H.1 _, fun k => H.2 _⟩, fun H =>
    ⟨fun j => by simpa using (H (ε j).2).1 (ε j).1, fun j => by simpa using (H (ε j).2).2 (ε j).1⟩⟩

theorem cellAssignment_blockPeriodMatrix (hPos22 : ∀ i, CellAssignment (Ω i)) : CellAssignment (blockPeriodMatrix ε Ω) := by
  have hs : (blockPeriodMatrix ε Ω).IsSymm := by
    refine IsSymm.submatrix ?_ ε
    rw [IsSymm, blockDiagonal_transpose]
    exact congrArg _ (funext fun i => (hPos22 i).1)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k => by simp [hs.apply j k]) fun x hx => ?_⟩
  have e : (blockPeriodMatrix ε Ω).map Complex.im = (blockDiagonal fun i => (Ω i).map Complex.im).submatrix ε ε := by
    rw [blockPeriodMatrix, ← submatrix_map, blockDiagonal_map _ _ Complex.zero_im]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  rw [e, dotProduct_eq_sum_blocks2 ε]
  simp only [blockDiagonal_submatrix_mulVec_block]
  refine Finset.sum_pos' (fun i _ => (hPos22 i).2.posSemidef.dotProduct_mulVec_nonneg fun k => x (ε.symm (k, i)))
    ⟨(ε j).2, Finset.mem_univ _, (hPos22 _).2.dotProduct_mulVec_pos (x := fun k => x (ε.symm (k, (ε j).2))) fun h0 => hj ?_⟩
  simpa using congrFun h0 (ε j).1

omit [DecidableEq I] in
theorem ratSymp_eq_sum_blockComponent (a b : RatCharSpace (Fin h)) : hyPolar a b = ∑ i, hyPolar (blockComponent ε i a) (blockComponent ε i b) := by
  simp only [hyPolar, dotProduct_eq_sum_blocks2 ε a.1, dotProduct_eq_sum_blocks2 ε a.2, Finset.sum_sub_distrib, blockComponent]

omit [DecidableEq I] in
theorem sym_eq_sum_blocks (a b : V (Fin h)) : sym a b = ∑ i, sym (blockComponent ε i a) (blockComponent ε i b) := by
  simp only [sym, dotProduct_eq_sum_blocks2 ε a.1, dotProduct_eq_sum_blocks2 ε a.2, Finset.sum_sub_distrib, blockComponent]

omit [DecidableEq I] in
theorem ex_sum4 (t : I → ℂ) : ex (∑ i, t i) = ∏ i, ex (t i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]

omit [Fintype I] [DecidableEq I] in
theorem exists_quotient_blockComponent_equiv : ∃ Q : RatCharSpace (Fin h) ⧸ intLattice (Fin h) ≃+ (I → RatCharSpace (Fin g) ⧸ intLattice (Fin g)),
    ∀ (a : RatCharSpace (Fin h)) i, Q a i = (blockComponent ε i a : RatCharSpace (Fin g)) := by
  let φ : RatCharSpace (Fin h) →+ (I → RatCharSpace (Fin g) ⧸ intLattice (Fin g)) :=
    AddMonoidHom.mk' (fun a i => (blockComponent ε i a : RatCharSpace (Fin g))) fun a b => rfl
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := blockComponent_surjective ε fun i => (y i).out
    exact ⟨a, funext fun i => (congrArg _ (ha i)).trans (y i).out_eq⟩
  have hk : intLattice (Fin h) = φ.ker := AddSubgroup.ext fun a => by
    rw [mem_intLattice_iff_blockComponent ε, AddMonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨QuotientAddGroup.liftEquiv _ hφ hk, fun a i => rfl⟩

theorem isLatticeSection_prod_blockComponent {F : I → V (Fin g) → ℂ} (hF : ∀ i, IsLatticeSection (Ω i) (intLattice _) q (F i)) :
    IsLatticeSection (blockPeriodMatrix ε Ω) (intLattice _) q fun x => ∏ i, F i (blockComponent ε i x) := by
  choose f hf e using fun i => (hF i).1
  have hp (a : V (Fin h)) (i : I) :
      (fun k => remaining_condition (blockPeriodMatrix ε Ω) a (ε.symm (k, i))) = remaining_condition (Ω i) (blockComponent ε i a) :=
    congrArg (· + hcLe2 (blockComponent ε i a).2) (blockDiagonal_submatrix_mulVec_block ε Ω (hcLe2 a.1) i)
  refine ⟨⟨fun z => ∏ i, f i fun k => z (ε.symm (k, i)), ?_, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · have hd (i : I) : Differentiable ℂ fun z : Fin h → ℂ => f i fun k => z (ε.symm (k, i)) := by
      have := hf i
      fun_prop
    exact fun z => (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e, hp, dotProduct_eq_sum_blocks2 ε (hcLe2 a.1), Finset.mul_sum, ex_sum4, Finset.prod_mul_distrib]
    rfl
  · simp only [translateWitt, sym_eq_sum_blocks ε, Complex.ofReal_sum, Finset.mul_sum, ex_sum4, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun ((hF i).2 _ ((mem_intLattice_iff_blockComponent ε l).1 hl i)) (blockComponent ε i a)

omit [DecidableEq I] in
theorem prod_blockComponent_ne_zero {F : I → V (Fin g) → ℂ} (hF : ∀ i, F i ≠ 0) :
    (fun x : V (Fin h) => ∏ i, F i (blockComponent ε i x)) ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.1 (hF i)
  obtain ⟨a, ha⟩ := blockComponent_surjective ε x
  exact Function.ne_iff.2 ⟨a, Finset.prod_ne_zero_iff.2 fun i _ => by rw [ha]; exact hx i⟩

end PeriodLatticeRealization
