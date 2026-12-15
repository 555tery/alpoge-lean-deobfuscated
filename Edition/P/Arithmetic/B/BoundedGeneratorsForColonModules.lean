/- Reading edition
Builds a linear relation vector encoding membership in a colon module, expands its
contractions, and proves colon modules of bounded orders have generators of controlled
algebraic size.
-/

module
public import P.Arithmetic.B.BoundedGeneratorsForPrincipalRadicals

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.Order
open MvPolynomial ArithmeticCore.V.Vojta

variable (E : IndependentParameterField) {G : ℕ → ℕ}

def colonRelationVector {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K) :
    (Fin g ⊕ (Fin m × Fin m)) × Fin m → E.K :=
  fun q => Sum.elim (fun k => z k * j q.2) (fun p => if p.1 = q.2 then -d * j p.2 else 0) q.1

theorem sum_mul_colonRelationVector {g m : ℕ} (z : Fin g → E.K) (j : Fin m → E.K) (d : E.K)
    (a : Fin g ⊕ (Fin m × Fin m) → E.K) (i : Fin m) :
    ∑ q, a q * colonRelationVector E z j d (q, i) =
      (∑ k, a (Sum.inl k) * z k) * j i - d * ∑ n, a (Sum.inr (i, n)) * j n := by
  simp only [colonRelationVector, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_ite, mul_zero,
    Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [Finset.sum_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

theorem mul_mem_span_of_mem_rational_adjoin {m : ℕ} {j : Fin m → E.K} {e w : E.K} (he : e ∈ rationalAdjoin E.y)
    (hw : w ∈ Submodule.span (rationalAdjoin E.y) (Set.range j)) : e * w ∈ Submodule.span (rationalAdjoin E.y) (Set.range j) := by
  have h := Submodule.smul_mem _ (⟨e, he⟩ : rationalAdjoin E.y) hw
  simpa [Subalgebra.smul_def] using h

theorem exists_bounded_colon_generators (hG : Good G) (hS : TranscendenceBasisAlgSize G) (hK : BoundedLocalizedRelationGenerators G) {g m s : ℕ} {z : Fin g → E.K}
    {j : Fin m → E.K} {O : Subring E.K} {d : E.K} {J : Set E.K}
    (hO : (O : Set E.K) = Submodule.span (rationalAdjoin E.y) (Set.range z)) (hDNeZero5 : d ≠ 0)
    (hIndexJ : ∀ x, x ∈ J ↔ x ∈ Submodule.span (rationalAdjoin E.y) (Set.range j)) (hDisjoint : d ∈ J) (hJsubO : ∀ x ∈ J, x ∈ O)
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hgs : g ≤ s) (hms : m ≤ s) (hzs : ∀ k, AlgOfSize2 s E.y (z k))
    (hjs : ∀ i, AlgOfSize2 s E.y (j i)) (hds : AlgOfSize2 s E.y d) :
    ∃ z' : Fin (G (G^[3] s)) → E.K, (∀ r, AlgOfSize2 (G^[10] s) E.y (z' r)) ∧
      (Submodule.span (rationalAdjoin E.y) (Set.range z') : Set E.K) = multiplierSet J := by
  classical
  have hMAux8 := hS.1.1
  have hR := hS.1.2.1
  have hle : ∀ i k, i ≤ k → G^[i] s ≤ G^[k] s := fun i k hik => hG.iterate_growth_le_tower hik le_rfl
  have hYAlgOfSize : ∀ i, AlgOfSize2 (G s) E.y (E.y i) := (hMAux8 E s _ _ hds hds).2.2.2.2.1
  have hy : ∀ n, 1 ≤ n → ∀ i, AlgOfSize2 (G^[n] s) E.y (E.y i) := fun n hn i =>
    alg_of_size_mono2 (hYAlgOfSize i) (hle 1 n hn)
  have hfv : E.StructuralData (G^[3] s) (colonRelationVector E z j d) := by
    refine ⟨hτ.trans (hle 0 3 (by norm_num)), ?_, ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
      have h1 : m * m ≤ G^[1] s := hG.val_prod_le_add (i := 0) hms hms
      have h2 : g + m * m ≤ G^[2] s := hG.val_add_le (hgs.trans (hle 0 1 (by norm_num))) h1
      exact hG.val_prod_le_add h2 (hms.trans (hle 0 2 (by norm_num)))
    · rintro ⟨k | ⟨i', n⟩, i⟩
      · exact alg_of_size_mono2 (hMAux8 E s _ _ (hzs k) (hjs i)).2.1 (hle 1 3 (by norm_num))
      · simp only [colonRelationVector, Sum.elim_inr]
        split_ifs
        · have hnd : AlgOfSize2 (G s) E.y (-d) := (hMAux8 E s _ _ hds hds).2.2.1
          have h := (hMAux8 E (G s) _ _ hnd (alg_of_size_mono2 (hjs n) (hle 0 1 (by norm_num)))).2.1
          exact alg_of_size_mono2 h (hle 2 3 (by norm_num))
        · simpa using alg_of_size_mono2 ((hMAux8 E s _ _ hds hds).2.2.2.2.2 0 (by simp)) (hle 1 3 (by norm_num))
  have hκ : Fintype.card (Fin g ⊕ (Fin m × Fin m)) ≤ G^[3] s := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have h1 : m * m ≤ G^[1] s := hG.val_prod_le_add (i := 0) hms hms
    exact (hG.val_add_le (hgs.trans (hle 0 1 (by norm_num))) h1).trans (hle 2 3 (by norm_num))
  have hfy : E.StructuralData (G^[3] s) E.y :=
    ⟨hτ.trans (hle 0 3 (by norm_num)), hτ.trans (hle 0 3 (by norm_num)), hy 3 (by norm_num)⟩
  obtain ⟨b, hb, hSolution, imported_bound_spec⟩ := exists_bounded_relation_generators2 hK E E.y _ hfy hfv hκ
  have hrel : ∀ r i, (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) * j i =
      ∑ n, aeval E.y (b r (Sum.inr (i, n))) * j n := fun r i => by
    have h := hSolution r i
    rw [sum_mul_colonRelationVector] at h
    rw [mul_assoc, sub_eq_zero.mp h, ← mul_assoc, inv_mul_cancel₀ hDNeZero5, one_mul]
  have hz' : ∀ r, AlgOfSize2 (G^[10] s) E.y (d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k) := fun r => by
    have hβ : ∀ q, AlgOfSize2 (G^[5] s) E.y (aeval E.y (b r q)) := fun q =>
      alg_of_size_aeval hR E (g := G^[4] s) (hy 4 (by norm_num)) (hb r q)
    have hsum := alg_of_size_sum hR E (g := G^[6] s) (fun k =>
      (hMAux8 E (G^[5] s) _ _ (hβ (Sum.inl k)) (alg_of_size_mono2 (hzs k) (hle 0 5 (by norm_num)))).2.1)
      (hs1.trans (hle 0 6 (by norm_num)))
    have hAuxBound : AlgOfSize2 (G^[8] s) E.y (∑ k, aeval E.y (b r (Sum.inl k)) * z k) := by
      refine alg_of_size_mono2 hsum ?_
      rw [Fintype.card_fin, show G^[8] s = G (G^[7] s) from Function.iterate_succ_apply' G 7 s]
      exact hG.1 (hG.val_add_le le_rfl (hgs.trans (hle 0 6 (by norm_num))))
    have hinv := (hMAux8 E (G^[8] s) _ _ (alg_of_size_mono2 hds (hle 0 8 (by norm_num))) hAuxBound).2.2.2.1
    exact (hMAux8 E (G^[9] s) _ _ hinv (alg_of_size_mono2 hAuxBound (hle 8 9 (by norm_num)))).2.1
  refine ⟨fun r => d⁻¹ * ∑ k, aeval E.y (b r (Sum.inl k)) * z k, hz', ?_⟩
  ext v
  simp only [SetLike.mem_coe, multiplierSet, Set.mem_ofPred_eq]
  rw [mem_span_rationalAdjoin_iff]
  constructor
  · rintro ⟨e, he, rfl⟩ x hx
    obtain ⟨c, hc, rfl⟩ := (mem_span_rationalAdjoin_iff E j).mp ((hIndexJ x).mp hx)
    rw [hIndexJ, Finset.sum_mul]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [mul_assoc]
    refine mul_mem_span_of_mem_rational_adjoin E (he r) ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine mul_mem_span_of_mem_rational_adjoin E (hc i) ?_
    rw [hrel]
    exact (mem_span_rationalAdjoin_iff E j).mpr ⟨_, fun n => aeval_int_mem_rationalAdjoin _, rfl⟩
  · intro hWitness
    obtain ⟨a, ha, hva⟩ := (mem_order_iff_sum hO).mp (hJsubO _ (hWitness d hDisjoint))
    have hjMemJ : ∀ i, j i ∈ J := fun i => (hIndexJ _).mpr (Submodule.subset_span ⟨i, rfl⟩)
    choose e he hValE using fun i => (mem_span_rationalAdjoin_iff E j).mp ((hIndexJ _).mp (hWitness (j i) (hjMemJ i)))
    obtain ⟨f, hf, hMulEvalBound⟩ := imported_bound_spec (Sum.elim a fun p => e p.1 p.2) (by rintro (k | p) <;> simp [ha, he])
      (fun i => by
        rw [sum_mul_colonRelationVector]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← hva, ← hValE i]
        ring)
    refine ⟨f, hf, ?_⟩
    have hv' : v = d⁻¹ * ∑ k, a k * z k := by rw [← hva]; field_simp
    rw [hv']
    have ha' : ∀ k, a k = ∑ r, f r * aeval E.y (b r (Sum.inl k)) := fun k => by
      have h := hMulEvalBound (Sum.inl k)
      simpa using h
    have hsum : ∑ k, a k * z k = ∑ r, f r * ∑ k, aeval E.y (b r (Sum.inl k)) * z k := by
      simp_rw [ha']
      exact sum_sum_mul_comm E f _ z
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

end ArithmeticCore.Specialization12.Order
