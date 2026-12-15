/- Reading edition
Derives matrix pairing estimates for sums, blocks, minimum-degree terms and matrix
multiplication, together with reindexing and shift formulas and bounds by individual
pairings.
-/

module

public import P.Auxiliary.C.CompatibilityLabelExtensionBounds

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem WeightedTensor.minimum_degree_filtration (a : WeightedTensor) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x,
    a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.withTensor2 fun x => if ∑ v, g v (x v) = e then a.T x else 0).filtrationScore a := by
  classical
  let A (v : a.V) (x x' : ∀ v, a.X v) : Polynomial ℚ := if x v = x' v then Polynomial.X ^ g v (x v) else 0
  have hA (x x') : ∏ v, A v x x' = if x = x' then Polynomial.X ^ ∑ v, g v (x v) else 0 := by
    simp only [A, prod_ite_zero, prod_pow_eq_pow_sum, mem_univ, forall_true_left, funext_iff]
  refine ⟨{ Z := a.V, place := a.y, p := id, p' := id, hp := fun _ => rfl, hp' := fun _ => rfl, A := A
            loc := fun v _ _ _ _ h h' => by simp only [A, h v rfl, h' v rfl] }, e, fun x i hi => ?_,
    fun x x' _ hx => ?_⟩
  · change ∀ v, a.X v at x
    change (∑ x', (∏ v, A v x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then if ∑ v, g v (x v) = e then a.T x else 0 else 0
    simp only [hA, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      one_mul]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | rfl | omega
  · obtain rfl : x = x' := funext fun v => not_not.1 fun hWitness => hx v (ite_eq_right hWitness)
    exact le_rfl

theorem kernel_pair_half_support_le (hs : 0 ≤ s) (t : Compatibility B) (u : Compatibility A) (k : B → A →
    ℚ) (hR : 0 ≤ R) (ht : ∀ l, ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : halfSupportIntegral (contract2 s t u k).y ≤ s + 4 * R := by
  have h₀ (p q : EuclideanPlane) : dist (p + q) q = ‖p‖ := by simp
  have h₁ := halfSupport_le_of_close (contract2 s t u k).y (Sum.elim (fun _ => !₂[0, s]) fun _ => 0) hR (by
    rintro (l | l)
    · exact (h₀ (t.d l) _).trans_le (ht l)
    · exact (dist_zero_right _).trans_le (hu l))
  have h₂ := halfSupport_mono_hull (Sum.elim (fun _ : t.L => (!₂[0, s] : EuclideanPlane)) fun _ : u.L => 0) ![!₂[0, s], 0] (by
    rintro (l | l)
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩])
  have h₃ : dist (!₂[0, s] : EuclideanPlane) 0 = s := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [halfSupport_pair, h₃] at h₂
  exact h₁.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right Real.pi_le_four hR))

omit [Fintype A] in
theorem Compatibility.matrix_block_norm_le {a : ι → Compatibility A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R)
    (o) : ‖(matrixBlock a).d o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  exacts [norm_zero.trans_le hR, h i l]

variable (b : κ → Compatibility A) (a : ι → Compatibility A)

theorem matrix_pair_tensor_apply (s : ℝ) (m : Matrix κ ι ℚ) (z) : (matrixPair s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (matrixPair s b a fun _ _ => 1).T z := by
  refine Eq.symm ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans (sum_congr rfl fun α _ => ?_)))
  by_cases hβ : z (.inl none) = β.1
  · by_cases hα : z (.inr none) = α.1
    · rw [hβ, hα, ← mul_assoc, ← mul_assoc, mul_ite, mul_one, mul_zero]
    · have h := Compatibility.matrix_block_tensor_zero_of_tag_ne (a := a) (z := fun l => z (.inr l)) hα
      exact (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h)).trans (mul_eq_zero_of_right _ h).symm
  · have h (c : ℚ) : c * _ * (Compatibility.matrixBlock a).T α (fun l => z (.inr l)) = 0 := mul_eq_zero_of_left
      (mul_eq_zero_of_right _ (Compatibility.matrix_block_tensor_zero_of_tag_ne (a := b) (z := fun l => z (.inl l)) hβ)) _
    exact (mul_eq_zero_of_right _ (h _)).trans (h _).symm

theorem matrix_pair_eq_with_tensor (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (matrixPair s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (matrixPair s b a fun _ _ => 1).T z = T z) :
    matrixPair s b a m' = (matrixPair s b a m).withTensor2 T :=
  congrArg (matrixPair s b a m).withTensor2 (funext fun z => (matrix_pair_tensor_apply b a s m' z).trans (h z))

theorem matrix_pair_upper_stack (s : ℝ) (m : Matrix κ ι ℚ) (z) : (matrixPair s b a m).UpperStack z =
    (Compatibility.matrixBlock b).UpperStack (fun l => z (.inl l)) + (Compatibility.matrixBlock a).UpperStack (fun l =>
        z (.inr l)) - s * Real.log (Fintype.card A) :=
  (WeightedTensor.upper_stack_up ..).trans ((congrArg (· + _) (kernel_pair_upper_stack ..)).trans (sub_eq_add_neg ..).symm)

theorem matrix_pair_ex_zero : (matrixPair s b a 0).ex F G = 0 :=
  WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun z => (matrix_pair_tensor_apply b a s 0 z).trans (zero_mul _))

theorem matrix_pair_ex_sum_le (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (matrixPair s b a (∑ j, m j)).ex F G ≤ ∑ j, (matrixPair s b a (m j)).ex F G := by
  have hV : halfSupportIntegral (matrixPair s b a 0).y ≤ G :=
    (kernel_pair_half_support_le hs _ _ (fun _ _ => 0) hR (Compatibility.matrix_block_norm_le hR hb)
        (Compatibility.matrix_block_norm_le hR ha)).trans hG
  refine le_trans (le_of_eq (congrArg (WeightedTensor.ex F G) (matrix_pair_eq_with_tensor b a s 0 _ _ fun z => ?_)))
    (WeightedTensor.ex_sum_le F (matrixPair s b a 0) (fun j => (matrixPair s b a (m j)).T) h0 hV)
  refine (congrArg (· * _) (Matrix.sum_apply ..)).trans ((sum_mul ..).trans (Eq.symm ?_))
  exact (Finset.sum_apply ..).trans (sum_congr rfl fun j _ => matrix_pair_tensor_apply b a s (m j) z)

theorem sum_block_ex_le_matrix_pair_ex [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (matrixPair s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (matrixPair s b a m).ex F s := by
  obtain rfl : dec = fun μ μ' => Classical.propDecidable (μ = μ') := Subsingleton.elim ..
  classical
  let c : ∀ v, (matrixPair s b a m).X v → M :=
    Sum.rec (Option.rec ρ fun _ _ => default) (Option.rec γ fun _ _ => default)
  let S : Finset (matrixPair s b a m).V := {.inl none, .inr none}
  have hc : (matrixPair s b a m).LabelsAgreeOnSupport S c := fun z hz => by
    have e := h _ _ (left_ne_zero_of_mul ((matrix_pair_tensor_apply b a s m z).symm.trans_ne hz))
    have hWitness : ∀ v ∈ S, c v (z v) = ρ (z (.inl none)) := fun v hWitness => by
      rcases mem_insert.1 hWitness with rfl | hWitness
      · rfl
      · obtain rfl := mem_singleton.1 hWitness
        exact e.symm
    exact fun u hu v hv' => (hWitness u hu).trans (hWitness v hv').symm
  have hV : s ≤ halfSupportIntegral fun v : S => (matrixPair s b a m).y v := by
    have h₁ := halfSupport_mono_hull ![(0 : EuclideanPlane) + !₂[0, s], 0] (fun v : S => (matrixPair s b a m).y v) fun j => by
      refine subset_convexHull ℝ _ ?_
      fin_cases j
      exacts [⟨⟨.inl none, mem_insert_self ..⟩, rfl⟩, ⟨⟨.inr none, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩]
    rw [halfSupport_pair] at h₁
    refine le_trans (le_of_eq ?_) h₁
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs.le]
  refine le_trans (le_of_eq (sum_congr rfl fun μ _ => congrArg (WeightedTensor.ex F s) ?_))
    (WeightedTensor.sum_ex_label_slices_le F (matrixPair s b a m) S c hc (mem_insert_self ..) hs hV)
  refine matrix_pair_eq_with_tensor b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr Iff.rfl (matrix_pair_tensor_apply b a s m z).symm (zero_mul _))

theorem minimum_degree_ex_le (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (hG : 0 < G) : (matrixPair s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (matrixPair s b a m).ex F G := by
  let g : ∀ v, (matrixPair s b a m).X v → ℕ := Sum.rec (Option.rec ρ fun _ _ => 0) (Option.rec γ fun _ _ => 0)
  have hg (z : ∀ v, (matrixPair s b a m).X v) : ∑ v, g v (z v) = ρ (z (.inl none)) + γ (z (.inr none)) :=
    (Fintype.sum_sum_type fun v => g v (z v)).trans (congrArg₂ (· + ·)
      ((Fintype.sum_option fun v => g (.inl v) (z (.inl v))).trans ((congrArg _ sum_const_zero).trans (add_zero _)))
      ((Fintype.sum_option fun v => g (.inr v) (z (.inr v))).trans ((congrArg _ sum_const_zero).trans (add_zero _))))
  refine le_trans (le_of_eq (congrArg (WeightedTensor.ex F G) ?_)) ((WeightedTensor.minimum_degree_filtration
      (matrixPair s b a m) g e fun z hz =>
    (h _ _ (left_ne_zero_of_mul ((matrix_pair_tensor_apply b a s m z).symm.trans_ne hz))).trans (hg z).ge).ex_le F hG)
  refine matrix_pair_eq_with_tensor b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr (iff_of_eq (congrArg (· = e) (hg z).symm)) (matrix_pair_tensor_apply b a s m z).symm (zero_mul _))

omit [Fintype A] in
theorem Compatibility.matrix_block_upper_stack_up (c : ℝ) (z) : (matrixBlock fun i => (a i).up c).UpperStack z =
    (matrixBlock a).UpperStack z + c := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (matrixBlock fun i => (a i).up c).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + c) ((add_zero _).trans (Fintype.sum_option fun o => (matrixBlock a).wt o (z o)))).trans ?_
  exact add_right_comm ..

theorem matrix_pair_ex_up (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (matrixPair s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (matrixPair s b a m).ex F G := by
  refine Eq.trans (WeightedTensor.ex_eq_of_upper_stack_eq F G ((matrixPair s b a m).up (c + c'))
    (matrixPair s (fun k => (b k).up c) (fun i => (a i).up c') m).wt (matrixPair s b a m).w0 fun z => ?_) (WeightedTensor.ex_up F _ _)
  have key {x y x' y' w : ℝ} (h : x' = x + c) (h' : y' = y + c') : x' + y' - w = x + y - w + (c + c') := by linarith
  exact (matrix_pair_upper_stack (fun k => (b k).up c) (fun i => (a i).up c') s m z).trans
    ((key (Compatibility.matrix_block_upper_stack_up b c _) (Compatibility.matrix_block_upper_stack_up a c' _)).trans
      ((WeightedTensor.upper_stack_up ..).trans (congrArg (· + (c + c')) (matrix_pair_upper_stack b a s m z))).symm)

theorem matrix_pair_reaches_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (matrixPair s b a m).Reaches (matrixPair s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  refine WeightedTensor.Reaches.up (WeightedTensor.Reaches.trans ?_ (kernel_pair_forward_of_loc
      (Compatibility.matrix_block_comap_loc_reindexed b f) (Compatibility.matrix_block_comap_loc_reindexed a
      e) _).commutant_bound_of_pow_sub) _
  rw [kernel_pair_comap s _ _ _ _ fun g => ?_]
  · exact WeightedTensor.Reaches.refl2 _
  · exact Fintype.sum_equiv (f.prodCongr (Equiv.refl A)) _ _ fun β =>
      Fintype.sum_equiv (e.prodCongr (Equiv.refl A)) _ _ fun α => rfl

theorem matrix_pair_ex_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (matrixPair s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (matrixPair s b a m).ex F G := by
  refine WeightedTensor.ex_eq_of_mutual_reachability F G ?_ (matrix_pair_reaches_reindex b a m e f)
  simpa [Function.comp_assoc] using matrix_pair_reaches_reindex (s := s) (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm

theorem matrix_pair_ex_mul_right_le (a' : ι' → Compatibility A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').Reaches (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (matrixPair s b a' (m * q)).ex F G ≤
      (matrixPair s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  rw [matrixPair, matrixPair, WeightedTensor.ex_up, WeightedTensor.ex_up, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (ex_mixed_matrix_block_le F s _ a a' q h _ hR ha hG))
    (Real.exp_pos _).le
  refine congrArg (fun k => (contract2 s (Compatibility.matrixBlock b) (Compatibility.matrixBlock a') k).ex F G) (funext₂ fun β α => ?_)
  split_ifs <;> simp [Matrix.mul_apply]

theorem matrix_pair_ex_mul_left_le (b' : κ' → Compatibility A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').Reaches (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG : 0 < G) :
    (matrixPair s b' a (p * m)).ex F G ≤
      (matrixPair s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  rw [matrixPair, matrixPair, WeightedTensor.ex_up, WeightedTensor.ex_up, mul_assoc, kernel_pair_ex_swap,
      kernel_pair_ex_swap F G s (Compatibility.matrixBlock b)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (ex_mixed_matrix_block_le F (-s) _ b b' (fun k k' => p k' k) (fun k k' => h k' k) _ hR hb hG)) (Real.exp_pos _).le
  refine congrArg (fun k => (contract2 (-s) (Compatibility.matrixBlock a) (Compatibility.matrixBlock b') k).ex F G)
      (funext₂ fun α β => ?_)
  split_ifs <;> simp [Matrix.mul_apply, mul_comm]

open Classical in
private theorem matrix_pair_single_eq_kernel_pair (k : κ) (i : ι) (c : ℚ) : matrixPair s b a (Matrix.single k i c) =
    (contract2 s ((Compatibility.matrixBlock b).comap2 (Prod.mk k)) ((Compatibility.matrixBlock a).comap2 (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  refine congrArg (WeightedTensor.up · _) (kernel_pair_comap s _ _ _ _ fun f => ?_).symm
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and, eq_comm]

open Classical in
theorem matrix_pair_single_reaches_pair (k : κ) (i : ι) (c : ℚ) : (matrixPair s b a (Matrix.single k i c)).Reaches
    (pair2 s (b k) (a i)) :=
  matrix_pair_single_eq_kernel_pair b a k i c ▸ ((kernel_pair_smul_reaches ..).trans
    (kernel_pair_forward_of_loc (Compatibility.matrix_block_comap_loc_component b k)
        (Compatibility.matrix_block_comap_loc_component a i) _).commutant_bound_of_pow_sub).up _

open Classical in
theorem pair_reaches_matrix_pair_single_one (k : κ) (i : ι) : (pair2 s (b k) (a i)).Reaches (matrixPair s b a (Matrix.single k i 1)) := by
  rw [matrix_pair_single_eq_kernel_pair]
  simp only [one_mul]
  exact (kernel_pair_forward_of_loc (Compatibility.component_loc_matrix_block_comap b k)
      (Compatibility.component_loc_matrix_block_comap a i) _).commutant_bound_of_pow_sub.up _

theorem matrix_pair_ex_le_sum_pair_ex (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (matrixPair s b a m).ex F G ≤ ∑ k, ∑ i, (pair2 s (b k) (a i)).ex F G := by
  classical
  have h := matrix_pair_ex_sum_le F b a hs (fun p : κ × ι => Matrix.single p.1 p.2 (m p.1 p.2)) hR hb ha hG h0
  simp only [Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single] at h
  refine h.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  convert (matrix_pair_single_reaches_pair b a k i (m k i)).ex_le F h0

theorem pair_ex_up (t u : Compatibility A) (c c' : ℝ) :
    (pair2 s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (pair2 s t u).ex F G := by
  rw [pair2, pair2, kernel_pair_up, WeightedTensor.ex_up, WeightedTensor.ex_up, WeightedTensor.ex_up, mul_left_comm]

end AuxiliaryTheory.PlanarValuation
