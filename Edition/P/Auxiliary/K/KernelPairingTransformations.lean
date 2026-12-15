/- Reading edition
Establishes how weighted tensor pairings transform under shifts, local steps, reindexing,
kernel scaling and interchange of the two factors.
-/

module

public import P.Auxiliary.M.MatrixBlockLocalCompatibility

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem WeightedTensor.upper_stack_up (a : WeightedTensor) (c : ℝ) (x) : (a.up c).UpperStack x = a.UpperStack x + c :=
    (add_assoc _ _ _).symm

theorem WeightedTensor.Reaches.up {a b : WeightedTensor} (h : a.Reaches b) (c : ℝ) : (a.up c).Reaches (b.up c) :=
  Relation.ReflTransGen.lift (WeightedTensor.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.upper_stack_up c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.upper_stack_up c x').symm)⟩) _ _ h

theorem WeightedTensor.ex_eq_of_upper_stack_eq (G : ℝ) (a : WeightedTensor) (wt : ∀ v, a.X v → ℝ) (w0 : ℝ) (h : ∀ x,
    (a.withGeometry a.y wt w0).UpperStack x = a.UpperStack x) :
    (a.withGeometry a.y wt w0).ex F G = a.ex F G :=
  WeightedTensor.ex_eq_of_mutual_reachability F G
    (WeightedTensor.Reaches.of_local_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ =>
        id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (WeightedTensor.Reaches.of_local_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ =>
        id) (fun _ => by simp; rfl) fun z _ => (h z).ge)

theorem WeightedTensor.ex_shift (G : ℝ) (a : WeightedTensor) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r / G)) (a.value_shift F h c)).trans
      (ite_eq_right h).symm)

theorem WeightedTensor.ex_eq_reflected_ex {F F' : Flat} (h : IsVerticalReflection F F') (G : ℝ) (a :
    WeightedTensor) : a.ex F' G = a.reflect2.ex F G := by
  rw [WeightedTensor.ex, WeightedTensor.value_reflected h]
  rfl

theorem WeightedTensor.ex_eq_zero_of_tensor_eq_zero (G : ℝ) {a : WeightedTensor} (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

def Compatibility.shift (e : Compatibility A) (p : EuclideanPlane) : Compatibility A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem Compatibility.Loc.shift {e e' : Compatibility A} (h : e.Loc e') (p : EuclideanPlane) : (e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, local_kernel_pullback hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem kernel_pair_upper_stack (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) (z) :
    (contract2 s t u k).UpperStack z = t.UpperStack (fun l => z (.inl l)) + u.UpperStack fun l => z (.inr l) :=
        Compatibility.upper_stack_mul t u z

private theorem kernel_pair_tensor_eq_contraction (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) (z) :
    (contract2 s t u k).T z = (((t.shift !₂[0, s]).mul u).ratio_scalar_descends fun _ : Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)

theorem kernel_pair_forward_of_loc {s : ℝ} {t t' : Compatibility B} {u u' : Compatibility A} (h : t.Loc t') (h' :
    u.Loc u') (k : B → A → ℚ) :
    (contract2 s t u k).ForwardStep (contract2 s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').ratio_scalar_descends fun _ : Unit => Function.uncurry k
  exact WeightedTensor.forward_step_of_local_kernel hK (fun x => (kernel_pair_tensor_eq_contraction s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (kernel_pair_tensor_eq_contraction s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((kernel_pair_tensor_eq_contraction s t' u' k x').symm.trans_ne h₀)

theorem kernel_pair_mono {s : ℝ} {t t' : Compatibility B} {u u' : Compatibility A} (h : t.Reaches t') (h' :
    u.Reaches u') (k : B → A → ℚ) :
    (contract2 s t u k).Reaches (contract2 s t' u' k) :=
  WeightedTensor.Reaches.trans (Relation.ReflTransGen.lift (contract2 s · u k)
      (fun _ _ h => kernel_pair_forward_of_loc (Compatibility.forward_step_iff_directions_and_loc.1 h).2
          (Compatibility.Loc.refl2 u) k) _ _ h)
    (Relation.ReflTransGen.lift (contract2 s t' · k)
      (fun _ _ h => kernel_pair_forward_of_loc (Compatibility.Loc.refl2 t')
          (Compatibility.forward_step_iff_directions_and_loc.1 h).2 k) _ _ h')

theorem kernel_pair_comap (s : ℝ) (t : Compatibility B) (u : Compatibility A) (φ : B' → B) (ψ : A' → A) {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    contract2 s (t.comap2 φ) (u.comap2 ψ) k' = contract2 s t u k := by
  refine congrArg (contract2 s t u k).withTensor2 (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem kernel_pair_eq_diagonal_contraction (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) :
    contract2 s t u k = contract2 s t (u.ratio_scalar_descends k) fun β β' => ratIndicator (β = β') := by
  refine congrArg (contract2 s t u k).withTensor2 (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_indicator_eq_mul_rev β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm

theorem kernel_pair_forward_of_contract_loc {s : ℝ} (t : Compatibility B) {u : Compatibility A} {u' :
    Compatibility A'} {k : B → A → ℚ} {k' : B → A' → ℚ}
    (h : (u.ratio_scalar_descends k).Loc (u'.ratio_scalar_descends k')) : (contract2 s t u k).ForwardStep (contract2 s t u' k') := by
  rw [kernel_pair_eq_diagonal_contraction s t u, kernel_pair_eq_diagonal_contraction s t u']
  exact kernel_pair_forward_of_loc (Compatibility.Loc.refl2 t) h _

theorem kernel_pair_up (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) (c c' : ℝ) :
    contract2 s (t.up c) (u.up c') k = (contract2 s t u k).up (c + c') :=
  congrArg ((contract2 s t u k).withGeometry (contract2 s t u k).y (contract2 s t u k).wt) (add_add_add_comm ..)

theorem kernel_pair_smul_reaches (s : ℝ) (t : Compatibility B) (u : Compatibility A) (c : ℚ) (k : B → A → ℚ) :
    (contract2 s t u fun β α => c * k β α).Reaches (contract2 s t u k) := by
  refine (kernel_pair_forward_of_contract_loc t (Compatibility.Loc.of_weighted_pullback (e :=
      u.ratio_scalar_descends fun β α => c * k β α) (e' := u.ratio_scalar_descends k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (const_mem_local_kernel_monoid c) (fun β x => ?_) fun _ _ _ =>
        le_rfl)).commutant_bound_of_pow_sub
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α * u.T α x) c).symm

private theorem shifted_kernel_pair_reaches_swap (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B →
    A → ℚ) (p q : EuclideanPlane)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((contract2 s t u k).shift p).Reaches ((contract2 (-s) u t fun α β => k β α).shift q) := by
  refine WeightedTensor.Reaches.of_local_factorization Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ =>
      id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((kernel_pair_upper_stack s t u k z).trans (Eq.symm ((kernel_pair_upper_stack (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _

theorem kernel_pair_ex_swap (G s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) :
    (contract2 s t u k).ex F G = (contract2 (-s) u t fun α β => k β α).ex F G := by
  have h : (!₂[0, s] : EuclideanPlane) + 0 = !₂[0, s] := add_zero _
  have h' : (0 : EuclideanPlane) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := shifted_kernel_pair_reaches_swap (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← WeightedTensor.ex_shift F G _ 0, WeightedTensor.ex_eq_of_mutual_reachability F G
      (shifted_kernel_pair_reaches_swap s t u k _ _ h h') h₂, WeightedTensor.ex_shift]

theorem reflect_kernel_pair (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) :
    (contract2 s t u k).reflect2 = contract2 (-s) t.reflect2 u.reflect2 k := by
  refine congrArg (fun y => (contract2 s t u k).withGeometry y (contract2 s t u k).wt (contract2 s t u k).w0) (funext ?_)
  rintro (l | l)
  · change reflectY (t.d l + !₂[0, s]) = reflectY (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [reflectY, add_comm]
  · rfl

end AuxiliaryTheory.PlanarValuation
