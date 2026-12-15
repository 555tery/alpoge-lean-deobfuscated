/- Reading edition
Defines diagonal and synchronized configurations, computes pair transition sums and
energies, and bounds exponential pair values by explicit exponentials and by products over
stacked factors.
-/

module

public import P.Auxiliary.P.PairingProductsAndRowComparison
public import P.Auxiliary.D.DeterministicConfigPushforward

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2
open Flat (halfSupportIntegral)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem ex_le_exp_value (a : WeightedTensor) : a.ex F G ≤ Real.exp (a.eval3 F / G) := by
  unfold WeightedTensor.ex
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem scale_param_ex_le_exp {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → EuclideanPlane)
    (hG : 0 < G) {v : ℝ} (hWitness : halfSupportIntegral y ≤ v) : (WeightedTensor.scaleParameter M y).ex F G ≤
        Real.exp (v * Real.log (Fintype.card M) / G) := by
  refine (ex_le_exp_value F _).trans ?_
  rw [WeightedTensor.value_diagonal]
  have := Real.log_natCast_nonneg (Fintype.card M)
  gcongr

theorem ex_shift (a : WeightedTensor) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact ((ite_eq_right h).trans (by rw [WeightedTensor.value_shift F a h])).trans (ite_eq_right h).symm

theorem pair_T_eq_sum (t u : Compatibility A) (z : ∀ v, (pair2 s t u).X v) :
    (pair2 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp only [pair2, WeightedTensor.up, contract2, ite_mul, zero_mul, one_mul]
  exact sum_congr rfl fun ω _ => by convert Fintype.sum_ite_eq ω _

theorem pair_energy_eq_of_zero_weights {t u : Compatibility A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x =
    0) (z : ∀ v, (pair2 s t u).X v) :
    (pair2 s t u).UpperStack z = t.w0 + u.w0 - s * Real.log (Fintype.card A) := by
  have : ∑ v, (pair2 s t u).wt v (z v) = 0 := sum_eq_zero fun v _ => by
    rcases v with l | l
    exacts [ht l _, hu l _]
  rw [WeightedTensor.UpperStack, this, zero_add]
  rfl

open Classical in
def fiberSumTensor (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : Compatibility M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  w0 := c

theorem diagonal_config_deterministic (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    IsDeterministic (fiberSumTensor M q c) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right h
  wt _ _ := rfl

private theorem pair_diagonal_refines_scale_param {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ) (q' : Q' → ℝ)
    (c c' : ℝ) : (pair2 s (fiberSumTensor M q c) (fiberSumTensor M q' c')).Reaches
      ((WeightedTensor.scaleParameter M (pair2 s (fiberSumTensor M q c) (fiberSumTensor M q' c')).y).up (c +
          c' - s * Real.log (Fintype.card M))) := by
  classical
  refine WeightedTensor.Reaches.of_local_factorization id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
    fun z _ => ?_
  · rw [prod_const_one, one_mul, pair_T_eq_sum]
    refine (Fintype.sum_eq_single (α := M) (z (.inl none)) fun ω hω => ?_).trans ?_
    · exact mul_eq_zero_of_left ((diagonal_config_deterministic M q c).zero ω _ fun H => hω (congrFun H none).symm) _
    by_cases H : (fun l => z (.inl l)) = (fun _ => z (.inl none) : Option Q → M) ∧
        (fun l => z (.inr l)) = (fun _ => z (.inl none) : Option Q' → M)
    · have all : ∀ u, (Sum.rec (fun _ => id) (fun _ => id) u : (pair2 s (fiberSumTensor M q c) (fiberSumTensor M q' c')).X u → M) (z u) =
          z (.inl none) := by
        rintro (l | l)
        exacts [congrFun H.1 l, congrFun H.2 l]
      exact ((congrArg₂ (· * ·) (ite_eq_left H.1) (ite_eq_left H.2)).trans (mul_one 1)).trans
        (ite_eq_left fun u v => (all u).trans (all v).symm).symm
    · refine (mul_eq_zero.2 ((not_and_or.1 H).imp ((diagonal_config_deterministic M q c).zero _ _)
        ((diagonal_config_deterministic M q' c').zero _ _))).trans
        (ite_eq_right fun H' => H ?_).symm
      exact ⟨funext fun l => H' (.inl l) (.inl none), funext fun l => H' (.inr l) (.inl none)⟩
  · rw [pair_energy_eq_of_zero_weights (fun _ _ => rfl) fun _ _ => rfl]
    exact le_of_eq (by simp [WeightedTensor.UpperStack, WeightedTensor.up, WeightedTensor.scaleParameter, fiberSumTensor])

private theorem mem_horizontal_segment {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : EuclideanPlane) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  rcases (h.1.trans h.2).eq_or_lt with rfl | hα
  · rw [le_antisymm h.2 h.1]
    exact left_mem_segment _ _ _
  · refine ⟨1 - a / α, a / α, sub_nonneg.2 ((div_le_one hα).2 h.2), div_nonneg h.1 hα.le, by ring, ?_⟩
    ext i
    fin_cases i
    · simp [hα.ne']
    · simp; ring

theorem pair_diagonal_ex_le_exp_sq {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q'] {q : Q → ℝ} {q' : Q' → ℝ}
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ) (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s)
    (hG : 0 < G) :
    (pair2 s (fiberSumTensor M q (-(γ / 2 * Real.log (Fintype.card M)))) (fiberSumTensor M q' (-(α / 2 * Real.log (Fintype.card M))))).ex
      F G ≤ Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  refine (WeightedTensor.Reaches.ex_le F (pair_diagonal_refines_scale_param q q' _ _) hG).trans ?_
  set P : Fin 4 → EuclideanPlane := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
  have top : ∀ a ∈ Set.Icc 0 γ, (!₂[a, s] : EuclideanPlane) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 2) (Set.mem_range_self 3) (mem_horizontal_segment ha s)
  have low : ∀ a ∈ Set.Icc 0 α, (!₂[a, 0] : EuclideanPlane) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1) (mem_horizontal_segment ha 0)
  have hV : halfSupportIntegral P ≤ s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    rw [hP, halfSupport_trapezoid hα hγ hs.le]
    have h₁ := (sqrt_sq_add_bounds (x := 0 - 0) hs).2
    have h₂ := (sqrt_sq_add_bounds (x := α - γ) hs).2
    have h₃ : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by field_simp; ring
    have h₄ : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
    linarith
  rw [WeightedTensor.ex_up]
  refine (mul_le_mul_of_nonneg_left (scale_param_ex_le_exp F M _ hG ((halfSupport_mono_hull _ P ?_).trans hV))
    (Real.exp_pos _).le).trans_eq ?_
  · rintro ((_ | p) | (_ | p))
    · convert top 0 ⟨le_rfl, hγ⟩ using 1
      exact zero_add _
    · convert top _ (hq p) using 1
      ext i
      fin_cases i <;> simp [pair2, contract2, WeightedTensor.up, fiberSumTensor]
    · convert low 0 ⟨le_rfl, hα⟩ using 1
      ext i
      fin_cases i <;> simp [pair2, contract2, WeightedTensor.up, fiberSumTensor]
    · exact low _ (hq' p)
  · rw [← Real.exp_add]
    congr 1
    ring

open Classical in
def syncConfig (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (c : ℝ) : Compatibility Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  w0 := c

private theorem half_support_integral_shift_le {V : Type} [Fintype V] (y : V → EuclideanPlane) (c :
    EuclideanPlane) {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, ‖y v‖ ≤ R) :
    halfSupportIntegral (fun v => y v + c) ≤ Real.pi * R := by
  have := halfSupport_le_of_close y (fun _ => 0) hR fun v => by simpa using h v
  rwa [halfSupport_const, zero_add, ← halfSupport_translate y c] at this

theorem sync_config_d_norm_le {M Q : Type} [Fintype M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (c : ℝ) (l) : ‖(syncConfig M q c).d l‖ ≤ R := by
  rcases l with _ | p
  exacts [norm_zero.trans_le hR, hq p]

theorem sync_pair_ex_le_exp {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) : (pair2 s (syncConfig M q c) (syncConfig M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  have h : (pair2 s (syncConfig M q c) (syncConfig M q c)).Reaches
      (((WeightedTensor.scaleParameter M fun l => (syncConfig M q c).d l + !₂[0, s]).mul
        (WeightedTensor.scaleParameter M fun l => (syncConfig M q c).d l + 0)).up (2 * c)) := by
    refine WeightedTensor.Reaches.of_local_factorization id ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ =>
        id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l)
      exacts [rfl, add_zero _]
    · rw [prod_const_one, one_mul, pair_T_eq_sum, Fintype.sum_unique]
      rfl
    · rw [pair_energy_eq_of_zero_weights (fun _ _ => rfl) fun _ _ => rfl]
      refine le_of_eq ?_
      rw [WeightedTensor.UpperStack, sum_eq_zero (by rintro (l | l) - <;> rfl)]
      simp [WeightedTensor.up, WeightedTensor.scaleParameter, WeightedTensor.mul, syncConfig, two_mul]
  refine (WeightedTensor.Reaches.ex_le F h hG).trans ?_
  rw [WeightedTensor.ex_up, WeightedTensor.ex_mul]
  have h₁ := fun c' => scale_param_ex_le_exp F M _ hG (half_support_integral_shift_le _ c' hR (sync_config_d_norm_le (M := M) hR hq c))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (WeightedTensor.ex_nonneg _ _ _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem pair_comap_equiv_ex_eq (e : B ≃ A) (t u : Compatibility A) :
    (pair2 s (t.comap2 e) (u.comap2 e)).ex F G = (pair2 s t u).ex F G := by
  rw [← ex_unit_matrix_eq_pair, ← ex_unit_matrix_eq_pair, ex_matrix_pair_comap_equiv F e s G (fun _ : Unit => t) fun _ : Unit => u]

private theorem stack_succ_refines_mul {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, Compatibility (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}
    (h : ∀ i, IsDeterministic (e i) (ψ i)) :
    (Compatibility.stack e).Reaches (((e 0).mul (Compatibility.stack fun i : Fin q => e i.succ)).comap2 (Fin.consEquiv M).symm) := by
  refine refines_of_deterministic (IsDeterministic.stack h) (((h 0).mul (IsDeterministic.stack fun i : Fin q => h i.succ)).comap2 _) ?_ ?_
    (Fin.sum_univ_succ fun i => (e i).w0).le
  · rintro ⟨i, l⟩
    induction i using Fin.cases with
    | zero => exact .inr ⟨.inl l, rfl⟩
    | succ i => exact .inr ⟨.inr ⟨i, l⟩, rfl⟩
  · rintro ⟨i, l⟩ ω ω' H
    induction i using Fin.cases with
    | zero => exact H (.inl l) rfl
    | succ i => exact H (.inr ⟨i, l⟩) rfl

theorem stack_pair_ex_le_prod (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, Compatibility (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, IsDeterministic (t i) (ψ i)) (hu : ∀ i, IsDeterministic (u i) (ψ' i)) :
    (pair2 s (Compatibility.stack t) (Compatibility.stack u)).ex F G ≤ ∏ i, (pair2 s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    have h : ∀ {e : ∀ i, Compatibility (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}, (∀ i, IsDeterministic (e i) (ψ i)) →
        (Compatibility.stack e).Reaches (Compatibility.basis2 _) := fun h =>
      refines_of_deterministic (IsDeterministic.stack h) (IsDeterministic.basis2 _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [Compatibility.stack, Compatibility.basis2])
    refine (WeightedTensor.Reaches.ex_le F (pair_mono (h ht) (h hu)) hG).trans_eq ?_
    have : Nonempty (∀ i, M i) := ⟨fun i => i.elim0⟩
    rw [ex_identity_pair_eq_one F hs, Fin.prod_univ_zero]
  | succ q ih =>
    refine (WeightedTensor.Reaches.ex_le F (pair_mono (stack_succ_refines_mul ht) (stack_succ_refines_mul hu)) hG).trans ?_
    rw [pair_comap_equiv_ex_eq, pair_ex_mul, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (ih (fun i => ht i.succ) fun i => hu i.succ) (WeightedTensor.ex_nonneg _ _ _)

end AuxiliaryTheory.PlanarValuation.Transfer2
