/- Reading edition
Characterizes products of rational kernels that depend on individual label fibers and uses
this factorization to construct weight-preserving forward steps between tensors.
-/

module

public import P.Auxiliary.E.ExponentialWeightedTensorValuations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

open Classical in
def ratIndicator (p : Prop) : ℚ := if p then 1 else 0

theorem rat_indicator_of_true {p : Prop} (h : p) : ratIndicator p = 1 := ite_eq_left h
theorem rat_indicator_of_false {p : Prop} (h : ¬p) : ratIndicator p = 0 := ite_eq_right h
theorem rat_indicator_ne_zero_iff {p : Prop} : ratIndicator p ≠ 0 ↔ p := by simp [ratIndicator]
theorem ite_eq_rat_indicator_mul {p : Prop} {_ : Decidable p} (c : ℚ) : (if p then c else 0) = ratIndicator p * c := by
  by_cases h : p <;> simp [ratIndicator, h]
theorem rat_indicator_and (p q : Prop) : ratIndicator (p ∧ q) = ratIndicator p * ratIndicator q := by
  by_cases h : p <;> by_cases h' : q <;> simp [ratIndicator, h, h']
theorem rat_indicator_forall {J : Type} [Fintype J] (p : J → Prop) : ratIndicator (∀ j, p j) = ∏ j, ratIndicator (p j) := by
  classical
  simp only [ratIndicator, Fintype.prod_boole]
  congr
theorem sum_indicator_eq_mul2 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, ratIndicator (j = a) * f j = f a := by
  classical
  simp [ratIndicator]
theorem sum_indicator_eq_mul_rev {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, ratIndicator (a = j) * f j = f a := by
  classical
  simp [ratIndicator]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → EuclideanPlane} {y' : V' → EuclideanPlane}

def DependsOnLabel (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (z : EuclideanPlane) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) → K x₁ x₁' = K x₂ x₂'

def localKernelMonoid (X : V → Type) (X' : V' → Type) (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, DependsOnLabel y y' z K}

theorem DependsOnLabel.mem_hom_iff_intertwines {z : EuclideanPlane} {K : (∀ v, X v) → (∀ v, X' v) →
    ℚ} (h : DependsOnLabel y y' z K) : K ∈ localKernelMonoid X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem mul_mem_local_kernel_monoid {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelMonoid X X' y y')
    (h' : K' ∈ localKernelMonoid X X' y y') :
    (fun x x' => K x x' * K' x x') ∈ localKernelMonoid X X' y y' := mul_mem h h'

theorem prod_mem_local_kernel_monoid {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ localKernelMonoid X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ localKernelMonoid X X' y y' := by
  have e : (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j := by
    funext x x'
    simp only [Finset.prod_apply]
  exact e ▸ prod_mem h

theorem const_mem_local_kernel_monoid (c : ℚ) : (fun _ _ => c) ∈ localKernelMonoid X X' y y' :=
  DependsOnLabel.mem_hom_iff_intertwines (z := 0) fun _ _ _ _ _ _ => rfl

theorem indicator_mem_of_local_forall {J : Type} [Finite J] (z : J → EuclideanPlane) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, DependsOnLabel y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => ratIndicator (P x x')) ∈ localKernelMonoid X X' y y' := by
  have := Fintype.ofFinite J
  simp only [hP, rat_indicator_forall]
  exact prod_mem_local_kernel_monoid _ fun j _ => DependsOnLabel.mem_hom_iff_intertwines (z :=
      z j) fun _ _ _ _ h₁ h₂ => by simp only [h j _ _ _ _ h₁ h₂]

theorem local_kernel_pullback {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelMonoid X X' y y') {w : W →
    EuclideanPlane} {w' : W' → EuclideanPlane}
    (σ : EuclideanPlane → EuclideanPlane) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ localKernelMonoid Y Y' w w' := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact DependsOnLabel.mem_hom_iff_intertwines (z := σ z) fun _ _ _ _ h₁ h₂ =>
      hz _ _ _ _ (fun v hWitness => hφ v _ _ (hWitness ▸ h₁)) fun v hWitness => hφ' v _ _ (hWitness ▸ h₂)
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact mul_mem_local_kernel_monoid h h'

theorem local_kernel_swap {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelMonoid X X' y y') :
    (fun x' x => K x x') ∈ localKernelMonoid X' X y' y := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact DependsOnLabel.mem_hom_iff_intertwines (z := z) fun _ _ _ _ h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact mul_mem_local_kernel_monoid h h'

theorem exists_label_factorization {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ localKernelMonoid X X' y y') (Z :
    Finset EuclideanPlane) {z₀ : EuclideanPlane}
    (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : EuclideanPlane → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, DependsOnLabel y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  have single : ∀ K : (∀ v, X v) → (∀ v, X' v) → ℚ, ∀ z ∈ Z, DependsOnLabel y y' z K →
      ∃ A : EuclideanPlane → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, DependsOnLabel y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
    refine fun K z hz hK => ⟨fun z' x x' => if z' = z then K x x' else 1, fun z' _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · beta_reduce
      split_ifs with e
      · exact hK _ _ _ _ (e ▸ h₁) (e ▸ h₂)
      · rfl
    · rw [prod_ite_eq', ite_eq_left hz]
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    by_cases hDataZ : z ∈ Z
    · exact single K z hDataZ hz
    · exact single K z₀ h₀ fun _ _ _ _ _ _ =>
        hz _ _ _ _ (fun v hWitness => absurd (hWitness ▸ hy v) hDataZ) fun v hWitness => absurd (hWitness ▸ hy' v) hDataZ
  | one => exact ⟨1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ h h' =>
    obtain ⟨A, hA, e⟩ := h
    obtain ⟨A', hA', e'⟩ := h'
    refine ⟨A * A', fun z _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [Pi.mul_apply, hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp only [Pi.mul_apply, e, e', prod_mul_distrib]

theorem mem_iff_exists_local_factors [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ localKernelMonoid X X' y y' ↔ ∃ S : LocalKernel ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    obtain ⟨A, hA, e⟩ := exists_label_factorization h (insert 0 (univ.image y ∪ univ.image y')) (mem_insert_self _ _)
      (fun v => by simp) fun v => by simp
    refine ⟨{ Z := (insert 0 (univ.image y ∪ univ.image y') : Finset EuclideanPlane), place := Subtype.val
              p := fun v => ⟨y v, by simp⟩, p' := fun v => ⟨y' v, by simp⟩, hp := fun _ => rfl, hp' := fun _ => rfl
              A := fun z => A z
              loc := fun z _ _ _ _ h₁ h₂ => hA z _ _ _ _ (fun v hWitness => h₁ v (Subtype.ext hWitness))
                fun v hWitness => h₂ v (Subtype.ext hWitness) }, fun x x' => ?_⟩
    exact (e x x').trans (prod_coe_sort _ fun z => A z x x').symm
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z, S.A z x x' from funext₂ hS]
    exact prod_mem_local_kernel_monoid _ fun z _ => DependsOnLabel.mem_hom_iff_intertwines (z := S.place z) fun _ _ _ _ h₁ h₂ =>
      S.loc z _ _ _ _ (fun v hWitness => h₁ v (hWitness ▸ S.hp v)) fun v hWitness => h₂ v (hWitness ▸ S.hp' v)

theorem exists_factors_iff_exists_kernel [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type} (T : A → (∀ v, X v) → ℚ)
    (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : LocalKernel ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ localKernelMonoid X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨_, mem_iff_exists_local_factors.2 ⟨S, fun _ _ => rfl⟩, hT, fun ω x x' h h' =>
      hw ω x x' h fun z => prod_ne_zero_iff.1 h' z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := mem_iff_exists_local_factors.1 hK
    exact ⟨S, fun ω x => by simp only [← hS, hT], fun ω x x' h h' =>
      hw ω x x' h (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => h' z)⟩

end kernels

theorem WeightedTensor.forward_step_of_local_kernel {a b : WeightedTensor} {K : (∀ v, a.X v) → (∀ v, b.X v) →
    ℚ} (hK : K ∈ localKernelMonoid a.X b.X a.y b.y)
    (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x') (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.UpperStack x ≤ b.UpperStack x') :
    a.ForwardStep b := by
  obtain ⟨S, h, h'⟩ := (exists_factors_iff_exists_kernel (fun _ : Unit => a.T) (fun _ => b.T) fun x x' =>
      a.UpperStack x ≤ b.UpperStack x').2
    ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, h (), h' ()⟩

theorem WeightedTensor.Reaches.ne_zero_of_ne_zero {a b : WeightedTensor} (h : a.Reaches b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hT, -⟩ := hs
    exact fun hc => ih (funext fun x => by simp [hT, hc])

theorem WeightedTensor.ex_eq_of_mutual_reachability (F : Flat) (G : ℝ) {a b : WeightedTensor} (h : a.Reaches b)
    (h' : b.Reaches a) : a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := not_not.1 fun hb => h'.ne_zero_of_ne_zero hb h0
    simp only [WeightedTensor.ex, h0, hb, ite_true]
  · have hb := h.ne_zero_of_ne_zero h0
    simp only [WeightedTensor.ex, h0, hb, ite_false, le_antisymm (h.value_le F h0) (h'.value_le F hb)]

theorem refl_trans_gen_pi_of_finite {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop} (hr : ∀ p a, r p a a)
    {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a
      (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | insert p s hp ih =>
    refine ih.trans ?_
    have e : s.piecewise b a = Function.update (s.piecewise b a) p (a p) := by
      rw [← piecewise_eq_of_notMem s b a hp, Function.update_eq_self]
    rw [piecewise_insert, e, Function.update_idem]
    refine (h p).lift (Function.update (s.piecewise b a) p) fun c c' hc q => ?_
    by_cases hq : q = p
    · subst hq
      simpa using hc
    · simpa [Function.update_of_ne hq] using hr q _

end AuxiliaryTheory.PlanarValuation
