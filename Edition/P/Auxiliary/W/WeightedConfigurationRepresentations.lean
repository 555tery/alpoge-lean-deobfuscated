/- Reading edition
Defines representations by weighted sums of configurations and local determination at
planar points, then derives comparison inequalities and preservation under products and
extensions.
-/

module

public import P.Auxiliary.E.ExponentialWeightedTensorValuations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianLimit
open Flat (halfSupportIntegral)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : WeightedTensor} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

def HasWeightedRepresentation (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0

def DeterminesAt (a : WeightedTensor) (φ : S → ∀ v, a.X v) (p : EuclideanPlane) {M : Type} (component2 : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → component2 s = component2 s'

theorem HasWeightedRepresentation.exists_preimage_of_ne_zero (h : HasWeightedRepresentation a μ φ) {x} (hx :
    a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra hNonzero
  push Not at hNonzero
  exact hx (by rw [h x]; exact sum_eq_zero fun s _ => ite_eq_right (hNonzero s))

theorem representation_of_injective_support (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : HasWeightedRepresentation a μ φ := fun x => by
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [sum_eq_single s (fun s' _ hNonzero => ite_eq_right fun h => hNonzero (hφ h).symm) (by simp), ite_eq_left rfl, h1]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun h => hx ⟨s, h⟩]
    exact not_not.1 fun h => hx (h0 x h)

theorem HasWeightedRepresentation.up (h : HasWeightedRepresentation a μ φ) (c : ℝ) : HasWeightedRepresentation (a.up c) μ φ := h

theorem HasWeightedRepresentation.reindex3 {S' : Type} [Fintype S'] (h : HasWeightedRepresentation a μ φ) (e :
    S' ≃ S) : HasWeightedRepresentation a (μ ∘ e) (φ ∘ e) := fun x => by
  classical
  rw [h x, ← e.sum_comp]
  rfl

theorem HasWeightedRepresentation.restrict2 {S' : Type} [Fintype S'] (h : HasWeightedRepresentation a μ φ) {f : S' →
    S} (hf : Function.Injective f)
    (h0 : ∀ s ∉ Set.range f, μ s = 0) : HasWeightedRepresentation a (μ ∘ f) (φ ∘ f) := fun x =>
  (h x).trans (Fintype.sum_of_injective f hf _ _ (fun s hs => by rw [h0 s hs, ite_self]) fun _ => rfl).symm

theorem HasWeightedRepresentation.ex_eq_zero_of_empty [IsEmpty S] (h : HasWeightedRepresentation a μ φ) (F :
    Flat) (G : ℝ) : a.ex F G = 0 := by
  have : a.T = 0 := funext fun x => by rw [h x]; simp
  simp [WeightedTensor.ex, this]

theorem upper_stack_up (a : WeightedTensor) (c : ℝ) (x) : (a.up c).UpperStack x = a.UpperStack x + c :=
  (add_assoc _ _ _).symm

open Classical in
def localMatchingKernel (a b : WeightedTensor) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : LocalKernel ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset EuclideanPlane)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun hWitness => by rw [h v (Subtype.ext hWitness)]
    · exact forall_congr' fun v => forall_congr' fun hWitness => by rw [h' v (Subtype.ext hWitness)]

theorem eq_of_local_matches (hk : ∀ v, DeterminesAt b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (localMatchingKernel a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have hz := h ((localMatchingKernel a b φ ψ).p v)
  simp only [localMatchingKernel, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
  obtain ⟨s', h1, h2⟩ := hz
  exact (h1 v rfl).trans (hk v s' s fun u hu => (h2 u hu).symm)

open Classical in
theorem prod_local_matches_eq_indicator (hk : ∀ v, DeterminesAt b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (localMatchingKernel a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hx
  · exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun v _ => congrFun hx v, fun _ _ => rfl⟩
  · by_contra hNonzero
    exact hx (eq_of_local_matches hk fun z => prod_ne_zero_iff.1 hNonzero z (mem_univ z))

theorem HasWeightedRepresentation.commutant_bound_of_pow_sub (ha : HasWeightedRepresentation a μ φ) (hb :
    HasWeightedRepresentation b μ ψ) (hk : ∀ v, DeterminesAt b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.UpperStack (φ s) ≤ b.UpperStack (ψ s)) : a.Reaches b := by
  classical
  refine WeightedTensor.ForwardStep.commutant_bound_of_pow_sub ⟨localMatchingKernel a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp only [hb _, mul_sum]
    rw [ha x, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ hNonzero => by rw [ite_eq_right hNonzero, mul_zero]) (by simp), prod_local_matches_eq_indicator hk,
      ite_eq_left rfl, ite_mul, one_mul, zero_mul]
    congr
  · obtain ⟨s, rfl⟩ := hb.exists_preimage_of_ne_zero hx'
    rw [eq_of_local_matches hk hA]
    exact hw s

theorem HasWeightedRepresentation.ex_le (ha : HasWeightedRepresentation a μ φ) (hb : HasWeightedRepresentation b μ ψ)
    (hk : ∀ v, DeterminesAt b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.UpperStack (φ s) ≤ b.UpperStack (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← WeightedTensor.ex_up]
  exact (ha.commutant_bound_of_pow_sub (hb.up c) hk fun s => (hw s).trans_eq (upper_stack_up b c _).symm).ex_le F hG

def productEncoding {S' : Type} (a b : WeightedTensor) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') : ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem HasWeightedRepresentation.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : HasWeightedRepresentation a μ φ)
    (hb : HasWeightedRepresentation b ν ψ) : HasWeightedRepresentation (a.mul b) (fun s =>
        μ s.1 * ν s.2) (productEncoding a b φ ψ) := fun x => by
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  by_cases h : x = productEncoding a b φ ψ (s, s')
  · subst h
    exact (congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h]
    by_contra hNonzero
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hNonzero
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (not_not.1 fun h => h1 (ite_eq_right h)) v, congrFun (not_not.1 fun h => h2 (ite_eq_right h)) v]

theorem constant_configuration_representation {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type)
    [Fintype M] (y : V → EuclideanPlane) :
    HasWeightedRepresentation (WeightedTensor.scaleParameter M y) (fun _ : M => 1) fun m _ => m := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine representation_of_injective_support (fun _ _ h => congrFun h v₀) (fun _ => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  refine ⟨x v₀, funext fun v => ?_⟩
  by_contra hNonzero
  exact hx (ite_eq_right fun h => hNonzero (h v v₀))

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (component2 : S → M) (q : Q → EuclideanPlane) : WeightedTensor where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  coordinateInstance := Sum.rec a.coordinateInstance fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => component2 s)
    if x = Sum.rec (φ s) (fun _ => component2 s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  w0 := a.w0

def extensionEncoding (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (component2 : S → M) (q : Q → EuclideanPlane) (s : S) :
    ∀ v, (ext a μ φ component2 q).X v := Sum.rec (φ s) fun _ => component2 s

theorem extension_representation (component2 : S → M) (q : Q → EuclideanPlane) : HasWeightedRepresentation
    (ext a μ φ component2 q) μ (extensionEncoding a μ φ component2 q) := fun _ => rfl

theorem upper_stack_extension_encoding (component2 : S → M) (q : Q → EuclideanPlane) (s : S) :
    (ext a μ φ component2 q).UpperStack (extensionEncoding a μ φ component2 q s) = a.UpperStack (φ s) :=
  congrArg (· + a.w0) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

theorem DeterminesAt.ext {p : EuclideanPlane} {N : Type} {l : S → N} (h : DeterminesAt a φ p l) (component2 : S →
    M) (q : Q → EuclideanPlane) :
    DeterminesAt (ext a μ φ component2 q) (extensionEncoding a μ φ component2 q) p l :=
  fun s s' hs => h s s' fun v hWitness => hs (.inl v) hWitness

theorem extension_determines_label (component2 : S → M) (q : Q → EuclideanPlane) (p : Q) :
    DeterminesAt (ext a μ φ component2 q) (extensionEncoding a μ φ component2 q) (q p) component2 :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem determines_coordinate (v : a.V) : DeterminesAt a φ (a.y v) fun s => φ s v := fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem DeterminesAt.mono {p : EuclideanPlane} {N N' : Type} {l : S → N} {l' : S → N'} (h : DeterminesAt a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : DeterminesAt a φ p l' := fun s s' hs => hl s s' (h s s' hs)

def copiedCoordinateEncoding (a : WeightedTensor) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (s : S) :
    ∀ v, (a.diagonalColorTensor v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem HasWeightedRepresentation.diagonalColorTensor (h : HasWeightedRepresentation a μ φ) (v₀ : a.V) (c : a.X v₀ →
    M) (q : Q → EuclideanPlane) :
    HasWeightedRepresentation (a.diagonalColorTensor v₀ c q) μ (copiedCoordinateEncoding a φ v₀ c q) := fun x => by
  classical
  simp only [WeightedTensor.diagonalColorTensor]
  split_ifs with hx
  · refine (h _).trans <| sum_congr rfl fun s _ => if_congr ⟨fun h => funext ?_, fun h => ?_⟩ rfl rfl
    · rintro (v | p)
      exacts [congrFun h v, (hx p).trans (congrArg c (congrFun h v₀))]
    · subst h
      rfl
  · exact (sum_eq_zero fun s _ => ite_eq_right fun h => hx (by subst h; exact fun _ => rfl)).symm

omit [Fintype S] in
theorem upper_stack_attach_copies (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (s : S) :
    (a.diagonalColorTensor v₀ c q).UpperStack (copiedCoordinateEncoding a φ v₀ c q s) = a.UpperStack (φ s) :=
  congrArg (· + a.w0) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)

end AuxiliaryTheory.PlanarValuation.GaussianLimit
