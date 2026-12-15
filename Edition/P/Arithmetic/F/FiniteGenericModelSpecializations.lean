/- Reading edition
Constructs a finite family of bounded generic models from which every small model arises
by specializing integer parameters of absolute value at most Xᵇ.
-/

module
public import P.Arithmetic.G.GenericModelSpecialisation

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Height4 MvPolynomial
namespace relativeGrowthStatement

section Multivariate
variable {γ ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}

def rightExponent (γ : Type) (a : ι → Fin (b + 1)) : γ ⊕ ι →₀ ℕ := ∑ i, Finsupp.single (.inr i) (a i : ℕ)

omit [DecidableEq ι] in
theorem stage_exponent_inr (a : ι → Fin (b + 1)) (j : ι) : rightExponent γ a (.inr j) = a j := by
  classical
  simp [rightExponent, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem stage_monomial_eq_prod (a : ι → Fin (b + 1)) :
    (monomial (rightExponent γ a) 1 : MvPolynomial (γ ⊕ ι) ℤ) = ∏ i, X (.inr i) ^ (a i : ℕ) := by
  rw [rightExponent, monomial_sum_one]
  exact Finset.prod_congr rfl fun i _ => X_pow_eq_monomial.symm

def genericBoundedPolynomial (e : (ι → Fin (b + 1)) → γ) : MvPolynomial (γ ⊕ ι) ℤ :=
  ∑ a, X (.inl (e a)) * ∏ i, X (.inr i) ^ (a i : ℕ)

theorem coeff_l1_norm_sum_monomial_one_le_card2 {σ α : Type} [Fintype α] (m : α → σ →₀ ℕ) :
    coeffNatAbsSum5 (∑ a, monomial (m a) (1 : ℤ)) ≤ Fintype.card α := by
  classical
  calc coeffNatAbsSum5 (∑ a, monomial (m a) (1 : ℤ))
      = ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, ∑ a, if m a = v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [coeff_sum]
        simp [coeff_monomial]
    _ = ∑ a, ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, if m a = v then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _a : α, 1 := Finset.sum_le_sum fun a _ => by
        rw [Finset.sum_ite_eq]
        split_ifs <;> omega
    _ = Fintype.card α := by simp

theorem generic_poly_bounded {n : ℕ} (hn : Fintype.card ι ≤ n) (e : (ι → Fin (b + 1)) → γ) :
    Bounded2 (n * b + 1) (genericBoundedPolynomial e) := by
  constructor
  · refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans ?_
    have h : (∏ i, X (.inr i) ^ (a i : ℕ) : MvPolynomial (γ ⊕ ι) ℤ).totalDegree ≤ n * b := by
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun i _ => ?_).trans ?_)
      · rw [totalDegree_X_pow]
        exact Nat.lt_succ_iff.1 (a i).2
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right b hn
    rw [totalDegree_X]
    omega
  · have h : genericBoundedPolynomial e = ∑ a, monomial (Finsupp.single (.inl (e a)) 1 + rightExponent γ a) (1 : ℤ) :=
      Finset.sum_congr rfl fun a _ => by rw [monomial_single_add, pow_one, stage_monomial_eq_prod]
    rw [h]
    refine (coeff_l1_norm_sum_monomial_one_le_card2 _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (b + 1) ^ Fintype.card ι ≤ (2 ^ b) ^ n :=
          (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := b))) _).trans
            (Nat.pow_le_pow_right (Nat.two_pow_pos b) hn)
      _ ≤ 2 ^ (n * b + 1) := by
          rw [← pow_mul, mul_comm]
          exact Nat.pow_le_pow_right two_pos (Nat.le_succ _)

theorem specialise_generic_poly (e : (ι → Fin (b + 1)) → γ) {c : γ → ℤ} {P : MvPolynomial (Empty ⊕ ι) ℤ}
    (hP : P.totalDegree ≤ b) (hc : ∀ a, c (e a) = P.coeff (rightExponent Empty a)) :
    specializeParameters2 c (genericBoundedPolynomial e) = P := by
  classical
  have inj : Function.Injective (rightExponent Empty : (ι → Fin (b + 1)) → _) := fun a a' h =>
    funext fun j => Fin.ext (by rw [← stage_exponent_inr (γ := Empty) a j, h, stage_exponent_inr])
  have sub : P.support ⊆ Finset.univ.image (rightExponent Empty : (ι → Fin (b + 1)) → _) := fun v hWitness => by
    refine Finset.mem_image.2 ⟨fun j => ⟨v (.inr j), Nat.lt_succ_of_le
      (((monomial_le_degreeOf _ hWitness).trans (degreeOf_le_totalDegree _ _)).trans hP)⟩, Finset.mem_univ _, ?_⟩
    ext (x | j)
    · exact x.elim
    · exact stage_exponent_inr _ j
  calc specializeParameters2 c (genericBoundedPolynomial e)
      = ∑ a : ι → Fin (b + 1), monomial (rightExponent Empty a) (P.coeff (rightExponent Empty a)) := by
        rw [genericBoundedPolynomial, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hc, ← mul_one (c (e a)), ← C_mul_monomial, stage_monomial_eq_prod]
        simp [specializeParameters2]
    _ = ∑ v ∈ Finset.univ.image (rightExponent Empty : (ι → Fin (b + 1)) → _), monomial v (P.coeff v) :=
        (Finset.sum_image (f := fun v => monomial v (P.coeff v)) inj.injOn).symm
    _ = ∑ v ∈ P.support, monomial v (P.coeff v) :=
        (Finset.sum_subset sub fun v _ hWitness => by rw [notMem_support_iff.1 hWitness, map_zero]).symm
    _ = P := support_sum_monomial_coeff P

end Multivariate

theorem nat_abs_coeff_le_of_small {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : Small2 X b P) (v : σ →₀ ℕ) :
    (P.coeff v).natAbs ≤ X ^ b := by
  by_cases hWitness : v ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hWitness).trans h.2
  · rw [notMem_support_iff.1 hWitness]
    exact Nat.zero_le _

section Univariate
variable {R S : Type} [CommRing R] [CommRing S]

def truncatedPolynomial3 (g : ℕ → R) (n : ℕ) : Polynomial R := ∑ k ∈ Finset.range n, Polynomial.C (g k) * Polynomial.X ^ k

theorem coeff_truncated_polynomial2 (g : ℕ → R) (n k : ℕ) : (truncatedPolynomial3 g n).coeff k = if k < n then g k else 0 := by
  simp only [truncatedPolynomial3, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem monic_X_pow_add_truncated_sum (g : ℕ → R) (n : ℕ) : (Polynomial.X ^ n + truncatedPolynomial3 g n).Monic :=
  Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [coeff_truncated_polynomial2, if_neg (not_lt.2 hm)])

theorem map_truncated_sum_of_coeff_eq (f : R →+* S) {g : ℕ → R} {g' : ℕ → S} {n : ℕ} (h : ∀ k < n, f (g k) = g' k) :
    (truncatedPolynomial3 g n).map f = truncatedPolynomial3 g' n := by
  ext k
  rw [Polynomial.coeff_map, coeff_truncated_polynomial2, coeff_truncated_polynomial2]
  split_ifs with hk
  · exact h k hk
  · exact map_zero f

variable {σ : Type} {g : ℕ → MvPolynomial σ ℤ} {n m : ℕ}

theorem truncated_sum_coeff_bound (hg : ∀ k, Bounded2 m (g k)) (h : n ≤ m) : BoundedCoeffPoly m (truncatedPolynomial3 g (n + 1)) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩
  · rw [coeff_truncated_polynomial2, if_neg (by omega)]
  · rw [coeff_truncated_polynomial2]
    split_ifs
    · exact hg k
    · exact ⟨by simp, by simp⟩

theorem monic_truncated_sum_coeff_bound (hg : ∀ k, Bounded2 m (g k)) (h : n ≤ m) :
    BoundedCoeffPoly m (Polynomial.X ^ n + truncatedPolynomial3 g n) := by
  have e : Polynomial.X ^ n + truncatedPolynomial3 g n = truncatedPolynomial3 (fun k => if k < n then g k else 1) (n + 1) := by
    ext1 k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_truncated_polynomial2, coeff_truncated_polynomial2]
    split_ifs <;> first | omega | simp
  rw [e]
  refine truncated_sum_coeff_bound (fun k => ?_) h
  change Bounded2 m (if k < n then g k else 1)
  split_ifs
  · exact hg k
  · have one : coeffNatAbsSum5 (∑ _a : Unit, monomial (0 : σ →₀ ℕ) (1 : ℤ)) ≤ Fintype.card Unit :=
      coeff_l1_norm_sum_monomial_one_le_card2 fun _ => 0
    rw [Fintype.sum_unique, Fintype.card_unit, ← C_apply, C_1] at one
    exact ⟨by simp, one.trans Nat.one_le_two_pow⟩

end Univariate

structure RectangleRepresentation (Φ B : Type) (s b : ℕ) where
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  pos : B → Fin s
  u : B → Φ
  u' : B → Φ
  twistedBlock : B → Φ
  rk : B → Fin (s + 1)
  degreeSum : Fin (b + 1)
  rank6 : Φ → Fin (b + 1)
  base_eq : (rk root : ℕ) = 0
  step : ∀ β ≠ root, (rk (par β) : ℕ) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

variable {Φ B : Type} {s b : ℕ}

theorem finite_rectangle_representation [Finite Φ] [Finite B] : Finite (RectangleRepresentation Φ B s b) := by
  refine Finite.of_injective
    (fun σ => (σ.inv, σ.fr, σ.root, σ.par, σ.pos, σ.u, σ.u', σ.twistedBlock, σ.rk, σ.degreeSum, σ.rank6)) ?_
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

def genericModelCoefficient (B : Type) (s b : ℕ) (j : Bool ⊕ Φ × Bool) (k : ℕ) : MvPolynomial (ModelCoefficientIndex Φ B s b ⊕ Fin s) ℤ :=
  genericBoundedPolynomial fun a => .inl (j, ⟨k % (b + 1), Nat.mod_lt k b.succ_pos⟩, a)

def RectangleRepresentation.transportModel (σ : RectangleRepresentation Φ B s b) : ImportedModel (ModelCoefficientIndex Φ B s b) s Φ B where
  dl := genericModelCoefficient B s b (.inl false) 0
  W := Polynomial.X ^ (σ.degreeSum : ℕ) + truncatedPolynomial3 (genericModelCoefficient B s b (.inl true)) σ.degreeSum
  el f := truncatedPolynomial3 (genericModelCoefficient B s b (.inr (f, false))) (b + 1)
  mp f := Polynomial.X ^ (σ.rank6 f : ℕ) + truncatedPolynomial3 (genericModelCoefficient B s b (.inr (f, true))) (σ.rank6 f)
  inv := σ.inv
  fr := σ.fr
  root := σ.root
  par := σ.par
  rk β := σ.rk β
  pos := σ.pos
  P β := genericBoundedPolynomial fun a => .inr (β, a)
  u := σ.u
  u' := σ.u'
  twistedBlock := σ.twistedBlock
  monic := ⟨monic_X_pow_add_truncated_sum _ _, fun _ => monic_X_pow_add_truncated_sum _ _⟩
  rank_le_s β := Nat.lt_succ_iff.1 (σ.rk β).2
  base_eq := σ.base_eq
  step := σ.step

theorem RectangleRepresentation.transport_model_size (σ : RectangleRepresentation Φ B s b) : BoundedModel ((s + 1) * b + 1) σ.transportModel := by
  have coeff : ∀ j k, Bounded2 ((s + 1) * b + 1) (genericModelCoefficient (Φ := Φ) B s b j k) := fun j k =>
    generic_poly_bounded (by simp) _
  have hb : b ≤ (s + 1) * b + 1 := (Nat.le_mul_of_pos_left b s.succ_pos).trans (Nat.le_succ _)
  exact ⟨coeff _ _, monic_truncated_sum_coeff_bound (coeff _) ((Nat.lt_succ_iff.1 σ.degreeSum.2).trans hb),
    fun _ => truncated_sum_coeff_bound (coeff _) hb,
    fun f => monic_truncated_sum_coeff_bound (coeff _) ((Nat.lt_succ_iff.1 (σ.rank6 f).2).trans hb),
    fun _ => generic_poly_bounded (by simp) _⟩

def modelPolynomial (𝓜 : ImportedModel Empty s Φ B) : Bool ⊕ Φ × Bool → Polynomial (MvPolynomial (Empty ⊕ Fin s) ℤ)
  | .inl false => Polynomial.C 𝓜.dl
  | .inl true => 𝓜.W
  | .inr (f, false) => 𝓜.el f
  | .inr (f, true) => 𝓜.mp f

def modelCoefficient (b : ℕ) (𝓜 : ImportedModel Empty s Φ B) : ModelCoefficientIndex Φ B s b → ℤ :=
  Sum.elim (fun q => ((modelPolynomial 𝓜 q.1).coeff q.2.1).coeff (rightExponent Empty q.2.2))
    fun q => (𝓜.P q.1).coeff (rightExponent Empty q.2)

variable {X : ℕ} {𝓜 : ImportedModel Empty s Φ B}

theorem model_poly_coeff_small (h : SmallModel3 X b 𝓜) (j : Bool ⊕ Φ × Bool) (k : ℕ) : Small2 X b ((modelPolynomial 𝓜 j).coeff k) := by
  rcases j with (_ | _) | ⟨f, _ | _⟩
  · rw [modelPolynomial, Polynomial.coeff_C]
    split_ifs
    · exact h.1
    · exact ⟨by simp, by simp [coeffNatAbsSum5]⟩
  · exact h.2.1.2 k
  · exact (h.2.2.1 f).1.2 k
  · exact (h.2.2.1 f).2.2 k

theorem specialise_coeff_var (h : SmallModel3 X b 𝓜) (j : Bool ⊕ Φ × Bool) {k : ℕ} (hk : k < b + 1) :
    specializeParameters2 (modelCoefficient b 𝓜) (genericModelCoefficient B s b j k) = (modelPolynomial 𝓜 j).coeff k :=
  specialise_generic_poly _ (model_poly_coeff_small h j k).1 fun a => by
    simp only [modelCoefficient, Sum.elim_inl, Nat.mod_eq_of_lt hk]

theorem specialise_monic_model_poly (h : SmallModel3 X b 𝓜) (j : Bool ⊕ Φ × Bool) (hm : (modelPolynomial 𝓜 j).Monic)
    (hd : (modelPolynomial 𝓜 j).natDegree ≤ b) :
    (Polynomial.X ^ (modelPolynomial 𝓜 j).natDegree + truncatedPolynomial3 (genericModelCoefficient B s b j) (modelPolynomial 𝓜 j).natDegree).map
      (specializeParameters2 (modelCoefficient b 𝓜)) = modelPolynomial 𝓜 j := by
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    map_truncated_sum_of_coeff_eq _ (g := genericModelCoefficient B s b j) (g' := fun k => (modelPolynomial 𝓜 j).coeff k) (n := (modelPolynomial 𝓜 j).natDegree)
      fun k hk => specialise_coeff_var h j (hk.trans (Nat.lt_succ_of_le hd))]
  exact hm.as_sum.symm

def rectangleRepresentationOfSmallModel (h : SmallModel3 X b 𝓜) : RectangleRepresentation Φ B s b where
  inv := 𝓜.inv
  fr := 𝓜.fr
  root := 𝓜.root
  par := 𝓜.par
  pos := 𝓜.pos
  u := 𝓜.u
  u' := 𝓜.u'
  twistedBlock := 𝓜.twistedBlock
  rk β := ⟨𝓜.rk β, Nat.lt_succ_of_le (𝓜.rank_le_s β)⟩
  degreeSum := ⟨𝓜.W.natDegree, Nat.lt_succ_of_le h.2.1.1⟩
  rank6 f := ⟨(𝓜.mp f).natDegree, Nat.lt_succ_of_le (h.2.2.1 f).2.1⟩
  base_eq := 𝓜.base_eq
  step := 𝓜.step

theorem generic_model_specialises (h : SmallModel3 X b 𝓜) : IsModelSpecialization (rectangleRepresentationOfSmallModel h).transportModel (modelCoefficient b 𝓜) 𝓜 where
  tree := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  poly := ⟨(specialise_coeff_var h (.inl false) b.succ_pos).trans Polynomial.coeff_C_zero,
    specialise_monic_model_poly h (.inl true) 𝓜.monic.1 h.2.1.1,
    fun f => ⟨(map_truncated_sum_of_coeff_eq _ (g := genericModelCoefficient B s b (.inr (f, false))) (g' := fun k => (𝓜.el f).coeff k)
        fun _ hk => specialise_coeff_var h (.inr (f, false)) hk).trans
        (Polynomial.as_sum_range_C_mul_X_pow' (𝓜.el f) (Nat.lt_succ_of_le (h.2.2.1 f).1.1)).symm,
      specialise_monic_model_poly h (.inr (f, true)) (𝓜.monic.2 f) (h.2.2.1 f).2.1⟩,
    fun β => specialise_generic_poly _ (h.2.2.2 β).1 fun _ => rfl⟩

end relativeGrowthStatement
open relativeGrowthStatement

theorem finite_generic_model_family : FiniteGenericModelCover := by
  intro Φ B _ _ s b
  haveI := finite_rectangle_representation (Φ := Φ) (B := B) (s := s) (b := b)
  refine ⟨Set.range RectangleRepresentation.transportModel, Set.finite_range _, ?_, fun X 𝓜 h =>
    ⟨_, ⟨rectangleRepresentationOfSmallModel h, rfl⟩, modelCoefficient b 𝓜, generic_model_specialises h, ?_⟩⟩
  · rintro _ ⟨σ, rfl⟩
    exact σ.transport_model_size
  · rintro (q | q)
    · exact nat_abs_coeff_le_of_small (model_poly_coeff_small h q.1 q.2.1) _
    · exact nat_abs_coeff_le_of_small (h.2.2.2 q.1) _

end ArithmeticCore.UniformSelection.PolyNorms
