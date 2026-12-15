/- Reading edition
Shows that sections controlled by bounded forms and their quotients against Jacobian
powers have bounded size, then assembles all estimates into the full bounded-size package
for a pair.
-/

module
public import P.Arithmetic.S.SizeBoundsForCoordinatesAndJacobians
public import P.Arithmetic.G.GrowthFunctionIterateBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
open StatementData NumberField MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.AbcCriteria

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem dimension_le_of_pair_bounded2 (hP : PairBounded2 g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

theorem alg_of_size_sections_quotients (hG : Good G) (hS : Size2.BoxEstimates G) (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) {m k N : ℕ}
    {f : Fin N → P.K} (hf : FormsBounded2 g P T m k f) :
    (∀ i, AlgOfSize2 (G^[6] g) (P.x ∘ T) (f i) ∧ AlgOfSize2 (G^[6] g) (P.x ∘ T) (f i)⁻¹) ∧
    ∀ J : P.K, AlgOfSize2 (G^[6] g) (P.x ∘ T) J → ∀ i b,
      AlgOfSize2 (G^[8] g) (P.x ∘ T) (P.x b ^ k * J ^ m / f i) := by
  classical
  obtain ⟨hMAux8, hResult2, -⟩ := hS
  obtain ⟨hP, hAuxBound6, hq⟩ := hf
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun hij => hG.iterate_growth_le_tower hij le_rfl
  have hs : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  let E := coordinateParameterField P T hind
  have hx : ∀ b, AlgOfSize2 g (P.x ∘ T) (P.x b) := hP.2.2.1
  have up : ∀ {i j : ℕ} {a : P.K}, AlgOfSize2 (G^[i] g) (P.x ∘ T) a → i ≤ j →
      AlgOfSize2 (G^[j] g) (P.x ∘ T) a :=
    fun h hij => alg_of_size_mono2 h (hmono hij)
  have mul : ∀ {i} {a b : P.K}, AlgOfSize2 (G^[i] g) (P.x ∘ T) a → AlgOfSize2 (G^[i] g) (P.x ∘ T) b →
      AlgOfSize2 (G^[i + 1] g) (P.x ∘ T) (a * b) := fun ha hb => by
    rw [← hs]; exact (hMAux8 E _ _ _ ha hb).2.1
  have inv : ∀ {i} {a : P.K}, AlgOfSize2 (G^[i] g) (P.x ∘ T) a →
      AlgOfSize2 (G^[i + 1] g) (P.x ∘ T) a⁻¹ :=
    fun ha => by rw [← hs]; exact (hMAux8 E _ _ _ ha ha).2.2.2.1
  have hxi : ∀ i b, AlgOfSize2 (G^[i] g) (P.x ∘ T) (P.x b) := fun i b =>
    up (i := 0) (hx b) (Nat.zero_le i)
  have zero : ∀ i, AlgOfSize2 (G^[i + 1] g) (P.x ∘ T) (0 : P.K) := fun i => by
    have h := (hMAux8 E _ _ _ (hxi i 0) (hxi i 0)).2.2.2.2.2 0 (by simp)
    rw [hs, Int.cast_zero] at h
    exact h
  have det : ∀ {i} {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P.K),
      Fintype.card ι ≤ G^[i] g → (∀ a b, AlgOfSize2 (G^[i] g) (P.x ∘ T) (A a b)) →
      AlgOfSize2 (G^[i + 1] g) (P.x ∘ T) A.det := fun A hc hA => by
    rw [← hs]; exact (hResult2 E _ _).2 A hc hA
  have diag : ∀ (i : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → P.K),
      Fintype.card ι ≤ G^[i + 1] g →
      (∀ a, AlgOfSize2 (G^[i + 1] g) (P.x ∘ T) (v a)) →
      AlgOfSize2 (G^[i + 2] g) (P.x ∘ T) (Matrix.diagonal v).det := fun i _ _ _ v hc hWitness => by
    refine det (i := i + 1) _ hc fun a b => ?_
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact hWitness a
    · exact zero i
  have hIndexJ : P.logJacobian2 (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := log_jacobian_eq_inv_prod_of_dual hD
  have hJNonneg : P.logJacobian2 (P.x ∘ T) ^ m ≠ 0 := by
    rw [hIndexJ]
    exact pow_ne_zero _ (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => P.x_ne _))
  have hJ4 : P.logJacobian2 (P.x ∘ T) ^ m =
      (Matrix.diagonal fun p : Fin P.n × Fin m => (P.x (T p.1))⁻¹).det := by
    rw [Matrix.det_diagonal, Fintype.prod_prod_type, hIndexJ]
    simp [Finset.prod_pow, Finset.prod_inv_distrib]
  have hJs : AlgOfSize2 (G^[2] g) (P.x ∘ T) (P.logJacobian2 (P.x ∘ T) ^ m) := by
    rw [hJ4]
    refine diag 0 _ ?_ fun p => ?_
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.val_prod_le_add (i := 0) (dimension_le_of_pair_bounded2 hP) (by simp; omega)
    · exact inv (i := 0) (hx _)
  have hf1 : ∀ i, AlgOfSize2 (G^[3] g) (P.x ∘ T) (f i) := fun i => by
    have hq5 : AlgOfSize2 (G^[1] g) (P.x ∘ T) (f i / P.logJacobian2 (P.x ∘ T) ^ m) := by
      rw [Function.iterate_one]; exact (hResult2 E g _).1 P.x _ hx (hq i)
    have h := mul (up hq5 (by norm_num)) hJs
    rwa [div_mul_cancel₀ _ hJNonneg] at h
  have hf : ∀ i, AlgOfSize2 (G^[6] g) (P.x ∘ T) (f i) ∧ AlgOfSize2 (G^[6] g) (P.x ∘ T) (f i)⁻¹ :=
    fun i => ⟨up (hf1 i) (by norm_num), up (inv (hf1 i)) (by norm_num)⟩
  refine ⟨hf, fun J hJ10 i b => ?_⟩
  have hProdBound : P.x b ^ k * J ^ m / f i = (Matrix.diagonal (Sum.elim (fun _ : Fin k => P.x b)
      (Sum.elim (fun _ : Fin m => J) fun _ : Unit => (f i)⁻¹))).det := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp [div_eq_mul_inv, mul_assoc]
  rw [hProdBound]
  refine up (diag 5 _ ?_ fun a => ?_) (by norm_num)
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hG.add_le_iterate (5 + 1) g
    omega
  · rcases a with a | a | a
    · exact hxi _ b
    · exact hJ10
    · exact (hf i).2

theorem sized_of_forms_bounded (hG : Good G) (hS : Size2.BoxEstimates G) (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) {m k N t : ℕ}
    {f : Fin N → P.K} (hf : FormsBounded2 g P T m k f) (ht : t ≤ g) {u : Fin t → P.K}
    (hu : ∀ l, QuotOfSize2 g P.x (u l)) :
    Sized2 P T (G^[8] g) m k u f := by
  obtain ⟨hc, hr, hu', hj, hEvalEq6⟩ := alg_of_size_coordinates_jacobians hG hS hf.1 hD u hu
  obtain ⟨hSection, hquot⟩ := alg_of_size_sections_quotients hG hS hD hf
  have up : ∀ {a : P.K}, AlgOfSize2 (G^[6] g) (P.x ∘ T) a → AlgOfSize2 (G^[8] g) (P.x ∘ T) a :=
    fun h => alg_of_size_mono2 h (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hM : P.M ≤ g := by have := hf.1.1; omega
  exact {
    card := growth_iterate_dominates_params hG (dimension_le_of_pair_bounded2 hf.1) hM ht
    coord := fun b => ⟨up (hc b).1, up (hc b).2⟩
    ratio := fun i b => up (hr i b)
    unit := fun l => ⟨up (hu' l).1, up (hu' l).2⟩
    jac := fun I I' => ⟨up (hj I I').1, up (hj I I').2.1, up (hj I I').2.2⟩
    form := fun j b => ⟨up (hEvalEq6 j b).1, up (hEvalEq6 j b).2⟩
    sec := fun i => ⟨up (hSection i).1, up (hSection i).2⟩
    quot := fun I b i => hquot _ (hj I I).1 i b }

end ArithmeticCore.EffectiveHeights.GaussianChartsFromTransfer
