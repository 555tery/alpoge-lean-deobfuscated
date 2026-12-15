/- Reading edition
Builds ring homomorphisms from function fields of plane curves, proves finiteness of
places over a projective point, and bounds points with several places or forms vanishing
at many points.
-/

import P.AdditionalResults.P.PlaceOrdersOfProjectivePointsAndCurves
import P.AdditionalResults.M.MinimalPoleFunctionsUnderExtensions
set_option autoImplicit false

namespace SupplementaryConditions.C
open E291425 MvPolynomial
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

theorem exists_ringHom_of_same_kernel {R Φ L : Type} [CommRing R] [Field Φ] [Field L] (a : R →+* Φ) (b : R →+* L)
    (h : ∀ r, a r = 0 ↔ b r = 0) (s : ∀ u, ∃ r t, u = a r / a t) : ∃ φ : Φ →+* L, ∀ r, φ (a r) = b r := by
  letI := a.kerLift.toAlgebra
  haveI := (faithfulSMul_iff_algebraMap_injective (R ⧸ RingHom.ker a) Φ).2 a.kerLift_injective
  haveI : IsFractionRing (R ⧸ RingHom.ker a) Φ := .of_field _ _ fun u =>
    let ⟨r, t, e⟩ := s u
    ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.mk _ t, e⟩
  have g := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker a) (f := b) (fun r => (h r).1) fun r => (h r).2
  exact ⟨IsFractionRing.lift g, fun r => IsFractionRing.lift_algebraMap g (Ideal.Quotient.mk _ r)⟩

theorem hom (P : CoordinateFamily k 2) {L : Type} [Field L] (i : k →+* L) (z : Fin 3 → L) (h1 : eval₂ i z P.H = 0)
    (h2 : ∀ (c : L) (x : Fin 3 → k), z ≠ fun j => c * i (x j)) :
    ∃ φ : P.Φ →+* L, (∀ a, φ (algebraMap k P.Φ a) = i a) ∧ ∀ j, φ (P.y j) = (z P.b)⁻¹ * z j := by
  letI := i.toAlgebra
  replace h1 : aeval z P.H = 0 := h1
  have hHomogZeroIff : ∀ (A : ArithmeticCompatibleForms k 2) r, A.IsHomogeneous r → (aeval z A = 0 ↔ aeval P.y A = 0) := fun A r hA => by
    rw [P.homogeneous_aeval_eq_zero_iff hA]
    refine ⟨fun e => by_contra fun n => ?_, fun ⟨B, e⟩ => by rw [e, map_mul, h1, zero_mul]⟩
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h2 0 0)
    rw [zero_mul] at hb
    have : ∀ j, ∃ c : k, (z b)⁻¹ * z j = algebraMap k L c := fun j => by
      rcases eq_or_ne b j with rfl | hj
      · exact ⟨1, by rw [inv_mul_cancel₀ hb, map_one]⟩
      obtain ⟨ρ, U, V, hRel, r1⟩ := elim P.curveEq_isForm (CoordDual.of_homogeneous_ne_zero hA fun e => n (e ▸ dvd_zero _)).1
        (P.curveEq_prime.irreducible.isRelPrime_iff_not_dvd.2 n) b j hj
      have r2 := r1 L ((z b)⁻¹ • z) (inv_mul_cancel₀ hb)
      rw [aeval_smul_of_is_homogeneous P.curveEq_isForm.2, aeval_smul_of_is_homogeneous hA, h1, e, mul_zero, mul_zero, mul_zero, mul_zero, add_zero] at r2
      exact by_contra fun n => transcendental_iff_ne_algebra_map.2 (not_exists.1 n) ⟨ρ, hRel, r2⟩
    choose x hx using this
    exact h2 (z b) x (funext fun j => (mul_inv_cancel_left₀ hb _).symm.trans (congrArg _ (hx j)))
  have hb : z P.b ≠ 0 := fun e => by simpa [e, P.one] using hHomogZeroIff _ _ (isHomogeneous_X k P.b)
  have hAevalScaleIff : ∀ G : ArithmeticCompatibleForms k 2, aeval P.y G = 0 ↔ aeval ((z P.b)⁻¹ • z) G = 0 := fun G => by
    obtain ⟨A, hA, e⟩ := exists_homogenization2 G P.b le_rfl
    rw [← e _ _ P.one, ← e L ((z P.b)⁻¹ • z) (inv_mul_cancel₀ hb), aeval_smul_of_is_homogeneous hA, ← hHomogZeroIff A _ hA,
      mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hb))]
  obtain ⟨φ, g⟩ := exists_ringHom_of_same_kernel (aeval P.y : ArithmeticCompatibleForms k 2 →ₐ[k] P.Φ).toRingHom (aeval ((z P.b)⁻¹ • z) : ArithmeticCompatibleForms k 2 →ₐ[k] L).toRingHom
    hAevalScaleIff fun u => (IntermediateField.mem_adjoin_range_iff k P.y u).1 (P.gen.ge trivial)
  exact ⟨φ, fun a => (congrArg φ (aeval_C P.y a).symm).trans ((g (C a)).trans (aeval_C _ a)),
    fun j => (congrArg φ (aeval_X P.y j).symm).trans ((g (X j)).trans (aeval_X _ j))⟩

theorem not_constant_of_negative_order (P : CoordinateFamily k 2) (c : P.Φ) (x : Fin 3 → k) : P.y ≠ fun j => c * algebraMap k P.Φ (x j) := fun e => by
  obtain ⟨i, hi⟩ := P.exists_transcendental_coord
  refine transcendental_iff_ne_algebra_map.1 hi (x i / x P.b) ?_
  rw [map_div₀, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left ((congrFun e P.b).symm.trans P.one)]
  exact congrFun e i

theorem over_of_const_coords_infinite_image (f : E291425.HomogeneousSelfMap k 2) {P' P : CoordinateFamily k 2} (h : P'.H ∣ f.pull P.H) : Nonempty (Over f P' P) := by
  obtain ⟨φ, a, b⟩ := hom P (algebraMap k P'.Φ) (f.map_mem2 P'.y) ((f.aeval_pull _ _).symm.trans
    ((P'.homogeneous_aeval_eq_zero_iff (f.pull_is_homogeneous P.curveEq_isForm.2)).2 h)) fun c x e => by
      have n := f.eval_ne_zero P'.coords_ne_zero2
      have c0 : c ≠ 0 := fun h => n (by rw [e, h]; exact funext fun _ => zero_mul _)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (show x ≠ 0 from fun h => n (by rw [e, h]; exact funext fun _ => by simp))
      have h1 : ∀ v : IndexSet k P'.Φ, -v.ord2 c = f.d * -v.placeOrder3 P'.y := fun v => by
        rw [mul_neg, ← minOrd_map_eq_degree_mul f P'.coords_ne_zero2, e, IndexSet.minOrd_eq_of_attained (i := i) (n := v.ord2 c)
          (fun j => by simpa using (v.ordGe_ord_self c).mul (v.ordGe_zero_algebraMap (x j)))
          (by rw [IndexSet.ordGe_mul_iff c0, add_sub_cancel_left, v.ordGe_one_algebraMap_iff]; exact hi)]
      have h2 := finsum_congr h1
      rw [finsum_neg_distrib, finsum_ord_eq_zero, ← mul_finsum, neg_zero] at h2
      have h3 := P'.degree_pos4
      have h4 := f.d_pos
      exact (by positivity : (0 : ℤ) < f.d * P'.e).ne (by rw [P'.evalExpand]; exact h2)
  exact ⟨⟨⟨φ, a⟩, _, b⟩⟩

theorem hundred_le_lam (k : Type) [Field k] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (T : Ω),
    Transcendental k T ∧ Algebra.trdeg k Ω ≤ 1 := by
  have := IsLocalization.isAlgebraic (FractionRing (Polynomial k)) (nonZeroDivisors (Polynomial k))
  refine ⟨AlgebraicClosure (FractionRing (Polynomial k)), inferInstance, inferInstance, inferInstance, _,
    (transcendental_algebraMap_iff (algebraMap (FractionRing (Polynomial k)) _).injective).2
      ((transcendental_algebraMap_iff (IsFractionRing.injective (Polynomial k) (FractionRing (Polynomial k)))).2
        (Polynomial.transcendental_X k)), ?_⟩
  rw [← trdeg_add_eq k (FractionRing (Polynomial k)), trdeg_eq_zero (R := FractionRing (Polynomial k)), add_zero,
    ← trdeg_add_eq k (Polynomial k), trdeg_eq_zero (R := Polynomial k), add_zero, Polynomial.trdeg_of_isDomain]

omit [IsAlgClosed k] [CharZero k] in
theorem joinedRays {Ω : Type} [Field Ω] [Algebra k Ω] (Q : ArithmeticCompatibleForms k 2) (w a : Fin 3 → Ω) :
    ∃ p : Polynomial Ω, ∀ s, p.eval s = aeval (a + s • w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨.C (algebraMap k Ω c), fun s => by simp⟩
  | add p q hp hq => exact hp.elim fun u hu => hq.elim fun v hWitness => ⟨u + v, fun s => by simp [hu, hWitness]⟩
  | mul_X p i hp => exact hp.elim fun u hu => ⟨u * (.C (a i) + .X * .C (w i)), fun s => by simp [hu, mul_comm s]⟩
omit [IsAlgClosed k] [CharZero k] in
theorem exists_root_of_pow_eq {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {Q : ArithmeticCompatibleForms k 2} {d : ℕ} (hQ : Q.IsHomogeneous d)
    (d0 : d ≠ 0) (w a : Fin 3 → Ω) (ha : aeval a Q ≠ 0) : ∃ s : Ω, aeval (w + s • a) Q = 0 := by
  obtain ⟨p, hp⟩ := joinedRays Q a w
  obtain ⟨q, hq⟩ := joinedRays Q w a
  refine (IsAlgClosed.exists_root p fun e => ha ?_).imp fun s h => (hp s).symm.trans h
  rw [Polynomial.eq_C_of_degree_eq_zero e] at hp
  have h1 : q = Polynomial.X ^ d * Polynomial.C (p.coeff 0) := Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton 0).infinite_compl.mono fun s h => (hq s).trans (by
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.eval_C (a := p.coeff 0) (x := s⁻¹), hp,
        Polynomial.eval_pow, Polynomial.eval_X, ← aeval_smul_of_is_homogeneous hQ, smul_add, smul_inv_smul₀ h, add_comm]))
  simpa [h1, d0] using (hq 0).symm

theorem of_subring_hom {Q : ArithmeticCompatibleForms k 2} (hQ : CoordDual Q) (hp : Prime Q) : ∃ P : CoordinateFamily k 2, Associated P.H Q := by
  obtain ⟨Ω, _, _, _, T, hT, hTSpec⟩ := hundred_le_lam k
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → k, eval a (Q * X 0) ≠ 0 := by_contra fun n =>
    mul_ne_zero hQ.1 (X_ne_zero 0) (MvPolynomial.funext fun a => (not_not.1 (not_exists.1 n a)).trans (map_zero _).symm)
  rw [map_mul, eval_X, mul_ne_zero_iff] at ha
  have d0 : Q.totalDegree ≠ 0 := fun e => hp.not_isUnit (by
    rw [totalDegree_eq_zero_iff_eq_C] at e
    rw [e, eval_C] at ha
    rw [e]
    exact ha.1.isUnit.map C)
  obtain ⟨s, hs⟩ := exists_root_of_pow_eq hQ.2 d0 ![0, 1, T] (fun i => algebraMap k Ω (a i)) fun e =>
    ha.1 ((map_eq_zero (Algebra.ofId k Ω)).1 ((algHom_aeval (Algebra.ofId k Ω) a Q).trans e))
  generalize hz : (![0, 1, T] + s • fun i => algebraMap k Ω (a i)) = z at hs
  have a0 : algebraMap k Ω (a 0) ≠ 0 := (map_ne_zero _).2 ha.2
  have l1 : algebraMap k Ω (a 0) * z 1 - algebraMap k Ω (a 1) * z 0 = algebraMap k Ω (a 0) := by
    rw [← hz]; simp; ring
  have hLinComb : algebraMap k Ω (a 0) * z 2 - algebraMap k Ω (a 2) * z 0 = algebraMap k Ω (a 0) * T := by
    rw [← hz]; simp; ring
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (show z ≠ 0 from fun e => a0 (by simpa [e] using l1.symm))
  obtain ⟨Φ, _, _, j, y, hy, top⟩ : ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra k Φ) (j : Φ →ₐ[k] Ω) (y : Fin 3 → Φ),
      (∀ i, j (y i) = (z b)⁻¹ * z i) ∧ IntermediateField.adjoin k (Set.range y) = ⊤ :=
    ⟨IntermediateField.adjoin k (Set.range fun i => (z b)⁻¹ * z i), inferInstance, inferInstance, IntermediateField.val _,
      fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, fun _ => rfl, IntermediateField.lift_injective _ (by
        rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]; rfl)⟩
  have : OneVariableFunctionField k Φ := of_finite_generated_trdeg y top ((trdeg_le_of_injective j j.injective).trans hTSpec)
    (t := (a 0 • y 2 - a 2 • y 0) / (a 0 • y 1 - a 1 • y 0)) fun h => hT (by
      have h1 := h.algHom j
      simp only [map_div₀, map_sub, Algebra.smul_def, map_mul, AlgHom.commutes, hy, mul_left_comm _ (z b)⁻¹,
        ← mul_sub, l1, hLinComb] at h1
      rwa [← mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero (inv_ne_zero hb) a0)] at h1)
  have h1 : y b = 1 := (map_eq_one_iff j j.injective).1 ((hy b).trans (inv_mul_cancel₀ hb))
  have h2 : aeval y Q = 0 := (map_eq_zero j).1 (by
    rw [algHom_aeval j, show (fun i => j (y i)) = (z b)⁻¹ • z from funext hy, aeval_smul_of_is_homogeneous hQ.2, hs, mul_zero])
  exact ⟨⟨Φ, y, b, h1, top⟩, (CoordinateFamily.curveEq_prime _).associated_of_dvd hp ((CoordinateFamily.homogeneous_aeval_eq_zero_iff _ hQ.2).1 h2)⟩

variable (P : CoordinateFamily k 2)
theorem transfer_coefficient_sum_vanishing (n : ℕ) (S : Finset (IndexSet k P.Φ)) (M : IndexSet k P.Φ → ℕ) (h : ∑ v ∈ S, M v < P.e * n) :
    ∃ A : ArithmeticCompatibleForms k 2, A.IsHomogeneous (n + P.e) ∧ aeval P.y A ≠ 0 ∧ ∀ v ∈ S, v.VanishesToOrder P.y A (M v) := by
  obtain ⟨A, h1, h2⟩ := exists_independent_forms_mod P.curveEq_isForm n
  choose a ha using fun (v : IndexSet k P.Φ) i => v.exists_common_frame_coordinates (M v) _ (v.vanishesToOrder_zero P.y (A i))
  obtain ⟨c, hc, i, hi⟩ := (Fintype.not_linearIndependent_iff (R := k)
    (v := fun i (p : Σ v : S, Fin (M v)) => a p.1 i p.2)).1 fun h' => h.not_ge (by
      simpa [Finset.sum_attach, CoordinateFamily.e] using h'.fintype_card_le_finrank)
  have h3 : (∑ i, c i • A i).IsHomogeneous (n + P.e) :=
    (homogeneousSubmodule _ k _).sum_mem fun i _ => (homogeneousSubmodule _ k _).smul_mem _ (h1 i)
  refine ⟨_, h3, fun e => hi (congrFun (h2 c ((P.homogeneous_aeval_eq_zero_iff h3).1 e)) i), fun v hWitness => ?_⟩
  have h4 := IndexSet.OrderGE.sum2 (s := Finset.univ) fun i _ => (ha v i).smul (c i)
  have h5 : ∀ j, ∑ i, c i * a v i j = 0 := fun j => by simpa using congrFun hc ⟨⟨v, hWitness⟩, j⟩
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul] at h4
  rw [Finset.sum_comm] at h4
  simpa only [IndexSet.VanishesToOrder, map_sum, map_smul, ← Finset.sum_smul, h5, zero_smul, Finset.sum_const_zero, sub_zero] using h4

theorem exists_prime_valuation_of_not_integral {O w : IndexSet k P.Φ} (hw : w ≠ O) : ∃ x, InitialLabel O x ∧ -(((2 * P.e + 3) * P.e : ℕ) : ℤ) ≤ O.ord2 x := by
  classical
  have e0 := P.degree_pos4
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = P.e * (P.e + 3) := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨A, a1, a2, a3⟩ := transfer_coefficient_sum_vanishing P (P.e + 3) {O} (fun _ => N) (by simp [← hN])
  obtain ⟨μ, hμ⟩ : ∃ μ : IndexSet k P.Φ → ℕ, ∀ v, v.ord2 (aeval P.y A) = (P.e + 3 + P.e : ℕ) * v.placeOrder3 P.y + μ v :=
    ⟨fun v => (v.ord2 (aeval P.y A) - (P.e + 3 + P.e : ℕ) * v.placeOrder3 P.y).toNat, fun v => by
      have := (v.ordGe_iff_le_ord a2).1 ((IndexSet.vanishes_iff_zero_or_le_order a1).1 (v.vanishesToOrder_zero P.y A))
      rw [Int.toNat_of_nonneg (by linarith)]
      ring⟩
  have m1 : ∀ (v : IndexSet k P.Φ) (n : ℤ), v.VanishesToOrder P.y A n ↔ n ≤ μ v := fun v n => by
    rw [IndexSet.vanishes_iff_zero_or_le_order a1, v.ordGe_iff_le_ord a2, hμ, add_le_add_iff_left]
  obtain ⟨T, t1, t2, hMuZeroOutside⟩ : ∃ T : Finset (IndexSet k P.Φ), O ∉ T ∧ w ∈ T ∧ ∀ v, v ≠ O → v ∉ T → μ v = 0 :=
    ⟨(insert w (finite_vanishing_places a1 a2).toFinset).erase O, by simp, by simp [hw], fun v h h' => by
      simp only [Finset.mem_erase, Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, m1] at h'
      by_contra n
      exact h' ⟨h, .inr (by omega)⟩⟩
  have h1 := sum_orders_le_degree_mul_height a1 a2 (insert O T) (fun v => μ v) fun v _ => (m1 v _).2 le_rfl
  have h2 := (m1 O _).1 (a3 O (Finset.mem_singleton_self O))
  rw [Finset.sum_insert t1, ← P.evalExpand] at h1
  norm_cast at h1 h2
  obtain ⟨B, hScaledNOneLe, hANOneLe, hFirstIndexCard⟩ := transfer_coefficient_sum_vanishing P (P.e + 3) T (fun v => μ v + if v = w then 1 else 0) (by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos t2]
    nlinarith)
  have h3 : ∀ (v : IndexSet k P.Φ) (n : ℤ), v.VanishesToOrder P.y B n → n - μ v ≤ v.ord2 (aeval P.y B / aeval P.y A) := fun v n h => by
    rw [IndexSet.vanishes_iff_zero_or_le_order hScaledNOneLe, v.ordGe_iff_le_ord hANOneLe] at h
    rw [v.order_div2 hANOneLe a2, hμ]
    linarith
  have h4 : weightedSimplex O (aeval P.y B / aeval P.y A) := fun v hWitness => (le_base_of_le_direction v le_rfl).2 (by
    by_cases e : v ∈ T
    · have := h3 v _ (hFirstIndexCard v e)
      omega
    · simpa [hMuZeroOutside v hWitness e] using h3 v 0 (v.vanishesToOrder_zero _ _))
  obtain ⟨x, h5, hx2⟩ := exists_minimal_pole_function h4 (by_contra fun n => by
    obtain ⟨c, e⟩ := h4.const (not_lt.1 n)
    simpa [e] using h3 w _ (hFirstIndexCard w t2))
  have h7 := h3 O 0 (O.vanishesToOrder_zero _ _)
  exact ⟨x, h5, le_trans (by
    rw [show 2 * P.e + 3 = P.e + 3 + P.e by ring]
    generalize (P.e + 3 + P.e) * P.e = M at h1
    omega) hx2⟩

theorem card_multi_place_points_le {τ : Type} (t : Finset τ) (x : τ → Fin 3 → k) (hx : ∀ i j, ∀ c : k, x i = c • x j → i = j)
    (h : ∀ j ∈ t, ∃ v v' : IndexSet k P.Φ, v ≠ v' ∧ v.orthogonalCore P.y (x j) ∧ v'.orthogonalCore P.y (x j)) : t.card ≤ P.e ^ 2 + 1 := by
  classical
  by_contra n
  obtain ⟨s, s1, s2⟩ := Finset.exists_subset_card_eq (not_le.1 n)
  choose v v' h1 h2 h3 using fun j : s => h j (s1 j.2)
  have u : ∀ {i j : s} {w : IndexSet k P.Φ}, w.orthogonalCore P.y (x i) → w.orthogonalCore P.y (x j) → i = j := fun a b =>
    let ⟨c, e⟩ := b.unique2 a
    Subtype.ext (hx _ _ c e)
  have c1 := Finset.card_image_of_injective Finset.univ (f := v) fun i j e => u (h2 i) (e ▸ h2 j)
  have c2 := Finset.card_image_of_injective Finset.univ (f := v') fun i j e => u (h3 i) (e ▸ h3 j)
  have ne : ∀ i j, v i ≠ v' j := fun i j e => h1 i (by rw [e, u (h2 i) (e ▸ h3 j)])
  rw [Finset.card_univ, Fintype.card_coe, s2] at c1 c2
  obtain ⟨_, hO⟩ := Finset.card_pos.1 (c1 ▸ Nat.succ_pos _)
  obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (id hO)
  obtain ⟨N, hN⟩ : ∃ N, N + 3 = 3 * P.e := ⟨3 * P.e - 3, by have := P.degree_pos4; omega⟩
  obtain ⟨A, a1, a2, a3⟩ := transfer_coefficient_sum_vanishing P (P.e + 3) (Finset.univ.image v) (fun w => 1 + if w = v o then N else 0) (by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hO, ← Finset.card_eq_sum_ones, c1]
    nlinarith)
  have h4 := sum_orders_le_degree_mul_height a1 a2 (Finset.univ.image v ∪ Finset.univ.image v')
    (fun w => ((1 + if w = v o then N else 0 : ℕ) : ℤ)) fun w hw => (Finset.mem_union.1 hw).elim (a3 w) fun e => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 e
      rw [if_neg (ne o j).symm]
      exact ((h3 j).vanishes_iff_zero_or_le_order a1).2 (((h2 j).vanishes_iff_zero_or_le_order a1).1
        ((a3 _ (Finset.mem_image_of_mem v (Finset.mem_univ j))).mono (by omega)))
  rw [← Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_union_left _ hO),
    ← Finset.card_eq_sum_ones, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun w a b => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a
      obtain ⟨j, -, e⟩ := Finset.mem_image.1 b
      exact ne i j e.symm), c1, c2, ← P.evalExpand] at h4
  norm_cast at h4
  nlinarith

theorem finite_places_over_point (x : Fin 3 → k) : {v : IndexSet k P.Φ | v.orthogonalCore P.y x}.Finite := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact Set.finite_empty.subset fun _ h => h.1 rfl
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (not_constant_of_negative_order P (P.y i) fun j => x j / x i)
  have hA : (X j - C (x j / x i) * X i : ArithmeticCompatibleForms k 2).IsHomogeneous 1 :=
    (isHomogeneous_X k j).sub (isHomogeneous_C_mul_X _ i)
  refine (finite_vanishing_places (y := P.y) hA (by simpa [sub_eq_zero, mul_comm] using hj)).subset fun v h => (h.vanishes_iff_zero_or_le_order hA).2 ?_
  rw [map_sub, map_mul, eval_C, eval_X, eval_X, div_mul_cancel₀ _ hi, sub_self]

theorem aeval_eq_zero_of_many_zeros {τ : Type} {A : ArithmeticCompatibleForms k 2} {r : ℕ} (hA : A.IsHomogeneous r) (t : Finset τ) (x : τ → Fin 3 → k)
    (ht : r * P.e < t.card) (hx : ∀ i j, ∀ c : k, x i = c • x j → i = j)
    (h : ∀ j ∈ t, eval (x j) A = 0 ∧ ∃ v : IndexSet k P.Φ, v.orthogonalCore P.y (x j)) : aeval P.y A = 0 := by
  classical
  by_contra n
  choose v hWitness using fun j : t => (h j j.2).2
  have h1 := card_vanishing_places_le hA n (Finset.univ.image v) fun w hw => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    exact ((hWitness j).vanishes_iff_zero_or_le_order hA).2 (h j j.2).1
  rw [Finset.card_image_of_injective (f := v) _ fun i j e => Subtype.ext
    (((hWitness j).unique2 (e ▸ hWitness i)).elim (hx _ _)), ← P.evalExpand,
    Finset.card_univ, Fintype.card_coe] at h1
  exact ht.not_ge (by exact_mod_cast h1)

end
end SupplementaryConditions.C
