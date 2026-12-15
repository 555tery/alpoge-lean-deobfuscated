/- Reading edition
Combines polynomial coefficient estimates, growth bounds and determinant identities to
derive a homogeneous bound from polynomial system estimates and elimination bounds.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications

public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta

namespace HomogeneousHypersurfaceHeightBound

def coeffL1Norm11 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_l1_norm_eq_sum_of_support_subset10 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    coeffL1Norm11 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem coeff_l1_norm_add_le14 {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffL1Norm11 (P + Q) ≤ coeffL1Norm11 P + coeffL1Norm11 Q := by
  classical
  rw [coeff_l1_norm_eq_sum_of_support_subset10 (P + Q) _ support_add, coeff_l1_norm_eq_sum_of_support_subset10 P (P.support ∪ Q.support)
    Finset.subset_union_left, coeff_l1_norm_eq_sum_of_support_subset10 Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coeff_l1_norm_sum_le14 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffL1Norm11 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffL1Norm11 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffL1Norm11]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_l1_norm_add_le14 _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_l1_norm_monomial6 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : coeffL1Norm11 (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffL1Norm11]
  · simp [coeffL1Norm11, support_monomial, hc]

theorem coeff_l1_norm_neg7 {σ : Type} (P : MvPolynomial σ ℤ) : coeffL1Norm11 (-P) = coeffL1Norm11 P := by
  simp [coeffL1Norm11, support_neg]

theorem nat_abs_coeff_le_coeff_l1_norm4 {σ : Type} (P : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : (P.coeff a).natAbs ≤ coeffL1Norm11 P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
  · simp [notMem_support_iff.mp ha]

theorem coeff_l1_norm_rename_le5 {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : coeffL1Norm11 (rename e P) ≤ coeffL1Norm11 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_l1_norm_sum_le14 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, coeff_l1_norm_monomial6]

theorem total_degree_pderiv_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)

theorem coeff_l1_norm_pderiv_le3 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    coeffL1Norm11 (pderiv i P) ≤ P.totalDegree * coeffL1Norm11 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_l1_norm_sum_le14 _ _).trans ?_
  rw [coeffL1Norm11, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, coeff_l1_norm_monomial6, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))


theorem bounded_rename22 {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded2 g P) :
    Bounded2 g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (coeff_l1_norm_rename_le5 e P).trans h.2⟩

theorem bounded_pderiv_three_mul {σ : Type} {g : ℕ} (i : σ) {P : MvPolynomial σ ℤ} (h : Bounded2 g P) :
    Bounded2 (3 * g) (pderiv i P) := by
  refine ⟨(total_degree_pderiv_le P i).trans (h.1.trans (by omega)), (coeff_l1_norm_pderiv_le3 P i).trans ?_⟩
  calc P.totalDegree * coeffL1Norm11 P ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ ≤ 2 ^ (3 * g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem bounded_neg2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (coeff_l1_norm_neg7 P).le.trans h.2⟩


theorem card_support_le_of_total_degree_le12 {n D : ℕ} (H : MvPolynomial (Fin n) ℤ) (hD : H.totalDegree ≤ D) :
    H.support.card ≤ (D + 1) ^ n := by
  classical
  let f : (Fin n →₀ ℕ) → Fin n → Fin (D + 1) := fun a i => ⟨min (a i) D, by omega⟩
  have hf : Set.InjOn f H.support := by
    intro a ha b hb hab
    have ha' i : a i ≤ D := ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree H i)).trans hD
    have hb' i : b i ≤ D := ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree H i)).trans hD
    ext i
    have := congrArg (fun u => (u i : ℕ)) hab
    simp only [f, min_eq_left (ha' i), min_eq_left (hb' i)] at this
    exact this
  calc H.support.card ≤ (Finset.univ : Finset (Fin n → Fin (D + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hf
    _ = (D + 1) ^ n := by simp

theorem coeff_l1_norm_le_of_degree_coeff_le {n D : ℕ} (H : MvPolynomial (Fin n) ℤ) (hIndexWeightEq : H.totalDegree ≤ D)
    (hcoeff : ∀ a, (H.coeff a).natAbs ≤ D) : coeffL1Norm11 H ≤ (D + 1) ^ (n + 1) := by
  calc coeffL1Norm11 H ≤ H.support.card • D := Finset.sum_le_card_nsmul _ _ _ fun a _ => hcoeff a
    _ ≤ (D + 1) ^ n * (D + 1) := by rw [smul_eq_mul]; exact Nat.mul_le_mul (card_support_le_of_total_degree_le12 H hIndexWeightEq) (by omega)
    _ = (D + 1) ^ (n + 1) := (pow_succ _ _).symm

theorem unit_weight_eq_const_weight {ι : Type} (β : ι → Unit) (m : ι →₀ ℕ) :
    Finsupp.weight (fun l => (Pi.single (β l) 1 : Unit → ℕ)) m = fun _ => Finsupp.weight 1 m := by
  funext u
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [Subsingleton.elim (β l) u]

theorem weighted_homogeneous_unit_iff_homogeneous {ι : Type} (β : ι → Unit) (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun l => (Pi.single (β l) 1 : Unit → ℕ)) k ↔ P.IsHomogeneous (k ()) := by
  constructor
  · intro h m hm
    have := congrFun ((unit_weight_eq_const_weight β m).symm.trans (h hm)) ()
    simpa using this
  · intro h m hm
    rw [unit_weight_eq_const_weight]
    funext u
    exact (h hm).trans (by rw [Subsingleton.elim u ()])

theorem add_two_sq_le_growth3 {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

theorem le_growth15 {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : x ≤ G x :=
  le_trans (by nlinarith) (add_two_sq_le_growth3 hG x)

theorem two_pow_le_growth2 {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : 2 ^ x ≤ G x :=
  (Nat.pow_le_pow_left (by omega) x).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x))

theorem growth_iterate_mono_index6 {G : ℕ → ℕ} (hG : Good G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => le_growth15 hG x) j _

theorem two_growth_terms_le_iterate_99 {G : ℕ → ℕ} (hG : Good G) (g d : ℕ) :
    2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ G^[99] (g + d) := by
  set b := g + d with hb
  set y := G (G b) with hy
  have h1 : 2 ^ g + d ≤ G b := by
    have h2g : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    calc 2 ^ g + d ≤ 2 ^ g * (d + 1) := by nlinarith
      _ ≤ 2 ^ g * 2 ^ d := Nat.mul_le_mul_left _ hd
      _ = 2 ^ b := by rw [hb, pow_add]
      _ ≤ G b := two_pow_le_growth2 hG b
  have h2 : 3 * g ≤ G b := le_trans (by nlinarith) (add_two_sq_le_growth3 hG b)
  have hy1 : G (2 ^ g + d) ≤ y := hG.1 h1
  have hy2 : G (3 * g) ≤ y := hG.1 h2
  have hyb : 2 * b + 2 ≤ y :=
    (le_trans (by nlinarith) (add_two_sq_le_growth3 hG b)).trans (le_growth15 hG (G b))
  have hdb : d ≤ b := by omega
  calc 2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ 2 * y + 2 * y * b := by gcongr
    _ = y * (2 * b + 2) := by ring
    _ ≤ y * y := Nat.mul_le_mul_left _ hyb
    _ ≤ G y := le_trans (by nlinarith) (add_two_sq_le_growth3 hG y)
    _ = G^[3] b := rfl
    _ ≤ G^[99] b := growth_iterate_mono_index6 hG (by norm_num) b

theorem growth_two_pow_and_pow_le_iterate_bounds {G : ℕ → ℕ} (hG : Good G) {g n : ℕ} (hn : n + 1 ≤ g) :
    G (2 ^ g) ≤ G^[99] g ∧ (G (2 ^ g) + 1) ^ (n + 1) ≤ 2 ^ G^[99] g := by
  set z := G (G g) with hz
  have hD : G (2 ^ g) ≤ z := hG.1 (two_pow_le_growth2 hG g)
  have hGLeZ : g ≤ z := (le_growth15 hG g).trans (le_growth15 hG (G g))
  have hz3 : z * z ≤ G^[99] g :=
    calc z * z ≤ G z := le_trans (by nlinarith) (add_two_sq_le_growth3 hG z)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := growth_iterate_mono_index6 hG (by norm_num) g
  refine ⟨hD.trans (le_trans (by nlinarith) hz3), ?_⟩
  calc (G (2 ^ g) + 1) ^ (n + 1) ≤ (2 ^ G (2 ^ g)) ^ g :=
        (Nat.pow_le_pow_left Nat.lt_two_pow_self _).trans
          (Nat.pow_le_pow_right (Nat.one_le_two_pow) hn)
    _ = 2 ^ (G (2 ^ g) * g) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ G^[99] g := Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul hD hGLeZ).trans hz3)

def eventual_base_mem {F : Type} [Field F] {n : ℕ} (w : Fin n → F) (s : Fin n) : Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

def auxiliary {n : ℕ} (j : Fin n) (t : Fin n) : Fin n ⊕ Unit := if t = j then .inr () else .inl t

theorem det_replace_column_eq_coord {F : Type} [Field F] {n : ℕ} (w : Fin n → F) (j : Fin n) :
    (Matrix.of fun s t => eventual_base_mem w s (auxiliary j t)).det = w j := by
  have : (Matrix.of fun s t => eventual_base_mem w s (auxiliary j t)) = (1 : Matrix (Fin n) (Fin n) F).updateCol j w := by
    ext s t
    by_cases ht : t = j
    · subst ht; simp [eventual_base_mem, auxiliary]
    · simp [eventual_base_mem, auxiliary, ht, Matrix.one_apply]
  rw [this, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem det_identity_columns_eq_one {F : Type} [Field F] {n : ℕ} (w : Fin n → F) :
    (Matrix.of fun s t => eventual_base_mem w s (.inl t)).det = 1 := by
  have : (Matrix.of fun s t => eventual_base_mem w s (.inl t)) = 1 := by
    ext s t; simp [eventual_base_mem, Matrix.one_apply]
  rw [this, Matrix.det_one]

end HomogeneousHypersurfaceHeightBound

open HomogeneousHypersurfaceHeightBound in
theorem homogeneous_bound_of_elimination : HomogeneousBoundOfElimination := by
  intro G G' hL hRatCase hIntCase g n N Φ hN hhom hBounded hHeightAux F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (hHeightAux (fun _ => 1) (by simp)) none)
  have hNLeG : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans hBounded.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have hPderivEval : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have hWeighted : HeightFunctions.Small2 β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (weighted_homogeneous_unit_iff_homogeneous β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (hBounded.1.trans hg2.le),
      fun α => (nat_abs_coeff_le_coeff_l1_norm4 _ α).trans ((coeff_l1_norm_rename_le5 e Φ).trans hBounded.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have hEvalZero : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have hJacobian : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (hPderivEval none).trans_ne hx0
  have hv1 : ∀ s t, eventual_base_mem w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have hRowSum : ∀ s (i : Unit), ∑ l, eventual_base_mem w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [eventual_base_mem, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [hPderivEval, hPderivEval, ← hc]
    simp only [w]
    field_simp
    ring
  rcases hIntCase (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => hWeighted) F x' (eventual_base_mem w)
    hEvalZero hJacobian hv1 hRowSum with ⟨H, hHMem6, ⟨⟨k, hk⟩, hIndexWeightEq, hcoeff⟩, hHProp2⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := growth_two_pow_and_pow_le_iterate_bounds hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), hHMem6, (weighted_homogeneous_unit_iff_homogeneous _ H k).1 hk,
      ⟨hIndexWeightEq.trans (h1.trans (hL.2 g)), ?_⟩, hHProp2⟩
    calc coeffL1Norm11 H ≤ (G (2 ^ g) + 1) ^ (n + 1) := coeff_l1_norm_le_of_degree_coeff_le H hIndexWeightEq hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    have hOneLeLogDisc : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨auxiliary j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => eventual_base_mem w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => eventual_base_mem w s (auxiliary j t)).det
        rw [hPderivEval, det_replace_column_eq_coord]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => eventual_base_mem w s (.inl t)).det
        rw [map_neg, hPderivEval, det_identity_columns_eq_one, ← hc, mul_one]
    have hCardLe : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ Bounded2 (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, bounded_pderiv_three_mul _ (bounded_rename22 e hBounded)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, bounded_neg2 (bounded_pderiv_three_mul _ (bounded_rename22 e hBounded))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := hHeightAux _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have hRat := hRatCase (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f hCardLe hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at hRat
    have hComp := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => eventual_base_mem w s (I.1 t)).det
    have hBlockLe : ∀ b, HeightFunctions.blockLogHeight β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have hSumInl : ∑ s : Fin n, HeightFunctions.blockLogHeight β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => hBlockLe _
        _ = n * logHeight x' := by simp
    have hSumUnit : ∑ b : Unit, HeightFunctions.blockLogHeight β x' b ≤ logHeight x' := by simpa using hBlockLe ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hScaledSum : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, HeightFunctions.blockLogHeight β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left hSumUnit hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have hLogCombine : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have hGBound := (two_growth_terms_le_iterate_99 hG g (finrank ℚ F)).trans (hL.2 (g + finrank ℚ F))
    have hCoeffBound : 2 * (G (2 ^ g + finrank ℚ F) : ℝ) + 2 * (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) ≤
        (G' (g + finrank ℚ F) : ℝ) := by exact_mod_cast hGBound
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    simp only [growthValue] at hP ⊢
    have hHeightBound : logHeight x' ≤ 2 * (G (2 ^ g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) := by
      linarith
    have hB : 0 ≤ (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) := by positivity
    nlinarith

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
