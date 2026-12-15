/- Reading edition
Constructs degree-preserving unimodular substitutions and their lattice inverses to
transfer sparsity estimates from slope sectors to finite unions of transformed sectors.
-/

import P.Arithmetic.A.AngularSectorPackingFramework

noncomputable section
namespace ArithmeticCore.Deduction2.SectorPacking2
open MvPolynomial ArithmeticCore.Deduction2.BinaryValues2 ArithmeticCore.Deduction2.sourceSectorPacking

namespace UnimodularSparsity

def linearSubstitutionImages {K : Type*} [CommRing K] (a b c d : K) : Fin 2 → MvPolynomial (Fin 2) K :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1]

@[simp] theorem eval_linear_pair_first {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (linearSubstitutionImages a b c d 0) = a * x 0 + b * x 1 := by
  simp [linearSubstitutionImages]

@[simp] theorem eval_linear_pair_second {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (linearSubstitutionImages a b c d 1) = c * x 0 + d * x 1 := by
  simp [linearSubstitutionImages]

theorem eval_aeval_eq_eval_comp3 {K : Type*} [CommRing K] (x : Fin 2 → K) (T : Fin 2 → MvPolynomial (Fin 2) K)
    (p : MvPolynomial (Fin 2) K) : eval x (aeval T p) = eval (fun i => eval x (T i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add (aeval T), map_add (eval x), hp, hq, map_add]
  | mul_X p i hp => rw [map_mul (aeval T), map_mul (eval x), hp, aeval_X, map_mul, eval_X]

theorem linear_aeval_comp_eq_id {K : Type*} [CommRing K] [IsDomain K] [Infinite K] (a b c d a' b' c' d' : K)
    (h : ∀ x y : K, a * (a' * x + b' * y) + b * (c' * x + d' * y) = x ∧
      c * (a' * x + b' * y) + d * (c' * x + d' * y) = y) :
    (aeval (linearSubstitutionImages a' b' c' d')).comp (aeval (linearSubstitutionImages a b c d)) =
        AlgHom.id K (MvPolynomial (Fin 2) K) := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    refine MvPolynomial.funext fun x => ?_ <;>
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, eval_aeval_eq_eval_comp3, eval_linear_pair_first,
      eval_linear_pair_second, eval_X]
  · exact (h (x 0) (x 1)).1
  · exact (h (x 0) (x 1)).2

theorem total_degree_const_mul_var_le_one {K : Type*} [CommRing K] [Nontrivial K] (a : K) (j : Fin 2) :
    (C a * X j : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

theorem linear_pair_total_degree_le_one {K : Type*} [CommRing K] [Nontrivial K] (a b c d : K) (i : Fin 2) :
    (linearSubstitutionImages a b c d i).totalDegree ≤ 1 := by
  fin_cases i <;>
    exact (totalDegree_add _ _).trans (max_le (total_degree_const_mul_var_le_one _ _) (total_degree_const_mul_var_le_one _ _))

theorem total_degree_aeval_le_of_degree_le_one8 {K : Type*} [CommRing K] [Nontrivial K]
    (T : Fin 2 → MvPolynomial (Fin 2) K) (hT : ∀ i, (T i).totalDegree ≤ 1)
    (f : MvPolynomial (Fin 2) K) : (aeval T f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hT i))

theorem det_mul_det_eq_one (p : UnimodularSectorPiece) : (p.a * p.d - p.b * p.c) * (p.a * p.d - p.b * p.c) = 1 := by
  rcases p.det with h | h <;> rw [h] <;> norm_num

theorem cast_det_mul_det_eq_one {R : Type*} [CommRing R] (p : UnimodularSectorPiece) :
    ((p.a : R) * p.d - p.b * p.c) * ((p.a : R) * p.d - p.b * p.c) = 1 := by
  have h := congrArg (Int.cast : ℤ → R) (det_mul_det_eq_one p)
  push_cast at h
  exact h

def inverseLatticeMap (p : UnimodularSectorPiece) (w : ℤ × ℤ) : ℤ × ℤ :=
  ((p.a * p.d - p.b * p.c) * (p.d * w.1 - p.b * w.2), (p.a * p.d - p.b * p.c) * (p.a * w.2 - p.c * w.1))

theorem forward_inverse_lattice_map (p : UnimodularSectorPiece) (w : ℤ × ℤ) :
    p.a * (inverseLatticeMap p w).1 + p.b * (inverseLatticeMap p w).2 = w.1 ∧ p.c * (inverseLatticeMap p w).1 +
        p.d * (inverseLatticeMap p w).2 = w.2 :=
  ⟨by simp only [inverseLatticeMap]; linear_combination w.1 * det_mul_det_eq_one p,
    by simp only [inverseLatticeMap]; linear_combination w.2 * det_mul_det_eq_one p⟩

theorem inverse_lattice_map_injective (p : UnimodularSectorPiece) : Function.Injective (inverseLatticeMap p) := fun w w' h => by
  have h1 := forward_inverse_lattice_map p w
  have h2 := forward_inverse_lattice_map p w'
  rw [h] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

theorem inverse_lattice_map_mem_piece {p : UnimodularSectorPiece} {w : ℤ × ℤ} (hw : ((w.1 : ℚ), (w.2 : ℚ)) ∈ slopeSector p.α) :
    (((inverseLatticeMap p w).1 : ℚ), ((inverseLatticeMap p w).2 : ℚ)) ∈ p.set := by
  have h := forward_inverse_lattice_map p w
  have e1 : (p.a : ℚ) * ((inverseLatticeMap p w).1 : ℚ) + p.b * ((inverseLatticeMap p w).2 : ℚ) = w.1 := by exact_mod_cast h.1
  have e2 : (p.c : ℚ) * ((inverseLatticeMap p w).1 : ℚ) + p.d * ((inverseLatticeMap p w).2 : ℚ) = w.2 := by exact_mod_cast h.2
  show ((p.a : ℚ) * _ + p.b * _, (p.c : ℚ) * _ + p.d * _) ∈ slopeSector p.α
  rw [e1, e2]
  exact hw

def forwardLinearPair (p : UnimodularSectorPiece) : Fin 2 → BinaryPolynomial2 := linearSubstitutionImages (p.a : ℚ) p.b p.c p.d

def inverseLinearPair (p : UnimodularSectorPiece) : Fin 2 → BinaryPolynomial2 :=
  linearSubstitutionImages (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b))
    (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a)

theorem inverse_aeval_comp_forward (p : UnimodularSectorPiece) : (aeval (inverseLinearPair p)).comp (aeval
    (forwardLinearPair p)) = AlgHom.id ℚ BinaryPolynomial2 :=
  linear_aeval_comp_eq_id _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * cast_det_mul_det_eq_one (R := ℚ) p,
      by linear_combination y * cast_det_mul_det_eq_one (R := ℚ) p⟩

theorem forward_aeval_comp_inverse (p : UnimodularSectorPiece) : (aeval (forwardLinearPair p)).comp (aeval
    (inverseLinearPair p)) = AlgHom.id ℚ BinaryPolynomial2 :=
  linear_aeval_comp_eq_id _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * cast_det_mul_det_eq_one (R := ℚ) p,
      by linear_combination y * cast_det_mul_det_eq_one (R := ℚ) p⟩

def subst (p : UnimodularSectorPiece) : BinaryPolynomial2 ≃ₐ[ℚ] BinaryPolynomial2 :=
  AlgEquiv.ofAlgHom (aeval (inverseLinearPair p)) (aeval (forwardLinearPair p)) (inverse_aeval_comp_forward p)
      (forward_aeval_comp_inverse p)

theorem subst_point_formula (p : UnimodularSectorPiece) (z : ℚ × ℚ) : automorphismPointMap (subst p) z =
    ((((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) * z.1 + (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b)) * z.2,
      (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) * z.1 + (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a) * z.2) := by
  simp only [automorphismPointMap, subst, AlgEquiv.ofAlgHom_apply, aeval_X, ev, inverseLinearPair,
      eval_linear_pair_first, eval_linear_pair_second]
  simp

theorem subst_point_int_cast (p : UnimodularSectorPiece) (w : ℤ × ℤ) :
    automorphismPointMap (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = (((inverseLatticeMap p w).1 : ℚ), ((inverseLatticeMap p w).2 : ℚ)) := by
  rw [subst_point_formula]
  refine Prod.ext ?_ ?_ <;> simp only [inverseLatticeMap] <;> push_cast <;> ring

theorem subst_total_degree (p : UnimodularSectorPiece) (f : BinaryPolynomial2) : (subst p f).totalDegree = f.totalDegree := by
  refine le_antisymm (total_degree_aeval_le_of_degree_le_one8 _ (linear_pair_total_degree_le_one _ _ _ _) f) ?_
  have h : aeval (forwardLinearPair p) (subst p f) = f := AlgHom.congr_fun (forward_aeval_comp_inverse p) f
  calc f.totalDegree = (aeval (forwardLinearPair p) (subst p f)).totalDegree := by rw [h]
    _ ≤ (subst p f).totalDegree := total_degree_aeval_le_of_degree_le_one8 _
        (linear_pair_total_degree_le_one                     _ _ _ _) _

theorem subst_point_zero (p : UnimodularSectorPiece) : automorphismPointMap (subst p) 0 = 0 := by
  rw [subst_point_formula]
  simp

theorem subst_point_surjective_on_lattice (p : UnimodularSectorPiece) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, automorphismPointMap (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2), ?_⟩
  rw [subst_point_formula]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination (z.1 : ℚ) * cast_det_mul_det_eq_one (R := ℚ) p
  · linear_combination (z.2 : ℚ) * cast_det_mul_det_eq_one (R := ℚ) p

theorem piece_subset_subst_sector_image (p : UnimodularSectorPiece) : p.set ⊆ automorphismPointMap (subst p) '' slopeSector p.α := by
  intro z hz
  refine ⟨((p.a : ℚ) * z.1 + p.b * z.2, (p.c : ℚ) * z.1 + p.d * z.2), hz, ?_⟩
  rw [subst_point_formula]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination z.1 * cast_det_mul_det_eq_one (R := ℚ) p
  · linear_combination z.2 * cast_det_mul_det_eq_one (R := ℚ) p

theorem slope_sector_mono {q α : ℝ} (hq : 0 < q) (hqAux15 : q ≤ α) : slopeSector q ⊆ slopeSector α := by
  rintro z ⟨h0, h1⟩
  have hAtZero : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right hqAux15 hx)⟩

theorem power_saving_on_rational_subsector (hR : RationalSectorDichotomy) (hC : LineFamilyNotInjective) {g : BinaryPolynomial2} {α : ℝ}
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ slopeSector α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ slopeSector α → 0 ≤ val g z) (hnt : ¬ IsCompositeOrQuadraticNorm g)
    (hd : 3 ≤ g.totalDegree) {q : ℚ} (hq : 0 < q) (hqAux15 : (q : ℝ) ≤ α) : HasPowerSavingCount g (slopeSector q) := by
  have hsub := slope_sector_mono (by exact_mod_cast hq) hqAux15
  rcases hR g q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC g _ h (hinj.mono fun z hz => hsub hz)).elim
  · exact absurd h hnt
  · exact absurd ⟨1, 0, one_pos, fun z hz _ _ => hnn z (hsub hz)⟩ hb

theorem sparse_on_slope_sector (hL : PowerSavingClosure) (hR : RationalSectorDichotomy) (hY : IrrationalSlopeDichotomy)
    (hC : LineFamilyNotInjective)
    {g : BinaryPolynomial2} {α : ℝ} (hα : 0 < α)
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ slopeSector α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ slopeSector α → 0 ≤ val g z) (hnt : ¬ IsCompositeOrQuadraticNorm g)
    (hd : 3 ≤ g.totalDegree) : HasPowerSavingCount g (slopeSector α) := by
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ := (hY g α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right hnt
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, hqLower, hTwoLe7⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans hqLower
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right hqLower hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL g).1 _ _ ?_ ((hL g).2.1 _ _
      (power_saving_on_rational_subsector hR hC hinj hnn hnt hd (by exact_mod_cast hq) hTwoLe7.le)
      ((hL g).2.1 _ _ hs ((hL g).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have hAtZero : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
    by_cases hz : (z.2 : ℝ) ≤ c
    · refine Or.inr (Or.inr ?_)
      show |z.2| ≤ A
      rw [abs_of_nonneg h0]
      exact_mod_cast hz.trans hA.le
    by_cases hz' : (z.2 : ℝ) ≤ q * z.1
    · exact Or.inl ⟨h0, hz'⟩
    rw [not_le] at hz hz'
    refine Or.inr (Or.inl ⟨?_, hz⟩)
    simp only [Rat.cast_one, Real.rpow_one]
    have e1 : α⁻¹ * z.2 ≤ z.1 := by rwa [inv_mul_le_iff₀ hα]
    have e2 : (q : ℝ) * (z.1 - (α⁻¹ + κ) * z.2) < 0 := by nlinarith
    have e3 : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact power_saving_on_rational_subsector hR hC hinj hnn hnt hd (by exact_mod_cast hα) le_rfl

theorem sparse_on_unimodular_piece (hL : PowerSavingClosure) (hTRpow : CoordinateChangeTransport) (hR :
    RationalSectorDichotomy) (hY : IrrationalSlopeDichotomy)
    (hC : LineFamilyNotInjective) {f : BinaryPolynomial2} {S : Set (ℚ × ℚ)} (hnt : ¬ IsCompositeOrQuadraticNorm f)
    (hinj : Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z) (hd : 3 ≤ f.totalDegree)
    (p : UnimodularSectorPiece) (hp : p.set ⊆ S) : HasPowerSavingCount f p.set := by
  obtain ⟨hRealization, -, -, hThin, -, -, homogeneous_eq_span_variable_pow⟩ := hTRpow (subst p) f (slopeSector p.α) (subst_point_zero p)
  have hVal2 : ∀ w : ℤ × ℤ, val (subst p f) w = val f (inverseLatticeMap p w) := fun w => by
    show ev (subst p f) _ = ev f _
    rw [hRealization, subst_point_int_cast]
  refine (hL f).1 _ _ (piece_subset_subst_sector_image p) (homogeneous_eq_span_variable_pow (subst_point_surjective_on_lattice p)
    (sparse_on_slope_sector hL hR hY hC p.pos ?_ ?_ (fun h => hnt (hThin h)) (by rw [subst_total_degree]; exact hd)))
  · intro w hw w' hw' h
    rw [hVal2, hVal2] at h
    exact inverse_lattice_map_injective p (hinj (hp (inverse_lattice_map_mem_piece hw)) (hp (inverse_lattice_map_mem_piece hw')) h)
  · intro w hw
    rw [hVal2]
    exact hnn _ (hp (inverse_lattice_map_mem_piece hw))

end UnimodularSparsity

open UnimodularSparsity in
theorem packing_sparsity_on_sector_union : SectorUnionSparsityReduction := by
  intro hL hTRpow hR hY hC hT hF f S hS hP hd
  obtain ⟨P, -, hPIn⟩ := hS
  have hnt : ¬ IsCompositeOrQuadraticNorm f := fun ht => by
    obtain ⟨n, hn⟩ := hF f (hT f ht)
    obtain ⟨z, -, hz⟩ := hP.surjOn ⟨n, rfl⟩
    exact hn ⟨z, hz⟩
  have hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z := fun z hz => by
    obtain ⟨n, hn⟩ := hP.mapsTo hz
    rw [← hn]
    exact Nat.cast_nonneg n
  have hU : ∀ Q : List UnimodularSectorPiece, (∀ p ∈ Q, p.set ⊆ S) → HasPowerSavingCount f {z | ∃ p ∈ Q, z ∈ p.set} := by
    intro Q
    induction Q with
    | nil => exact fun _ => (hL f).1 _ _ (fun z hz => by simp at hz) ((hL f).2.2 0).1
    | cons p Q ih =>
      intro hQ
      refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (sparse_on_unimodular_piece hL hTRpow hR hY hC hnt hP.injOn hnn hd p
        (hQ p List.mem_cons_self)) (ih fun q hq => hQ q (List.mem_cons_of_mem _ hq)))
      rintro z ⟨q, hq, hz⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl hz
      · exact Or.inr ⟨q, hq, hz⟩
  exact (hL f).1 _ _ (fun z hz => (hPIn z).1 hz) (hU P fun p hp z hz => (hPIn z).2 ⟨p, hp, hz⟩)

end ArithmeticCore.Deduction2.SectorPacking2
