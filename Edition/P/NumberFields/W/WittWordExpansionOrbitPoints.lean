/- Reading edition
Expands Witt vectors modulo p^(m+1) as finite Teichmüller sums, shows word sums respect
congruence and generator actions, and builds equivariant limit points from approximating
level words.
-/

import P.NumberFields.W.WittFrameAuxiliaryEstimateAssembly

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace OrbitPointsOfWordEstimates
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem pow_p_dvd_val_sub_of_natCast_eq {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : ResidueClosureWittVectors p) ^ (m + 1) ∣ (x.val : ResidueClosureWittVectors p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (ResidueClosureWittVectors p)) e.symm.dvd
  simpa using d

theorem p_dvd_of_coeff_zero_eq_zero (z : ResidueClosureWittVectors p) (h : z.coeff 0 = 0) : (p : ResidueClosureWittVectors p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : ResidueClosureWittVectors p) ^ n * b, by ring⟩

theorem exists_pow_two_decay_bound (x : ResidueClosureWittVectors p) (n : ℕ) : ∃ L : List (ℕ × PrimeFieldClosure p),
    (p : ResidueClosureWittVectors p) ^ n ∣ x - (L.map fun d =>
        (p : ResidueClosureWittVectors p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := p_dvd_of_coeff_zero_eq_zero (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : ResidueClosureWittVectors p) ^ n * hy

theorem compatibleOrder_refl (v : WittCoordinates3 p) : v.CompatibleOrder (m + 1) v := fun l => by simp

theorem compatibleOrder_symm {v v' : WittCoordinates3 p} (h : v.CompatibleOrder (m + 1) v') : v'.CompatibleOrder (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem compatibleOrder_trans {v v' v'' : WittCoordinates3 p} (h : v.CompatibleOrder (m + 1) v') (h' : v'.CompatibleOrder (m + 1) v'') :
    v.CompatibleOrder (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem compatibleOrder_add {v v' w w' : WittCoordinates3 p} (h : v.CompatibleOrder (m + 1) v') (h' : w.CompatibleOrder (m + 1) w') :
    (v + w).CompatibleOrder (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem compatibleOrder_smul (c : ResidueClosureWittVectors p) {v v' : WittCoordinates3 p} (h : v.CompatibleOrder (m + 1) v') :
    (c • v).CompatibleOrder (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem liftLevelVector_apply (a : LevelVector p m) (l : ℕ) : liftLevelVector a l = ((a l).val : ResidueClosureWittVectors p) := rfl

theorem teichmullerWordSum_nil : teichmullerWordSum ([] : List (LevelVector p m × PrimeFieldClosure p)) = 0 := rfl

theorem teichmullerWordSum_cons (x : LevelVector p m × PrimeFieldClosure p) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    teichmullerWordSum (x :: u) = WittVector.teichmuller p x.2 • liftLevelVector x.1 + teichmullerWordSum u := by
  simp [teichmullerWordSum]

theorem teichmullerWordSum_append (u u' : List (LevelVector p m × PrimeFieldClosure p)) : teichmullerWordSum (u ++ u') =
    teichmullerWordSum u + teichmullerWordSum u' := by
  simp [teichmullerWordSum]

def basisPrimePowerWord2 (l : ℕ) (L : List (ℕ × PrimeFieldClosure p)) : List (LevelVector p m × PrimeFieldClosure p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • basisVector l, d.2)

theorem teichmuller_word_sum_basis_prime_power2 (l : ℕ) (L : List (ℕ × PrimeFieldClosure p)) :
    teichmullerWordSum (basisPrimePowerWord2 (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : ResidueClosureWittVectors p)).sum := by
  induction L with
  | nil => simp [basisPrimePowerWord2, teichmullerWordSum_nil]
  | cons d L ih =>
    rw [basisPrimePowerWord2, List.map_cons, teichmullerWordSum_cons, ← basisPrimePowerWord2, ih, List.map_cons, List.sum_cons,
        Finsupp.single_add]
    congr 1
    simp only [liftLevelVector, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem singleCoordinateWord_zero_at_zero {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × PrimeFieldClosure p)) :
    ∀ y ∈ basisPrimePowerWord2 (m := m) l L,
    y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem pow_p_dvd_digit_sum_sub (L : List (ℕ × PrimeFieldClosure p)) : (p : ResidueClosureWittVectors p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 *
        (((p : ZMod (p ^ (m + 1))) ^ d.1).val : ResidueClosureWittVectors p)).sum -
      (L.map fun d => (p : ResidueClosureWittVectors p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := pow_p_dvd_val_sub_of_natCast_eq (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1)
        (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : ResidueClosureWittVectors p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : ResidueClosureWittVectors p) -
        (p : ResidueClosureWittVectors p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : ResidueClosureWittVectors p) - (p :
            ResidueClosureWittVectors p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem exists_compatible_single_word (l : ℕ) (x : ResidueClosureWittVectors p) : ∃ L : List (ℕ × PrimeFieldClosure p),
    (teichmullerWordSum (basisPrimePowerWord2 (m := m) l L)).CompatibleOrder (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := exists_pow_two_decay_bound x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [teichmuller_word_sum_basis_prime_power2]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (pow_p_dvd_digit_sum_sub (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

theorem exists_generated_preimage (w : WittCoordinates3 p) (hw : w 0 = 0) : ∃ u : List (LevelVector p m × PrimeFieldClosure p),
    (∀ y ∈ u, y.1 0 = 0) ∧
    (teichmullerWordSum u).CompatibleOrder (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [teichmullerWordSum_nil]; exact compatibleOrder_refl _⟩) ?_
  intro l x f hl hx ih hw
  have hFZeroOrLZero : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have hLNeZero : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (hFZeroOrLZero.resolve_right hLNeZero)
  obtain ⟨L, hL⟩ := exists_compatible_single_word (m := m) l x
  refine ⟨basisPrimePowerWord2 l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact singleCoordinateWord_zero_at_zero hLNeZero L y h
    · exact hu y h
  · rw [teichmullerWordSum_append]
    exact compatibleOrder_add hL hc

theorem liftedGeneratorAction_add (g : LinearGroup p m) (v v' : WittCoordinates3 p) : liftedGeneratorAction g (v + v') =
    liftedGeneratorAction g v + liftedGeneratorAction g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem liftedGeneratorAction_smul (g : LinearGroup p m) (c : ResidueClosureWittVectors p) (v : WittCoordinates3 p) :
    liftedGeneratorAction g (c • v) =
    c • liftedGeneratorAction g v := by
  rw [liftedGeneratorAction, Finsupp.sum_smul_index' fun k => zero_smul (ResidueClosureWittVectors p)
      (liftLevelVector (g.1 (basisVector k))), liftedGeneratorAction,
      Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem liftedGeneratorAction_sub (g : LinearGroup p m) (v v' : WittCoordinates3 p) : liftedGeneratorAction g (v - v') =
    liftedGeneratorAction g v - liftedGeneratorAction g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem liftedGeneratorAction_apply (g : LinearGroup p m) (v : WittCoordinates3 p) (l : ℕ) :
    liftedGeneratorAction g v l = v.sum fun k x => x * liftLevelVector (g.1 (basisVector k)) l := by
  rw [liftedGeneratorAction, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem liftedGeneratorAction_congr (g : LinearGroup p m) {v v' : WittCoordinates3 p} (h : v.CompatibleOrder (m + 1) v') :
    (liftedGeneratorAction g v).CompatibleOrder (m + 1) (liftedGeneratorAction g v') := fun l => by
  rw [← Finsupp.sub_apply, ← liftedGeneratorAction_sub, liftedGeneratorAction_apply, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem liftedGeneratorAction_lift_congr (g : LinearGroup p m) (a : LevelVector p m) :
    (liftedGeneratorAction g (liftLevelVector a)).CompatibleOrder (m + 1) (liftLevelVector (g.1 a)) :=
  fun l => by
    have hs : (liftLevelVector a).support ⊆ a.support := Finsupp.support_mapRange
    rw [liftedGeneratorAction_apply, Finsupp.sum_of_support_subset _ hs _ fun k _ =>
        zero_mul (liftLevelVector (g.1 (basisVector k)) l), liftLevelVector_apply]
    simp only [liftLevelVector_apply]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (basisVector k) l).val : ℕ) : ZMod (p ^ (m + 1))) =
        g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := pow_p_dvd_val_sub_of_natCast_eq key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem liftedGeneratorAction_word_congr (g : LinearGroup p m) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    (liftedGeneratorAction g (teichmullerWordSum u)).CompatibleOrder (m + 1) (teichmullerWordSum (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [teichmullerWordSum_nil, List.map_nil, teichmullerWordSum_nil, liftedGeneratorAction, Finsupp.sum_zero_index]
    exact compatibleOrder_refl _
  | cons x u ih =>
    rw [teichmullerWordSum_cons, liftedGeneratorAction_add, liftedGeneratorAction_smul, List.map_cons, teichmullerWordSum_cons]
    exact compatibleOrder_add (compatibleOrder_smul _ (liftedGeneratorAction_lift_congr g x.1)) ih

omit [Fact p.Prime] in
theorem zero_coord_of_hyperplane_fixed {g : LinearGroup p m} (hH : modularAction g (hyp 1 0) = hyp 1 0) {v : LevelVector p m}
    (hWitness : v 0 = 0) : g.1 v 0 = 0 :=
  mem_hyp_one_iff.1 (hH.le (Submodule.mem_map_of_mem (mem_hyp_one_iff.2 hWitness)))

omit [Fact p.Prime] in
theorem map_eq_smul_basis_zero_add_map_erase {g : LinearGroup p m} (hg : g.1 (basisVector 0) = basisVector 0)
    (v : LevelVector p m) : g.1 v =
    v 0 • basisVector 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]

omit [Fact p.Prime] in
theorem mul_transvection_eq_transvection_mul {g : LinearGroup p m} (hg : g.1 (basisVector 0) = basisVector 0)
    (hH : modularAction g (hyp 1 0) = hyp 1 0) (u : LevelVector p m) :
    g * transvectionElem 0 u = transvectionElem 0 (g.1 u) * g := by
  have off : ∀ v : LevelVector p m, g.1 (v.erase 0) 0 = 0 :=
      fun v => zero_coord_of_hyperplane_fixed hH Finsupp.erase_same
  have zero : ∀ v : LevelVector p m, g.1 v 0 = v 0 := fun v => by
    rw [map_eq_smul_basis_zero_add_map_erase hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [map_eq_smul_basis_zero_add_map_erase hg u, Finsupp.erase_add,
        Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((transvectionElem 0 u).1 v) = (transvectionElem 0 (g.1 u)).1 (g.1 v)
  rw [transvectionElem_apply, transvectionElem_apply, map_add, map_smul, zero, erase]

section Action
variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {g : LinearGroup p m}

theorem action_mul_torusConjugate (hg : g.1 (basisVector 0) = basisVector 0) (hH : modularAction g (hyp 1 0) =
    hyp 1 0) (u : LevelVector p m) (D : ℕ)
    (t : PrimeFieldClosure p) :
    X.a g * X.indicatorWeight 0 u D t = X.indicatorWeight 0 (g.1 u) D t * X.a g := by
  have fix : X.actGrading g (X.coordGrading 0) = X.coordGrading 0 := by
    rw [← X.base_grading_zero, X.limitSmul_baseGrading hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (PrimeFieldClosure p)ˣ, X.a g * unitAction2 ((X.coordGrading 0).tor p D s) =
      unitAction2 ((X.coordGrading 0).tor p D s) * X.a g :=
    fun s => by rw [X.action_mul_torus, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.torusConjugate_zero, X.torusConjugate_zero, mul_one, one_mul]
  · simp only [TorusOrbits.indicatorWeight, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (transvectionElem 0 u)), ← map_mul,
        mul_transvection_eq_transvection_mul hg hH,
      map_mul, mul_assoc, comm]

theorem action_mul_levelProduct (hg : g.1 (basisVector 0) = basisVector 0) (hH : modularAction g (hyp 1 0) =
    hyp 1 0) (u : List (LevelVector p m × PrimeFieldClosure p))
    (D : ℕ) :
    X.a g * X.levelProduct D u = X.levelProduct D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [TorusOrbits.levelProduct]
  | cons x u ih =>
    simp only [TorusOrbits.levelProduct, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, action_mul_torusConjugate X hg hH, mul_assoc, ih, mul_assoc]

theorem action_smul_tensorPow (hg : g.1 (basisVector 0) = basisVector 0) (hH : modularAction g (hyp 1 0) =
    hyp 1 0) (u : List (LevelVector p m × PrimeFieldClosure p))
    (D : ℕ) :
    X.a g • X.scale2 D u = X.scale2 D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [TorusOrbits.scale2, TorusOrbits.scale2, ← mul_smul, action_mul_levelProduct X hg hH, mul_smul,
      X.action_smul_zeta g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [modularAction, Submodule.map_span, Set.image_singleton]
  simp [hg]

end Action

def scaleWordCoordinate (a : ℕ) (t : PrimeFieldClosure p) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    List (LevelVector p m × PrimeFieldClosure p) :=
  u.flatMap fun x => [(x.1 - x.1 a • basisVector a, x.2), (x.1 a • basisVector a, t * x.2)]

theorem scaleWordCoordinate_zero_at_zero {a : ℕ} (ha : a ≠ 0) (t : PrimeFieldClosure p) {u : List (LevelVector p m × PrimeFieldClosure p)}
    (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ scaleWordCoordinate a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]

theorem wordSum_scaleWordCoordinate_apply (a : ℕ) (t : PrimeFieldClosure p) (u : List (LevelVector p m × PrimeFieldClosure p)) (l : ℕ) :
    teichmullerWordSum (scaleWordCoordinate a t u) l = if l =
        a then WittVector.teichmuller p t * teichmullerWordSum u l else teichmullerWordSum u l := by
  induction u with
  | nil => simp [scaleWordCoordinate, teichmullerWordSum_nil]
  | cons x u ih =>
    rw [scaleWordCoordinate, List.flatMap_cons, ← scaleWordCoordinate, teichmullerWordSum_append,
        teichmullerWordSum_cons, teichmullerWordSum_cons,
        teichmullerWordSum_nil,
      teichmullerWordSum_cons]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, liftLevelVector_apply, ih, map_mul,
        add_zero]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]

theorem scaleWordCoordinate_congr_update {a : ℕ} (t : PrimeFieldClosure p) {u :
    List (LevelVector p m × PrimeFieldClosure p)} {w : WittCoordinates3 p}
    (h : (teichmullerWordSum u).CompatibleOrder (m + 1) w) :
    (teichmullerWordSum (scaleWordCoordinate a t u)).CompatibleOrder (m + 1) (w.update a (WittVector.teichmuller p t * w a)) :=
        fun l => by
  rw [wordSum_scaleWordCoordinate_apply, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l

def inverseFrobeniusIndexedWord (u : List (LevelVector p m × PrimeFieldClosure p)) : IndexedLevelList p m ℕ :=
  u.map fun x => (x.1, fun i => inverseIterateFrobenius i x.2)

def coordinateGroupRingSum (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) : MulGroupRing (ℕ → PrimeFieldClosure p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • monoElt fun i => inverseIterateFrobenius i x.2).sum

def erasedFrobeniusCoeffChains (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) : CoeffChains p m ℕ :=
  toFinsupp2 (u.map fun x => (x.1 - x.1 a • basisVector a, fun i => inverseIterateFrobenius i x.2))

theorem val_zsmul_eq_smul (c : ZMod (p ^ (m + 1))) (v : LevelVector p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem indexed_word_coordinate_decomp (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    toFinsupp2 (inverseFrobeniusIndexedWord u) = scaleChain (coordinateGroupRingSum a u) (basisVector a) +
        erasedFrobeniusCoeffChains a u := by
  induction u with
  | nil => simp [inverseFrobeniusIndexedWord, coordinateGroupRingSum, erasedFrobeniusCoeffChains, toFinsupp2, scaleChain_zero]
  | cons x u ih =>
    simp only [inverseFrobeniusIndexedWord, coordinateGroupRingSum, erasedFrobeniusCoeffChains, List.map_cons,
        List.sum_cons, toFinsupp_cons] at ih ⊢
    rw [ih, scaleChain_add, scaleChain_single, val_zsmul_eq_smul]
    have e : (Finsupp.single (fun i => inverseIterateFrobenius i x.2) x.1 : CoeffChains p m ℕ) =
        Finsupp.single (fun i => inverseIterateFrobenius i x.2) (x.1 a • basisVector a) +
          Finsupp.single (fun i => inverseIterateFrobenius i x.2) (x.1 - x.1 a • basisVector a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel

theorem remainder_chain_coord_eq_zero (a : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) (s : ℕ → PrimeFieldClosure p) :
    erasedFrobeniusCoeffChains a u s a = 0 := by
  classical
  induction u with
  | nil => simp [erasedFrobeniusCoeffChains, toFinsupp2]
  | cons x u ih =>
    simp only [erasedFrobeniusCoeffChains, List.map_cons, toFinsupp_cons] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp

theorem inverseIterateFrobenius_mul (D : ℕ) (t s : PrimeFieldClosure p) : inverseIterateFrobenius D (t * s) =
    inverseIterateFrobenius D t * inverseIterateFrobenius D s :=
  map_mul _ t s

theorem monoElt_mul_zsmul_monoElt (r s : ℕ → PrimeFieldClosure p) (z : ℤ) : monoElt r * (z • monoElt s) = z • monoElt (r * s) := by
  rw [mul_smul_comm, monoElt, monoElt, monoElt, MonoidAlgebra.single_mul_single, one_mul]

theorem scaled_word_coordinate_decomp (a : ℕ) (t : (PrimeFieldClosure p)ˣ) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    toFinsupp2 (inverseFrobeniusIndexedWord (scaleWordCoordinate a (t : PrimeFieldClosure p) u)) =
      scaleChain ((monoElt fun i => ((inverseFrobeniusUnit i t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p)) *
          coordinateGroupRingSum a u)
               (basisVector a) + erasedFrobeniusCoeffChains a u := by
  induction u with
  | nil => simp [inverseFrobeniusIndexedWord, scaleWordCoordinate, coordinateGroupRingSum, erasedFrobeniusCoeffChains,
      toFinsupp2, scaleChain_zero]
  | cons x u ih =>
    have e : (fun i => inverseIterateFrobenius i ((t : PrimeFieldClosure p) * x.2)) =
        (fun i => ((inverseFrobeniusUnit i t : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p)) * fun i => inverseIterateFrobenius i x.2 :=
      funext fun i => inverseIterateFrobenius_mul i _ _
    simp only [inverseFrobeniusIndexedWord, scaleWordCoordinate, coordinateGroupRingSum, erasedFrobeniusCoeffChains,
        List.flatMap_cons, List.map_append,
        List.map_cons,
      List.map_nil, List.sum_cons, toFinsupp_append, toFinsupp_cons] at ih ⊢
    rw [ih, mul_add, scaleChain_add, monoElt_mul_zsmul_monoElt, scaleChain_single, val_zsmul_eq_smul, ← e,
        show toFinsupp2 ([] : IndexedLevelList p m ℕ) =
        0 from rfl]
    abel

section Points
variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

def wordOrbitSequence (u : List (LevelVector p m × PrimeFieldClosure p)) (D : ℕ) : Ω.F := X.scale2 D (inverseFrobeniusWord D u)

def IsWordOrbitLimit (w : WittCoordinates3 p) (y : Ω.F) : Prop :=
  ∃ u : List (LevelVector p m × PrimeFieldClosure p), (∀ x ∈ u, x.1 0 = 0) ∧
  (teichmullerWordSum u).CompatibleOrder (m + 1) w ∧ HasGeometricApproximation p (wordOrbitSequence X u) y

def orbitPoint4 (w : WittCoordinates3 p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (IsWordOrbitLimit X w)

omit [Fact p.Prime] in
theorem geometric_approx_of_eventually_close {L : Type} [CompleteValuedLattice L] {x x' : ℕ → Filtration2 L} {y : Filtration2 L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, ControlledApprox (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : HasGeometricApproximation p x' y) :
        HasGeometricApproximation p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩

theorem word_geometric_approx_orbitPoint (lim : FiltrationApproximationLaws) (hcg : WordCongruenceApproximation X)
    (hca : WordCauchyEstimate X)
    (u : List (LevelVector p m × PrimeFieldClosure p)) (w : WittCoordinates3 p) (hu : ∀ x ∈ u, x.1 0 = 0)
    (hw : (teichmullerWordSum u).CompatibleOrder (m + 1) w) :
    HasGeometricApproximation p (wordOrbitSequence X u) (orbitPoint4 X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (wordOrbitSequence X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := IsWordOrbitLimit X w) ⟨y, u, hu, hw, hy⟩
  exact geometric_approx_of_eventually_close (hcg u u' hu hu' (compatibleOrder_trans hw (compatibleOrder_symm hw'))) hl

theorem action_smul_orbitPoint (lim : FiltrationApproximationLaws) (hcg : WordCongruenceApproximation X) (hca :
    WordCauchyEstimate X) (g : LinearGroup p m)
    (w : WittCoordinates3 p)
    (hw : w 0 = 0) (hg : g.1 (basisVector 0) = basisVector 0) (hH : modularAction g (hyp 1 0) = hyp 1 0) :
    X.a g • orbitPoint4 X w = orbitPoint4 X (liftedGeneratorAction g w) := by
  obtain ⟨u, hu, hc⟩ := exists_generated_preimage (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact zero_coord_of_hyperplane_fixed hH (hu y hy)
  have maskedPushforward : HasGeometricApproximation p (wordOrbitSequence X (u.map fun x => (g.1 x.1, x.2)))
      (X.a g • orbitPoint4 X w) := by
    obtain ⟨c, hc'⟩ := word_geometric_approx_orbitPoint X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : wordOrbitSequence X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • wordOrbitSequence X u D := by
      rw [wordOrbitSequence, wordOrbitSequence, action_smul_tensorPow X hg hH]
      simp [inverseFrobeniusWord, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ maskedPushforward (word_geometric_approx_orbitPoint X lim hcg hca _ _ hu'
    (compatibleOrder_trans (compatibleOrder_symm (liftedGeneratorAction_word_congr g u)) (liftedGeneratorAction_congr g hc)))

theorem torus_word_scale_approx {a : ℕ} (ha : a ≠ 0) (t : (PrimeFieldClosure p)ˣ) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, ControlledApprox (unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) •
        wordOrbitSequence X u D)
      (wordOrbitSequence X (scaleWordCoordinate a (t : PrimeFieldClosure p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.stable_projectiveNumerator (inverseFrobeniusIndexedWord u)).smul fun D i =>
      unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit i t))
  rw [indexed_word_coordinate_decomp a u] at s₁
  have s₂ := X.stable_torus_scale ha (coordinateGroupRingSum a u) (remainder_chain_coord_eq_zero a u) fun i => inverseFrobeniusUnit i t
  have s₃ := X.stable_projectiveNumerator (inverseFrobeniusIndexedWord (scaleWordCoordinate a (t : PrimeFieldClosure p) u))
  rw [scaled_word_coordinate_decomp a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (LevelVector p m × PrimeFieldClosure p), ∀ D, X.orbitPoint (inverseFrobeniusIndexedWord v) D D =
      wordOrbitSequence X v D :=
      fun v D => by
    simp [TorusOrbits.orbitPoint, IndexedLevelList.at, inverseFrobeniusIndexedWord, wordOrbitSequence,
        inverseFrobeniusWord, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h

theorem torus_orbitPoint_geometric_approx (lim : FiltrationApproximationLaws) (hcg : WordCongruenceApproximation X)
    (hca : WordCauchyEstimate X) {a : ℕ}
    (t : (PrimeFieldClosure p)ˣ)
    (w : WittCoordinates3 p) (ha : a ≠ 0) (hw : w 0 = 0) :
    HasGeometricApproximation p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • orbitPoint4 X w)
      (orbitPoint4 X (w.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := exists_generated_preimage (m := m) w hw
  obtain ⟨c₁, h₁⟩ := word_geometric_approx_orbitPoint X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := torus_word_scale_approx X ha t u
  obtain ⟨c₃, h₃⟩ := word_geometric_approx_orbitPoint X lim hcg hca _ _ (scaleWordCoordinate_zero_at_zero ha _ hu)
      (scaleWordCoordinate_congr_update (t : PrimeFieldClosure p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h

end Points

end OrbitPointsOfWordEstimates

open OrbitPointsOfWordEstimates in
theorem orbit_points_of_word_estimates : OrbitPointsOfWordEstimates := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := orbitPoint4 X
           word := fun u w hu hw => word_geometric_approx_orbitPoint X lim hcg hca u w hu hw
           move := fun g w hw hg hH => action_smul_orbitPoint X lim hcg hca g w hw hg hH
           torusElement := fun a t w ha hw => torus_orbitPoint_geometric_approx X lim hcg hca t w ha hw }⟩

end ArithmeticCore.NumberFields
