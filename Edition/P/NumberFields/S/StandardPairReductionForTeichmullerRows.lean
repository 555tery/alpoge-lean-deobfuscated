/- Reading edition
Reduces level compatibility for arbitrary two-coordinate Teichmüller rows to a standard
pair by selecting two columns and lifting the first coordinate with additional digits.
-/

import P.NumberFields.T.TwoCoordinateLevelCompatibility

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace TwoCoordinateRowReduction

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def pairSelectionMatrix2 {A : Type} [DecidableEq A] (a b : A) : Matrix Bool A ℤ :=
  Matrix.of fun β k => if k = (bif β then b else a) then 1 else 0

omit [Fact p.Prime] [NeZero p] in
theorem pair_selection_eq_shearedPair_zero {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (Z : A → SampleDomain → ZMod (p ^ n))
    (a b : A) :
    (fun β ω => ∑ k, ((pairSelectionMatrix2 a b β k : ℤ) : ZMod (p ^ n)) * Z k ω) =
        shearedPair (Z a) (Z b) 0 := by
  funext β ω
  cases β <;> simp [pairSelectionMatrix2, shearedPair]

omit [NeZero p] in
theorem residueBasisMatrix_mul_selection {A : Type} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b)
    (y : ResidueClosureWittVectors p)
    (w : Matrix Unit A (ResidueClosureWittVectors p)) (ha : w () a = 1) (hb : w () b = y)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) :
    pairRow y * (pairSelectionMatrix2 a b).map (Int.cast : ℤ → ResidueClosureWittVectors p) = w := by
  ext u k
  obtain rfl : u = () := rfl
  by_cases hka : k = a
  · subst hka
    simp [Matrix.mul_apply, pairRow, pairSelectionMatrix2, hab, ha]
  · by_cases hKindsBound : k = b
    · subst hKindsBound
      simp [Matrix.mul_apply, pairRow, pairSelectionMatrix2, hka, hb]
    · simp [Matrix.mul_apply, pairRow, pairSelectionMatrix2, hka, hKindsBound, h0 k hka hKindsBound]

omit [NeZero p] in
theorem is_frame_pair_row6 (y : ResidueClosureWittVectors p) : IsFrame2 (pairRow y) := by
  refine linearIndependent_unique_iff.2 fun h0 => ?_
  simpa [pairRow] using congrFun h0 false

omit [Fact p.Prime] in
theorem nondegenerate_selected_pair {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) : Uniform2 fun ω β =>
             shearedPair (Z a) (Z b) 0 β ω := by
  have h := hDataZ.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun β : Bool =>
    Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (bif β then b else a)) fun c =>
      ⟨fun k => if k = b then c true else if k = a then c false else 0, by
        funext β
        cases β <;> simp [hab]⟩)
  convert h using 1
  funext ω β
  cases β <;> simp [shearedPair]

def joinDigits (o m : ℕ) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) : ZMod (p ^ (m + 1)) :=
  ((x.val + p ^ (o + 1) * v.val : ℕ) : ZMod (p ^ (m + 1)))

omit [Fact p.Prime] in
theorem joinDigits_sum_lt_modulus {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    x.val + p ^ (o + 1) * v.val < p ^ (m + 1) := by
  have hx := ZMod.val_lt x
  have hValLt : v.val + 1 ≤ p ^ (m - o) := ZMod.val_lt v
  calc x.val + p ^ (o + 1) * v.val < p ^ (o + 1) * (v.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ (o + 1) * p ^ (m - o) := Nat.mul_le_mul_left _ hValLt
    _ = p ^ (m + 1) := by rw [← pow_add]; congr 1; omega

omit [Fact p.Prime] in
theorem joinDigits_val {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    (joinDigits o m x v).val = x.val + p ^ (o + 1) * v.val := by
  rw [joinDigits, ZMod.val_natCast, Nat.mod_eq_of_lt (joinDigits_sum_lt_modulus h x v)]

theorem joinDigits_bijective {o m : ℕ} (h : o ≤ m) :
    Function.Bijective fun outsidePoint : ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o)) =>
        joinDigits o m outsidePoint.1 outsidePoint.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, ?_⟩
  · have e' := congrArg ZMod.val e
    simp only [joinDigits_val h] at e'
    have pos : 0 < p ^ (o + 1) := pow_pos (Fact.out : p.Prime).pos _
    have h1 : a.1.val = b.1.val := by
      have := congrArg (· % p ^ (o + 1)) e'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : a.2.val = b.2.val := by
      rw [h1] at e'
      exact Nat.eq_of_mul_eq_mul_left pos (by omega)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add]
    congr 1
    omega

omit [NeZero p] in
theorem reduce_joinDigits {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    PrimeCoordinates.reduce2 p (o + 1) (joinDigits o m x v) = x := by
  rw [PrimeCoordinates.reduce2, joinDigits_val h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero,
    ZMod.natCast_zmod_val]

def liftedFirstCoordinate (p o m : ℕ) : SampleDomain → ZMod (p ^ (m + 1)) := fun ω =>
  joinDigits o m (PrimeCoordinates.coord2 (p ^ (o + 1)) 0 ω)
    (ZMod.castHom (pow_dvd_pow p (by omega : m - o ≤ m + 1)) (ZMod (p ^ (m - o)))
        (PrimeCoordinates.coord2 (p ^ (m + 1)) 2 ω))

omit [Fact p.Prime] [NeZero p] in
theorem liftedFirstCoordinate_dependsOn (o m : ℕ) :
    DependsOn (liftedFirstCoordinate p o m) (({PrimeCoordinates.digitIndex (p ^ (o + 1)) 0, PrimeCoordinates.digitIndex (p ^ (m + 1)) 2} :
        Finset CoordSlot) : Set CoordSlot) :=
  fun x y e => by
    simp only [liftedFirstCoordinate, PrimeCoordinates.coord2]
    rw [e _ (by simp), e _ (by simp)]

theorem coord_dependsOn_of_mem (q l : ℕ) :
    DependsOn (PrimeCoordinates.coord2 q l) (({PrimeCoordinates.digitIndex q l} : Finset CoordSlot) : Set CoordSlot) :=
  fun x y e => by
    simp only [PrimeCoordinates.coord2]
    rw [e _ (by simp)]

theorem disjoint_copy_support {q q' l l' : ℕ} (h : l ≠ l') :
    Disjoint ({PrimeCoordinates.digitIndex q l} : Finset CoordSlot) {PrimeCoordinates.digitIndex q' l'} :=
  Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)

theorem nondegenerate_lifted_pair {o m : ℕ} (h : o ≤ m) :
    Uniform2 fun ω b => shearedPair (liftedFirstCoordinate p o m) (PrimeCoordinates.coord2 (p ^ (m + 1)) 1) 0 b ω := by
  have two : ∀ k, 2 ≤ p ^ (k + 1) := fun k =>
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  have hNondeg : ∀ k l : ℕ, Uniform2 (PrimeCoordinates.coord2 (p ^ (k + 1)) l) := fun k l =>
    (PrimeCoordinates.nondegenerate_family_iff.1 (PrimeCoordinates.nondegenerate_coord_family (two k) (σ := Unit)
        ⟨fun _ => l, fun _ _ _ => rfl⟩)).1 ()
  have hNondeg9 : Uniform2 (PrimeCoordinates.pair2 (PrimeCoordinates.coord2 (p ^ (o + 1)) 0)
      (PrimeCoordinates.coord2 (p ^ (m + 1)) 2)) :=
    PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hNondeg o 0, hNondeg m 2,
      PrimeCoordinates.indep_of_disjoint_supports (coord_dependsOn_of_mem _ _) (coord_dependsOn_of_mem _ _)
          (disjoint_copy_support (by decide))⟩
  have imported_bound_spec : Uniform2 (PrimeCoordinates.pair2 (PrimeCoordinates.pair2 (PrimeCoordinates.coord2 (p ^ (o + 1)) 0)
      (PrimeCoordinates.coord2 (p ^ (m + 1)) 2))
      (PrimeCoordinates.coord2 (p ^ (m + 1)) 1)) :=
    PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hNondeg9, hNondeg m 1, PrimeCoordinates.indep_of_disjoint_supports
      (PrimeCoordinates.Locality.pair_dependsOn_support (coord_dependsOn_of_mem _ _) (coord_dependsOn_of_mem _ _))
          (coord_dependsOn_of_mem _ _)
      (Finset.disjoint_union_left.2 ⟨disjoint_copy_support (by decide), disjoint_copy_support (by decide)⟩)⟩
  have hd : p ^ (m - o) ∣ p ^ (m + 1) := pow_dvd_pow p (by omega)
  let φ : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m + 1))) × ZMod (p ^ (m + 1)) →+
      (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) :=
    ((AddMonoidHom.id _).prodMap (ZMod.castHom hd (ZMod (p ^ (m - o)))).toAddMonoidHom).prodMap
        (AddMonoidHom.id _)
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨x, v⟩, w⟩
    obtain ⟨u, rfl⟩ := ZMod.castHom_surjective hd v
    exact ⟨((x, u), w), rfl⟩
  let e : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) ≃
      (Bool → ZMod (p ^ (m + 1))) :=
    ((Equiv.ofBijective _ (joinDigits_bijective h)).prodCongr (Equiv.refl _)).trans
        (Equiv.boolArrowEquivProd _).symm
  have hu := (imported_bound_spec.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom φ hφ)).comp (PrimeCoordinates.uniform_fibers_equiv e)
  convert hu using 1
  funext ω b
  cases b <;> simp [shearedPair, liftedFirstCoordinate, φ, e]

end TwoCoordinateRowReduction

open TwoCoordinateRowReduction in
theorem two_coordinate_rows_of_standard_pair : TwoCoordinateRowReduction := by
  intro hS p _ _ W _ D S U lam m hU hI ok o ho ξ hXiProp hξ hXiSpec A _ _ Z w hDataZ _ hFinal
  obtain ⟨a, b, c, t, hab, ha, hb, h0⟩ := hFinal
  set y := (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t
  have hm : o + 1 ≤ m + 1 := ho
  have hom : o ≤ m := Nat.lt_succ_iff.mp ho
  have hIndep := residueBasisMatrix_mul_selection hab y w ha hb h0
  have hV : Uniform2 fun ω β => shearedPair (Z a) (Z b) 0 β ω := nondegenerate_selected_pair hDataZ hab
  have hZRight : Uniform2 fun ω α => PrimeCoordinates.reduce2 p (o + 1) (Z α ω) :=
      nondegenerate_coord_reduction hDataZ (k := fun _ => o + 1) fun _ => hm
  have hVr : Uniform2 fun ω β => PrimeCoordinates.reduce2 p (o + 1) (shearedPair (Z a) (Z b) 0 β ω) :=
    nondegenerate_coord_reduction hV (k := fun _ => o + 1) fun _ => hm
  have e1 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ (shearedPair (Z a) (Z b) 0) (pairRow y) (Pi.single ((), ⟨o, ho⟩) 1) := by
    have e := hξ.2.pull Z (pairSelectionMatrix2 a b) (pairRow y) (Pi.single ((), ⟨o, ho⟩) 1) hDataZ
      (by convert hV using 1; funext ω β; exact congrFun (congrFun (pair_selection_eq_shearedPair_zero Z a b) β) ω)
          (is_frame_pair_row6 y)
    rw [pair_selection_eq_shearedPair_zero, hIndep] at e
    exact e.symm
  have e2 : hXiProp (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      hXiProp (fun β ω => PrimeCoordinates.reduce2 p (o + 1) (shearedPair (Z a) (Z b) 0 β ω)) (pairRow y)
        (Pi.single ((), Fin.last o) 1) := by
    have hr : shearedPair (fun ω => PrimeCoordinates.reduce2 p (o + 1) (Z a ω))
        (fun ω => PrimeCoordinates.reduce2 p (o + 1) (Z b ω)) 0 =
        fun β ω => PrimeCoordinates.reduce2 p (o + 1) (shearedPair (Z a) (Z b) 0 β ω) := by
      funext β ω
      cases β <;> simp [shearedPair]
    have e := hXiSpec.2.pull (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω)) (pairSelectionMatrix2 a b) (pairRow y)
      (Pi.single ((), Fin.last o) 1) hZRight
      (by
        convert hVr using 1
        funext ω β
        exact (congrFun (congrFun (pair_selection_eq_shearedPair_zero (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω)) a b) β)
            ω).trans
          (congrFun (congrFun hr β) ω))
      (is_frame_pair_row6 y)
    rw [pair_selection_eq_shearedPair_zero, hIndep, hr] at e
    exact e.symm
  rw [e1, e2]
  let ι : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  have hCoord : coordForm ι (basisVector 0 : LevelVector p o) = PrimeCoordinates.coord2 (p ^ (o + 1)) 0 := PrimeCoordinates.linear_form_single_one ι 0
  have f1 : coordForm ι (basisVector 1 : LevelVector p m) = PrimeCoordinates.coord2 (p ^ (m + 1)) 1 := PrimeCoordinates.linear_form_single_one ι 1
  have H2 : Uniform2 fun ω β => shearedPair (liftedFirstCoordinate p o m) (coordForm ι (basisVector 1 : LevelVector p m)) 0 β ω := by
    rw [f1]
    exact nondegenerate_lifted_pair hom
  obtain ⟨g, hg⟩ := PrimeCoordinates.conj' H2.1 hV.1 (PrimeCoordinates.Locality.same_law_of_nondegenerate H2 hV)
  have back : ∀ β ω, shearedPair (liftedFirstCoordinate p o m) (coordForm ι (basisVector 1 : LevelVector p m)) 0 β (g.1.symm ω) =
      shearedPair (Z a) (Z b) 0 β ω :=
    fun β ω => congrFun (congrFun hg ω) β
  have H1 : (fun ω => PrimeCoordinates.reduce2 p (o + 1) (liftedFirstCoordinate p o m ω)) = coordForm ι (basisVector 0 : LevelVector p o) := by
    funext ω
    rw [hCoord]
    exact reduce_joinDigits hom _ _
  have hExistsI : ∃ I : Finset CoordSlot, pairIndex p m ι 1 ∉ I ∧ DependsOn (liftedFirstCoordinate p o m) (I : Set CoordSlot) :=
    by
    refine ⟨_, fun hmem => ?_, liftedFirstCoordinate_dependsOn o m⟩
    rcases Finset.mem_insert.1 hmem with e | e
    · have e' : (1 : ℕ) = 0 := congrArg Prod.snd e
      omega
    · have e' : (1 : ℕ) = 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
      omega
  have hNondegLift : Uniform2 fun ω β => PrimeCoordinates.reduce2 p (o + 1)
      (shearedPair (liftedFirstCoordinate p o m) (coordForm ι (basisVector 1 : LevelVector p m)) 0 β ω) :=
    nondegenerate_coord_reduction H2 (k := fun _ => o + 1) fun _ => hm
  have hFirstProduct := hξ.2.hEquivariant (shearedPair (liftedFirstCoordinate p o m) (coordForm ι (basisVector 1 : LevelVector p m)) 0) (pairRow y)
      (Pi.single ((), ⟨o, ho⟩) 1) g H2
    (is_frame_pair_row6 y)
  have hSecondProduct := hXiSpec.2.hEquivariant (fun β ω => PrimeCoordinates.reduce2 p (o + 1)
      (shearedPair (liftedFirstCoordinate p o m) (coordForm ι (basisVector 1 : LevelVector p m)) 0 β ω))
    (pairRow y) (Pi.single ((), Fin.last o) 1) g hNondegLift (is_frame_pair_row6 y)
  have v1 : (fun β => rename2 g (shearedPair (liftedFirstCoordinate p o m) (coordForm ι (basisVector 1 : LevelVector p m)) 0 β)) =
      shearedPair (Z a) (Z b) 0 := by
    funext β ω
    exact back β ω
  have v2 : (fun β => rename2 g fun ω => PrimeCoordinates.reduce2 p (o + 1)
      (shearedPair (liftedFirstCoordinate p o m) (coordForm ι (basisVector 1 : LevelVector p m)) 0 β ω)) =
      fun β ω => PrimeCoordinates.reduce2 p (o + 1) (shearedPair (Z a) (Z b) 0 β ω) := by
    funext β ω
    exact congrArg (PrimeCoordinates.reduce2 p (o + 1)) (back β ω)
  rw [v1] at hFirstProduct
  rw [v2] at hSecondProduct
  refine (hSecondProduct.symm.trans ?_).trans hFirstProduct
  exact congrArg (g • ·) (hS p W D S U lam m hU hI ok o ho ξ hXiProp ι
      (liftedFirstCoordinate p o m) c t hξ hXiSpec H1 hExistsI H2)

end ArithmeticCore.NumberFields.AuxiliaryEstimates
