/- Reading edition
Embeds the original measured lattice through constant tower limits, proves preservation of
relative measures and lattice operations, and transports shifts to the image.
-/

module

public import P.Auxiliary.M.MeasuredLimitsOfSubmoduleTowers
public import P.Auxiliary.M.MeasuredLatticeShiftedBases

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.TowerCompletion
open SubmoduleModel SubmoduleModel.Sub
universe u
variable {R : Type} [CommRing R] {N : MeasuredLattice.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def base_proof (q : ℕ) : N.toSubmoduleModel.Sub Unit := N.shiftedBase q Unit

theorem baseSequence_antitone : Antitone (base_proof N) := fun _ _ h => shiftedBase_antitone (Nat.cast_le.2 h)

@[simp] theorem baseSequence_pow (q : ℕ) : (base_proof N q).pow ι = N.shiftedBase q ι := pow_shiftedBase_unit q

def HasVanishingBaseTail (B : N.toSubmoduleModel.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.shiftedBase q ι) B) atTop (𝓝 0)

theorem vanishingBaseTail_of_mem (h : N.ShiftChainCondition) {B : N.toSubmoduleModel.Sub ι} (hB : B ∈ N.L ι) : HasVanishingBaseTail B :=
  MeasuredSystem.ControlledApprox.of_eventually_le_tendsto_zero ((h.tails B hB).comp tendsto_natCast_atTop_atTop)
      (.of_forall fun _ => le_add_self)

theorem HasVanishingBaseTail.comap2 {B : N.toSubmoduleModel.Sub κ} (hB : HasVanishingBaseTail B) (t :
    Matrix κ ι R) : HasVanishingBaseTail (B.comap2 t) :=
  MeasuredSystem.ControlledApprox.of_eventually_le_tendsto_zero hB (.of_forall fun q => by
    rw [← N.rel_map_eq_rel_comap]
    exact N.rel_mono_left (map_shiftedBase_le t q) B)

theorem HasVanishingBaseTail.controlled_approx_of_same_point {B : N.toSubmoduleModel.Sub ι} (hB :
    HasVanishingBaseTail B) : N.ControlledApprox atTop (fun q : ℕ => B ⊔ N.shiftedBase q ι) fun _ => B :=
  (MeasuredSystem.ControlledApprox.of_le2 (.of_forall fun _ => le_rfl)).sup_left hB

variable (r : DegreeCompatible N.toMeasuredSystem (base_proof N)) {A B : N.toSubmoduleModel.Sub ι} {C : N.toSubmoduleModel.Sub κ}

def copyIndex (A : N.toSubmoduleModel.Sub ι) : r.N.toSubmoduleModel.Sub ι := r.lim fun _ => A

theorem copyIndex_bot : copyIndex r (⊥ : N.toSubmoduleModel.Sub ι) = ⊥ := r.bot ι

theorem copyIndex_sup (A B : N.toSubmoduleModel.Sub ι) : copyIndex r (A ⊔ B) = copyIndex r A ⊔ copyIndex r B :=
    r.sup antitone_const antitone_const

theorem copyIndex_map (t : Matrix κ ι R) (A : N.toSubmoduleModel.Sub ι) : copyIndex r (A.map t) = (copyIndex r A).map t :=
    r.map t antitone_const

theorem copyIndex_mono (h : A ≤ B) : copyIndex r A ≤ copyIndex r B := r.mono antitone_const antitone_const fun _ => h

theorem copyIndex_pow (U : N.toSubmoduleModel.Sub Unit) : copyIndex r (U.pow ι) = (copyIndex r U).pow ι := by
  rw [pow_eq_sup_coordinate_maps, pow_eq_sup_coordinate_maps, Finset.apply_sup_eq_sup_comp (copyIndex r)
      (copyIndex_sup r) (copyIndex_bot r)]
  exact Finset.sup_congr rfl fun j _ => copyIndex_map r _ U

theorem copyIndex_blockSum (A : N.toSubmoduleModel.Sub ι) (C : N.toSubmoduleModel.Sub κ) : copyIndex r (A.blockSum C) =
    (copyIndex r A).blockSum (copyIndex r C) := by
  classical
  rw [blockSum_eq_sup_map, blockSum_eq_sup_map, copyIndex_sup, copyIndex_map, copyIndex_map]

theorem isTower_const_sup_base (A : N.toSubmoduleModel.Sub ι) : IsTower (base_proof N) fun q => A ⊔ (base_proof N q).pow ι :=
  isTower_sup_pow baseSequence_antitone antitone_const

theorem copyIndex_eq_lim_sup_base (A : N.toSubmoduleModel.Sub ι) : copyIndex r A = r.lim fun q => A ⊔ (base_proof N q).pow ι :=
  (r.sup_pow_eq_self baseSequence_antitone antitone_const).symm

theorem rel_copyIndex (A : N.toSubmoduleModel.Sub ι) (hB : HasVanishingBaseTail B) : r.N.rel (copyIndex r A)
    (copyIndex r B) = N.rel A B := by
  rw [copyIndex, copyIndex, r.rel antitone_const antitone_const, residueCount]
  simp only [iInf_const, baseSequence_pow]
  refine le_antisymm (iSup_le fun q => N.rel_anti_right A le_sup_left) ?_
  have lim := Tendsto.const_add (⨆ q : ℕ, N.rel A (B ⊔ N.shiftedBase q ι)) hB.controlled_approx_of_same_point
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun q => (N.rel_triangle A (B ⊔ N.shiftedBase q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.shiftedBase q ι)) q) le_rfl)

theorem copyIndex_le_iff (hB : HasVanishingBaseTail B) : copyIndex r A ≤ copyIndex r B ↔ A ≤ B :=
  ⟨fun h => N.strict ((rel_copyIndex r A hB).symm.trans (r.N.rel_eq_zero_of_le h)), copyIndex_mono r⟩

theorem copyIndex_inf (hA : HasVanishingBaseTail A) (hB : HasVanishingBaseTail B) : copyIndex r (A ⊓ B) =
    copyIndex r A ⊓ copyIndex r B := by
  refine le_antisymm (le_inf (copyIndex_mono r inf_le_left) (copyIndex_mono r inf_le_right)) ?_
  rw [copyIndex_eq_lim_sup_base r A, copyIndex_eq_lim_sup_base r B, ← r.inf (isTower_const_sup_base A) (isTower_const_sup_base B)]
  refine r.normalized_volume_limit_le ((isTower_const_sup_base A).inf2 (isTower_const_sup_base B)).anti antitone_const fun q => ?_
  simp only [baseSequence_pow]
  exact (hA.controlled_approx_of_same_point.inf2 hB.controlled_approx_of_same_point).mono (.of_forall fun _ =>
      le_rfl) (.of_forall fun _ => le_sup_left)

theorem copyIndex_comap (t : Matrix κ ι R) (hC : HasVanishingBaseTail C) : copyIndex r (C.comap2 t) = (copyIndex r C).comap2 t := by
  refine le_antisymm (map_le_iff_le_comap2.1 ((copyIndex_map r t _).ge.trans (copyIndex_mono r (map_comap_le2 t C)))) ?_
  rw [copyIndex_eq_lim_sup_base r C, ← r.comap t (isTower_const_sup_base C)]
  refine r.normalized_volume_limit_le ((isTower_const_sup_base C).comap2 t).anti antitone_const fun q => ?_
  simp only [baseSequence_pow]
  exact MeasuredSystem.ControlledApprox.of_eventually_le_tendsto_zero hC.controlled_approx_of_same_point
    (.of_forall fun _ => (N.rel_anti_right _ le_sup_left).trans (N.rel_comap_le t _ _))

variable (h : N.ShiftChainCondition)
include h

theorem copyIndex_inf_comap (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    copyIndex r (A ⊓ C.comap2 t) = copyIndex r A ⊓ (copyIndex r C).comap2 t := by
  rw [copyIndex_inf r (vanishingBaseTail_of_mem h hA) ((vanishingBaseTail_of_mem h hC).comap2 t),
      copyIndex_comap r t (vanishingBaseTail_of_mem h hC)]

omit h in
theorem supClosed_copyIndex_image : SupClosed (copyIndex r '' (N.L ι : Set (N.toSubmoduleModel.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).supClosed hA hB, copyIndex_sup r A B⟩

theorem infClosed_copyIndex_image : InfClosed (copyIndex r '' (N.L ι : Set (N.toSubmoduleModel.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).infClosed hA hB, copyIndex_inf r (vanishingBaseTail_of_mem h hA) (vanishingBaseTail_of_mem h hB)⟩

def imageLattice (ι : Type) [Fintype ι] : Sublattice (r.N.toSubmoduleModel.Sub ι) :=
  ⟨copyIndex r '' (N.L ι : Set (N.toSubmoduleModel.Sub ι)), supClosed_copyIndex_image r, infClosed_copyIndex_image r h⟩

theorem copy_index_mem_image_lattice (hA : A ∈ N.L ι) : copyIndex r A ∈ imageLattice r h ι := ⟨A, hA, rfl⟩

theorem copyIndex_surjective_imageLattice : Function.Surjective fun A : N.L ι =>
    (⟨_, copy_index_mem_image_lattice r h A.2⟩ : imageLattice r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def imageLatticeOrderIso (ι : Type) [Fintype ι] : N.L ι ≃o imageLattice r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun A : N.L ι => (⟨_, copy_index_mem_image_lattice r h A.2⟩ : imageLattice r h ι))
    fun _ B => copyIndex_le_iff r (vanishingBaseTail_of_mem h B.2)) (copyIndex_surjective_imageLattice r h)

@[simp] theorem coe_imageLatticeOrderIso (A : N.L ι) : (imageLatticeOrderIso r h ι A).1 = copyIndex r A.1 := rfl

def imageShift (s : ℝ) (ι : Type) [Fintype ι] : imageLattice r h ι ≃o imageLattice r h ι :=
  ((imageLatticeOrderIso r h ι).symm.trans (N.shift s ι)).trans (imageLatticeOrderIso r h ι)

theorem imageShift_orderIso (s : ℝ) (A : N.L ι) : imageShift r h s ι (imageLatticeOrderIso r h ι A) =
    imageLatticeOrderIso r h ι (N.shift s ι A) := by
  simp only [imageShift, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem coe_imageShift_of_eq_copyIndex (s : ℝ) {S : imageLattice r h ι} (A : N.L ι) (e : S.1 = copyIndex r A.1) :
    (imageShift r h s ι S).1 = copyIndex r (N.shift s ι A).1 := by
  rw [show S = imageLatticeOrderIso r h ι A from Subtype.ext e, imageShift_orderIso, coe_imageLatticeOrderIso]

theorem mem_imageLattice_of_tendsto_rel (S : ℕ → r.N.toSubmoduleModel.Sub ι) (T : r.N.toSubmoduleModel.Sub ι) (hS : ∀ n,
    S n ∈ imageLattice r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ imageLattice r h ι := by
  choose a ha e using hS
  have fwd : r.N.ControlledApprox atTop S fun _ => T := .of_eventually_le_tendsto_zero lim (.of_forall fun _ => le_self_add)
  have hConstantLimit : r.N.ControlledApprox atTop (fun _ => T) S := .of_eventually_le_tendsto_zero lim (.of_forall fun _ => le_add_self)
  obtain ⟨b, hb⟩ := exists_limit_of_cauchy (fun n => (⟨a n, ha n⟩ : N.L ι)) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [← rel_copyIndex r _ (vanishingBaseTail_of_mem h (ha n)), ← rel_copyIndex r _ (vanishingBaseTail_of_mem h (ha m)),
        e, e, ← ENNReal.add_halves ε]
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_add (hk m hm) (hk n hn))
    refine (add_le_add (r.N.rel_triangle _ T _) (r.N.rel_triangle _ T _)).trans_eq ?_
    ac_rfl
  have hUpper14 : r.N.ControlledApprox atTop S fun _ => copyIndex r b.1 := .of_eventually_le_tendsto_zero hb (.of_forall fun n => by
    rw [← e, rel_copyIndex r _ (vanishingBaseTail_of_mem h b.2)]
    exact le_self_add)
  have hCopyApprox : r.N.ControlledApprox atTop (fun _ => copyIndex r b.1) S := .of_eventually_le_tendsto_zero hb (.of_forall fun n => by
    rw [← e, rel_copyIndex r _ (vanishingBaseTail_of_mem h (ha n))]
    exact le_add_self)
  exact ⟨b.1, b.2, le_antisymm (r.N.le_of_asymptotic_const (hCopyApprox.trans fwd)) (r.N.le_of_asymptotic_const
      (hConstantLimit.trans hUpper14))⟩

def norm : MeasuredLattice.{u} R where
  toStrictMeasuredSystem := r.N
  o := copyIndex r N.o
  L ι _ := imageLattice r h ι
  base_mem_closed ι _ := ⟨_, N.base_mem_closed ι, copyIndex_pow r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← copyIndex_pow, rel_copyIndex r _ (vanishingBaseTail_of_mem h hA),
        rel_copyIndex r _ (vanishingBaseTail_of_mem h (N.base_mem_closed ι))]
    exact N.fin A hA
  inf_comap_int_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.inf_comap_int_mem t A hA B hB, copyIndex_inf_comap r h t hA hB⟩
  map3 t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.map3 t A hA B hB, by rw [copyIndex_sup, copyIndex_map]⟩
  map_mem' t s htSpec := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s htSpec).1 A hA, copyIndex_map r t A⟩,
      ⟨_, (N.map_mem' t s htSpec).2 A hA, copyIndex_comap r s (vanishingBaseTail_of_mem h hA)⟩]
  isClosed2 := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.isClosed2 A hA B hB, copyIndex_blockSum r A B⟩
  closed := mem_imageLattice_of_tendsto_rel r h
  shift s ι _ := imageShift r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (imageLatticeOrderIso r h ι).surjective S
    rw [imageShift_orderIso, imageShift_orderIso, imageShift_orderIso, N.shift_add]
  shift5 s ι _ S T := by
    obtain ⟨A, rfl⟩ := (imageLatticeOrderIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (imageLatticeOrderIso r h ι).surjective T
    simp only [imageShift_orderIso, coe_imageLatticeOrderIso]
    rw [rel_copyIndex r _ (vanishingBaseTail_of_mem h B.2), rel_copyIndex r _ (vanishingBaseTail_of_mem h (N.shift s ι B).2), N.shift5]
  shift_closed s ι _ hs := by
    rw [coe_imageShift_of_eq_copyIndex r h s ⟨_, N.base_mem_closed ι⟩ (copyIndex_pow r N.o).symm, ← copyIndex_pow,
        rel_copyIndex r _ (vanishingBaseTail_of_mem h (N.base_mem_closed ι))]
    exact ⟨copyIndex_mono r (N.shift_closed s ι hs).1, (N.shift_closed s ι hs).2⟩
  shift_mul s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (imageLatticeOrderIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (imageLatticeOrderIso r h κ).surjective T
    rw [coe_imageShift_of_eq_copyIndex r h s ⟨_, N.map3 t A.1 A.2 B.1 B.2⟩ (by rw [copyIndex_sup, copyIndex_map]; rfl), N.shift_mul,
      copyIndex_sup, copyIndex_map, imageShift_orderIso, imageShift_orderIso, coe_imageLatticeOrderIso, coe_imageLatticeOrderIso]
  mul2 s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (imageLatticeOrderIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (imageLatticeOrderIso r h κ).surjective T
    rw [coe_imageShift_of_eq_copyIndex r h s ⟨_, N.inf_comap_int_mem t A.1 A.2 B.1 B.2⟩ (copyIndex_inf_comap r h t A.2 B.2).symm, N.mul2,
      copyIndex_inf_comap r h t (N.shift s ι A).2 (N.shift s κ B).2, imageShift_orderIso, imageShift_orderIso,
          coe_imageLatticeOrderIso, coe_imageLatticeOrderIso]
  restrict3 s ι κ _ _ _ t t' hDistinct S := by
    obtain ⟨A, rfl⟩ := (imageLatticeOrderIso r h ι).surjective S
    rw [coe_imageShift_of_eq_copyIndex r h s ⟨_, (N.map_mem' t t' hDistinct).1 A.1 A.2⟩ (copyIndex_map r t A.1).symm,
      coe_imageShift_of_eq_copyIndex r h s ⟨_, (N.map_mem' t t' hDistinct).2 A.1 A.2⟩ (copyIndex_comap r t'
          (vanishingBaseTail_of_mem h A.2)).symm,
      (N.restrict3 s t t' hDistinct A).1, (N.restrict3 s t t' hDistinct A).2, copyIndex_map,
      copyIndex_comap r t' (vanishingBaseTail_of_mem h (N.shift s ι A).2), imageShift_orderIso, coe_imageLatticeOrderIso]
    exact ⟨rfl, rfl⟩
  prod2 s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (imageLatticeOrderIso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (imageLatticeOrderIso r h κ).surjective T
    rw [coe_imageShift_of_eq_copyIndex r h s ⟨_, N.isClosed2 A.1 A.2 B.1 B.2⟩ (copyIndex_blockSum r A.1 B.1).symm,
        N.prod2, copyIndex_blockSum,
      imageShift_orderIso, imageShift_orderIso, coe_imageLatticeOrderIso, coe_imageLatticeOrderIso]

def first_joint_of_inputs : N.EquivariantBasisChanges (norm r h) where
  e ι _ := imageLatticeOrderIso r h ι
  rel _ _ A B := rel_copyIndex r A.1 (vanishingBaseTail_of_mem h B.2)
  o _ _ := Subtype.ext (copyIndex_pow r N.o)
  shift s _ _ A := (imageShift_orderIso r h s A).symm
  map t A _ _ := copyIndex_map r t A.1
  inf_comap t A B := copyIndex_inf_comap r h t A.2 B.2
  blockSum A B := copyIndex_blockSum r A.1 B.1

end AuxiliaryTheory.TowerCompletion
