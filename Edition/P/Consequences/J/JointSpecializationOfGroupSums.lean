/- Reading edition
Tracks coordinate specializations through injective algebra maps, tensor products, and
group-law addition, using transcendence-degree bounds to upgrade separate specializations
of a point and difference into a joint coordinate specialization.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
open MvPolynomial TensorProduct

private theorem spec_of_inj_algHom {E B K M n : Type} [Field E] [CommRing B] [Field K] [Field M]
    [Algebra E B] [Algebra E K] [Algebra E M] (i : B →ₐ[E] K) (hi : Function.Injective i) (φ : B →ₐ[E] M)
    (β : n → B) : SpecializesPolynomialRelations E (fun l => i (β l)) (fun l => φ (β l)) := by
  intro q hq
  rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4] at hq ⊢
  rw [hi (hq.trans (map_zero i).symm), map_zero]

private theorem spec_div_of_inj_algHom {E A K M n n' : Type} [Field E] [CommRing A] [Field K] [Field M]
    [Algebra E A] [Algebra E K] [Algebra E M] (i : A →ₐ[E] K) (hi : Function.Injective i) (φ : A →ₐ[E] M)
    (d : A) (hd : φ d ≠ 0) (w : n → A) (z : n' → A) :
    SpecializesPolynomialRelations E (Sum.elim (fun l => i (w l) / i d) fun l => i (z l))
      (Sum.elim (fun l => φ (w l) / φ d) fun l => φ (z l)) := by
  have hd' : i d ≠ 0 := fun h => hd (by rw [hi (h.trans (map_zero i).symm), map_zero])
  let B := Localization.Away d
  have hu : ∀ y : Submonoid.powers d, IsUnit (i y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd')
  have hu' : ∀ y : Submonoid.powers d, IsUnit (φ y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd)
  let hBIndepPair : B →ₐ[E] K := IsLocalization.liftAlgHom hu
  let restrictHom : B →ₐ[E] M := IsLocalization.liftAlgHom hu'
  have hBLe5 : ∀ a, hBIndepPair (algebraMap A B a) = i a := fun a => IsLocalization.lift_eq hu a
  have hLiftEq17 : ∀ a, restrictHom (algebraMap A B a) = φ a := fun a => IsLocalization.lift_eq hu' a
  let hInvol : Submonoid.powers d := ⟨d, Submonoid.mem_powers d⟩
  have hAuxBound6 : ∀ {F : Type} [Field F] [Algebra E F] (g : B →ₐ[E] F) (a : A), g (algebraMap A B d) ≠ 0 →
      g (IsLocalization.mk' B a hInvol) = g (algebraMap A B a) / g (algebraMap A B d) := by
    intro F _ _ g a h
    refine eq_div_of_mul_eq h ?_
    rw [← map_mul, IsLocalization.mk'_spec]
  have hKerInj : Function.Injective hBIndepPair := by
    refine (injective_iff_map_eq_zero hBIndepPair).2 fun c hc => ?_
    obtain ⟨⟨a, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d) c
    have h1 := congrArg hBIndepPair (IsLocalization.mk'_spec B a y)
    rw [map_mul, hc, zero_mul, hBLe5] at h1
    rw [hi (h1.symm.trans (map_zero i).symm)]
    exact IsLocalization.mk'_zero y
  have h := spec_of_inj_algHom hBIndepPair hKerInj restrictHom
    (Sum.elim (fun l => IsLocalization.mk' B (w l) hInvol) fun l => algebraMap A B (z l))
  convert h using 1
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [hAuxBound6 hBIndepPair _ (by rwa [hBLe5]), hBLe5, hBLe5]
    | inr l => simp only [Sum.elim_inr]; rw [hBLe5]
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [hAuxBound6 restrictHom _ (by rwa [hLiftEq17]), hLiftEq17, hLiftEq17]
    | inr l => simp only [Sum.elim_inr]; rw [hLiftEq17]

private theorem productMap_inj_restrict_range {E C L K₂ n : Type} [Field E] [Field C] [Field L] [Field K₂]
    [Algebra E C] [Algebra E L] [Algebra E K₂] (i : C →ₐ[E] K₂) (i' : L →ₐ[E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) (a : n → C) (a' : n → L) :
    Function.Injective (Algebra.TensorProduct.productMap
      (i.comp (aeval a : MvPolynomial n E →ₐ[E] C).range.val)
      (i'.comp (aeval a' : MvPolynomial n E →ₐ[E] L).range.val)) := by
  set A := (aeval a : MvPolynomial n E →ₐ[E] C).range
  let A' := (aeval a' : MvPolynomial n E →ₐ[E] L).range
  have : Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val) =
      (Algebra.TensorProduct.productMap i i').comp (Algebra.TensorProduct.map A.val A'.val) :=
    Algebra.TensorProduct.ext' fun x y => by simp
  rw [this]
  exact hi.comp (TensorProduct.map_injective_of_flat_flat A.val.toLinearMap A'.val.toLinearMap
    Subtype.val_injective Subtype.val_injective)

private theorem aeval_mem_intermediate_field2 {E K n : Type} [Field E] [Field K] [Algebra E K] (F : IntermediateField E K)
    (y : n → K) (hy : ∀ l, y l ∈ F) (p : MvPolynomial n E) : aeval y p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact F.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

private theorem eq_of_has_of_coord_eq_one {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : importedLogForms ρ} {K : Type} [Field K] [Algebra k K] {P : ω.RationalPoint2 K} {x y : Fin (r + 1) → K} (hx : P.Has2 x)
    (hy : P.Has2 y) {o : Fin (r + 1)} (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.exists_finite_approx_smul hy
  have hu : u = 1 := by simpa [hxo] using hyo
  rw [hu, one_smul]

private theorem trdeg_adjoin_le_of_isAlgebraic {E L m p : Type} [Field E] [Field L] [Algebra E L]
    (v : m → L) (g : p → L) (hWitness : ∀ j, IsAlgebraic (IntermediateField.adjoin E (Set.range g)) (v j)) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Cardinal.mk p := by
  classical
  set F := IntermediateField.adjoin E (Set.range (Sum.elim v g))
  have hFamily6 : ∀ j, v j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inl j, rfl⟩
  have importedConstantH : ∀ j, g j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inr j, rfl⟩
  let v' : m → F := fun j => ⟨v j, hFamily6 j⟩
  let g' : p → F := fun j => ⟨g j, importedConstantH j⟩
  set F₀ := IntermediateField.adjoin E (Set.range g')
  have hMapEq12 : F₀.map F.val = IntermediateField.adjoin E (Set.range g) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hv' : ∀ j, IsAlgebraic F₀ (v' j) := by
    intro j
    let e : F₀ ≃+* IntermediateField.adjoin E (Set.range g) :=
      ((F₀.equivMap F.val).trans (IntermediateField.equivOfEq hMapEq12)).toRingEquiv
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (F.val : F →+* L) Subtype.val_injective
      (RingHom.ext fun _ => rfl)).1 (hWitness j)
  have hg' : ∀ j, IsAlgebraic F₀ (g' j) := fun j =>
    isAlgebraic_algebraMap (⟨g' j, IntermediateField.subset_adjoin E _ ⟨j, rfl⟩⟩ : F₀)
  have htop : IntermediateField.adjoin E (Set.range (Sum.elim v' g')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    congr 2
    funext j
    cases j <;> rfl
  haveI : Algebra.IsAlgebraic F₀ F := by
    have hle : (⊤ : IntermediateField E F) ≤ (algebraicClosure F₀ F).restrictScalars E := by
      rw [← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | j, rfl⟩
      · exact mem_algebraicClosure_iff.2 (hv' j)
      · exact mem_algebraicClosure_iff.2 (hg' j)
    exact ⟨fun a => mem_algebraicClosure_iff.1 (hle IntermediateField.mem_top)⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range g')) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have hle : IntermediateField.adjoin E (Set.range v) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 hFamily6)
  calc Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Algebra.trdeg E F :=
        trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
    _ ≤ Cardinal.mk (Set.range g') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range g')
    _ ≤ Cardinal.mk p := Cardinal.mk_range_le

private theorem isAlgebraic_map_of_image_subset {E L L' : Type} [Field E] [Field L] [Field L'] [Algebra E L] [Algebra E L']
    (f : L →ₐ[E] L') {s : Set L} {a : L} (h : IsAlgebraic (IntermediateField.adjoin E s) a) {s' : Set L'}
    (hs : f '' s ⊆ s') : IsAlgebraic (IntermediateField.adjoin E s') (f a) := by
  let e : IntermediateField.adjoin E s ≃+* IntermediateField.adjoin E (f '' s) :=
    (((IntermediateField.adjoin E s).equivMap f).trans
      (IntermediateField.equivOfEq (IntermediateField.adjoin_map E s f))).toRingEquiv
  have h1 : IsAlgebraic (IntermediateField.adjoin E (f '' s)) (f a) :=
    (isAlgebraic_ringHom_iff_of_comp_eq e (f : L →+* L') f.toRingHom.injective
      (RingHom.ext fun _ => rfl)).2 h
  exact IsAlgebraic.tower_top_of_subalgebra_le (A := (IntermediateField.adjoin E (f '' s)).toSubalgebra)
    (B := (IntermediateField.adjoin E s').toSubalgebra) (IntermediateField.adjoin.mono E _ _ hs) h1

section JointlyUniformIndependent

variable (S : ProductCompatibility) {C L K₂ : Type} [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

private theorem exists_rep_add_compatible {K M A : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {P Q : S.G.RationalPoint2 K} {p q : S.G.RationalPoint2 M}
    (z z' : Fin (S.r + 1) → A) (hP : P.Has2 fun l => i (z l)) (hp : p.Has2 fun l => φ (z l))
    (hQ : Q.Has2 fun l => i (z' l)) (hq : q.Has2 fun l => φ (z' l)) :
    ∃ w : Fin (S.r + 1) → A, (P + Q).Has2 (fun l => i (w l)) ∧ (p + q).Has2 fun l => φ (w l) := by
  obtain ⟨J, hIndexJ, -⟩ := S.exists_coupling i hi φ
  exact (hIndexJ _ _).1 (J.add_mem ((hIndexJ P p).2 ⟨z, hP, hp⟩) ((hIndexJ Q q).2 ⟨z', hQ, hq⟩))

private theorem exists_sum_rep_joint_spec (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.RationalPoint2 C}
    {hcAux7 : Fin (S.r + 1) → C} (hκ : κ.Has2 hcAux7) {chartIndex4 : Fin (S.r + 1)} (hOrderTauBound : hcAux7 chartIndex4 = 1) (δ : S.G.RationalPoint2 L)
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {X η : S.G.RationalPoint2 M}
    {x y : Fin (S.r + 1) → M} (hX : X.Has2 x) (hxo : x chartIndex4 = 1) (hη : η.Has2 y) (hyo : y chartIndex4 = 1)
    (hκη : κ.Specialises2 S.E η) (hEtaBound13 : δ.Specialises2 S.E (X - η)) :
    ∃ x₂ : Fin (S.r + 1) → K₂, (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).Has2 x₂ ∧ x₂ chartIndex4 = 1 ∧
      SpecializesPolynomialRelations S.E (Sum.elim x₂ fun l => i (hcAux7 l)) (Sum.elim x y) := by
  obtain ⟨b', ξ, hExpBound12, hDeltaSpec11, hDistBound3, -, -, hs⟩ := hEtaBound13.local_model_log_estimate S.homogeneous
  obtain ⟨liftLeft, hLift19⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := S.E) hcAux7 y
    ((importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hκ hη hOrderTauBound hyo).1 hκη)
  obtain ⟨liftRight2, hPhiNeZero⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := S.E) ξ hExpBound12 hs
  let A := (aeval hcAux7 : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have hiAux3 : Function.Injective iR := productMap_inj_restrict_range i i' hi hcAux7 ξ
  let liftMap4 : A ⊗[S.E] A' →ₐ[S.E] M := Algebra.TensorProduct.productMap liftLeft liftRight2
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨hcAux7 l, MvPolynomial.X l, aeval_X hcAux7 l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨ξ l, MvPolynomial.X l, aeval_X ξ l⟩ : A')
  have e1 : ∀ l, iR (z l) = i (hcAux7 l) := fun l => by simp [iR, z]
  have e2 : ∀ l, iR (z' l) = i' (ξ l) := fun l => by simp [iR, z']
  have e3 : ∀ l, liftMap4 (z l) = y l := fun l => by simp [liftMap4, z, hLift19]
  have hEstimate12 : ∀ l, liftMap4 (z' l) = hExpBound12 l := fun l => by simp [liftMap4, z', hPhiNeZero]
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).Has2 fun l => iR (z l) := by
    simpa only [e1, AlgHom.coe_restrictScalars'] using S.G.map_has_coords S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).Has2 fun l => iR (z' l) := by
    simpa only [e2, AlgHom.coe_restrictScalars'] using S.G.map_has_coords S.homogeneous (i'.restrictScalars S.k) hDeltaSpec11
  have hp : η.Has2 fun l => liftMap4 (z l) := by simpa only [e3] using hη
  have hq : (X - η).Has2 fun l => liftMap4 (z' l) := by simpa only [hEstimate12] using hDistBound3
  obtain ⟨w, hw1, hWeightAux4⟩ := exists_rep_add_compatible S iR hiAux3 liftMap4 z z' hP hp hQ hq
  rw [add_sub_cancel] at hWeightAux4
  obtain ⟨u, -, hxu⟩ := hWeightAux4.exists_finite_approx_smul hX
  have hxl : ∀ l, x l = u * liftMap4 (w l) := fun l => by rw [hxu]; rfl
  have hu : u * liftMap4 (w chartIndex4) = 1 := (hxl chartIndex4).symm.trans hxo
  have hDistO : liftMap4 (w chartIndex4) ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hd : iR (w chartIndex4) ≠ 0 := fun h => hDistO (by rw [hiAux3 (h.trans (map_zero iR).symm), map_zero])
  have hspec := spec_div_of_inj_algHom iR hiAux3 liftMap4 (w chartIndex4) hDistO w z
  have hx' : ∀ l, liftMap4 (w l) / liftMap4 (w chartIndex4) = x l := fun l => by
    rw [hxl, eq_inv_of_mul_eq_one_left hu, div_eq_mul_inv, mul_comm]
  simp only [hx', e1, e3] at hspec
  refine ⟨fun l => iR (w l) / iR (w chartIndex4), ?_, div_self hd, hspec⟩
  have := hw1.smul (inv_ne_zero hd)
  convert this using 1
  funext l
  simp [div_eq_mul_inv, mul_comm]

private theorem sum_rep_mem_adjoin (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.RationalPoint2 C}
    {hcAux7 : Fin (S.r + 1) → C} (hκ : κ.Has2 hcAux7) {δ : S.G.RationalPoint2 L} {b : Fin (S.r + 1) → L} (hb : δ.Has2 b)
    {chartIndex4 : Fin (S.r + 1)} {x₂ : Fin (S.r + 1) → K₂} (h : (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).Has2 x₂) (hxo : x₂ chartIndex4 = 1) (l : Fin (S.r + 1)) :
    x₂ l ∈ IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (hcAux7 l)) fun l => i' (b l))) := by
  set V := IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (hcAux7 l)) fun l => i' (b l)))
  let A := (aeval hcAux7 : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval b : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have hiAux3 : Function.Injective iR := productMap_inj_restrict_range i i' hi hcAux7 b
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨hcAux7 l, MvPolynomial.X l, aeval_X hcAux7 l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨b l, MvPolynomial.X l, aeval_X b l⟩ : A')
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).Has2 fun l => iR (z l) := by
    simpa [iR, z] using S.G.map_has_coords S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).Has2 fun l => iR (z' l) := by
    simpa [iR, z'] using S.G.map_has_coords S.homogeneous (i'.restrictScalars S.k) hb
  obtain ⟨w, hw, -⟩ := exists_rep_add_compatible S iR hiAux3 iR z z' hP hP hQ hQ
  have hmem : ∀ c, iR c ∈ V := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem V
    | tmul a a' =>
      obtain ⟨_, p, rfl⟩ := a
      obtain ⟨_, p', rfl⟩ := a'
      simp only [iR, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply]
      show i (aeval hcAux7 p) * i' (aeval b p') ∈ V
      rw [← SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4, ← SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4]
      exact mul_mem (aeval_mem_intermediate_field2 V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩) p)
        (aeval_mem_intermediate_field2 V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inr l, rfl⟩) p')
    | add c c' hc hc' => rw [map_add]; exact add_mem hc hc'
  obtain ⟨u, -, hxu⟩ := hw.exists_finite_approx_smul h
  have hxl : ∀ l, x₂ l = u * iR (w l) := fun l => by rw [hxu]; rfl
  have hu : u * iR (w chartIndex4) = 1 := (hxl chartIndex4).symm.trans hxo
  rw [hxl, eq_inv_of_mul_eq_one_left hu]
  exact mul_mem (inv_mem (hmem _)) (hmem _)

end JointlyUniformIndependent

variable (S : ProductCompatibility) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem joint_spec_of_sub_spec (δ : S.G.RationalPoint2 L) (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1)))
    (hb : δ.Has2 b) (hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l))
    (monomialOf : S.G.RationalPoint2 Ω) (chartIndex4 : Fin (S.r + 1)) (indexedWittVariables : Fin (S.r + 1) → Ω) (hx : monomialOf.Has2 indexedWittVariables) (hxo : indexedWittVariables chartIndex4 = 1)
    (T₀ : Finset (Fin (S.r + 1))) (hxi : AlgebraicIndependent S.E fun t : T₀ => indexedWittVariables t)
    (κ : S.G.RationalPoint2 C) (hcAux7 : Fin (S.r + 1) → C) (hκ : κ.Has2 hcAux7) (hOrderTauBound : hcAux7 chartIndex4 = 1) (t : Finset (Fin (S.r + 1)))
    (hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (hcAux7 '' ↑(T₀ \ t))) (hcAux7 l))
    (hcard : (T₀ \ t).card + T.card ≤ T₀.card)
    (hδ : δ.Specialises2 S.E (monomialOf - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (X : S.G.RationalPoint2 M) (x : Fin (S.r + 1) → M) (hX : X.Has2 x) (hoPrimeSpec : x chartIndex4 = 1)
    (η : S.G.RationalPoint2 M) (y : Fin (S.r + 1) → M) (hκη : κ.Specialises2 S.E η) (hEtaBound13 : δ.Specialises2 S.E (X - η))
    (hη : η.Has2 y) (hyo : y chartIndex4 = 1) :
    SpecializesPolynomialRelations S.E (Sum.elim indexedWittVariables fun l => algebraMap C Ω (hcAux7 l)) (Sum.elim x y) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective S.k S.E C L
  set ι := IsScalarTower.toAlgHom S.E C Ω
  have hι : ι.restrictScalars S.k = IsScalarTower.toAlgHom S.k C Ω := AlgHom.ext fun _ => rfl
  have hEtaNonneg := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hκ
  have hKappaComp : κ.Specialises2 S.E (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) :=
    importedLogForms.RationalPoint2.specialises_of_common_coordinates (AlgHom.id S.E C) (fun _ _ h => h) ι hcAux7 (by simpa using hκ)
      (by simpa [← hι] using hEtaNonneg)
  obtain ⟨x₂, hx₂, hxTwoSpec, hgen⟩ := exists_sum_rep_joint_spec S i i' hi hκ hOrderTauBound δ hx hxo hEtaNonneg
    (by simp [hOrderTauBound]) hKappaComp hδ
  obtain ⟨x₂', hx₂', hxTwoPrimeSpec, hGenAux2⟩ := exists_sum_rep_joint_spec S i i' hi hκ hOrderTauBound δ hX hoPrimeSpec hη hyo hκη hEtaBound13
  obtain rfl := eq_of_has_of_coord_eq_one hx₂' hx₂ hxTwoPrimeSpec hxTwoSpec
  set g : (↥(T₀ \ t) ⊕ ↥T) → K₂ := Sum.elim (fun s => i (hcAux7 s)) fun s => i' (b s)
  set F₀ := IntermediateField.adjoin S.E (Set.range g)
  have hV : IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (hcAux7 l)) fun l => i' (b l))) ≤
      (algebraicClosure F₀ K₂).restrictScalars S.E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l | l, rfl⟩
    · refine mem_algebraicClosure_iff.2 (isAlgebraic_map_of_image_subset i (hka l) ?_)
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨Sum.inl ⟨s, hs⟩, rfl⟩
    · refine mem_algebraicClosure_iff.2 (isAlgebraic_map_of_image_subset i' (hba l) ?_)
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨Sum.inr s, rfl⟩
  have hWitness : ∀ j, IsAlgebraic F₀ ((Sum.elim x₂' fun l => i (hcAux7 l)) j) := by
    rintro (l | l)
    · exact mem_algebraicClosure_iff.1 (hV (sum_rep_mem_adjoin S i i' hi hκ hb hx₂' hxTwoPrimeSpec l))
    · exact mem_algebraicClosure_iff.1 (hV (IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩))
  have hInd2 := trdeg_adjoin_le_of_isAlgebraic _ g hWitness
  have hLow4 : ((T₀.card : ℕ) : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E
      (Set.range (Sum.elim indexedWittVariables fun l => algebraMap C Ω (hcAux7 l)))) := by
    set F := IntermediateField.adjoin S.E (Set.range (Sum.elim indexedWittVariables fun l => algebraMap C Ω (hcAux7 l)))
    let f : T₀ → F := fun s => ⟨indexedWittVariables s, IntermediateField.subset_adjoin S.E _ ⟨Sum.inl s, rfl⟩⟩
    have hf : AlgebraicIndependent S.E f := AlgebraicIndependent.of_comp F.val hxi
    simpa using hf.cardinalMk_le_trdeg
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range (Sum.elim x₂' fun l => i (hcAux7 l)))) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E
        (Set.range (Sum.elim indexedWittVariables fun l => algebraMap C Ω (hcAux7 l)))) := by
    refine hInd2.trans (le_trans ?_ hLow4)
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_coe_finset, Cardinal.mk_coe_finset]
    exact_mod_cast hcard
  intro q hq
  exact hGenAux2 q (SpecialisationsClosedUnderSubAdd.aeval_eq_zero_of_transfer_of_trdeg_le _ _ hgen ht q hq)

end ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
