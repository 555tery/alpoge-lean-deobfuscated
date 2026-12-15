/- Reading edition
Defines the topology on complex points using affine charts, proves group operations are
continuous, and establishes compactness for proper schemes using ultrafilters and
valuation rings.
-/

import P.AdditionalResults.A.AffineChartsAndValuationExtensions
import P.AdditionalResults.P.PointwiseTopologyOnAlgebraMaps

namespace AbelianVarietyArithmetic.ComplexPoints

open CategoryTheory AlgebraicGeometry MonObj TorsionInertia Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev affineSpecOver : Over (Spec (.of F)) := Over.mk (specMapOfRingHom (algebraMap F R))

noncomputable def translateWitt (φ : R →ₐ[F] S) : affineSpecOver F S ⟶ affineSpecOver F R :=
  Over.homMk (specMapOfRingHom φ.toRingHom) ((specMap_comp3 _ _).symm.trans (congrArg specMapOfRingHom φ.comp_algebraMap))

theorem specOverMap_comp (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) : translateWitt (ψ.comp φ) = translateWitt ψ ≫ translateWitt φ :=
  Over.OverMorphism.ext (specMap_comp3 φ.toRingHom ψ.toRingHom)

noncomputable abbrev hasCompatibleGaloisLift (h : affineSpecOver F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem exists_algHom_of_factorization (θ : affineSpecOver F R ⟶ X) {P : affineSpecOver F S ⟶ X} {z : R →+* S} (h : hasCompatibleGaloisLift P = specMapOfRingHom z ≫ hasCompatibleGaloisLift θ) :
    ∃ w : R →ₐ[F] S, P = translateWitt w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : hasCompatibleGaloisLift θ ≫ X.hom = specMapOfRingHom (algebraMap F R) := Over.w θ
  have h1 : specMapOfRingHom (z.comp (algebraMap F R)) = specMapOfRingHom (algebraMap F S) := by
    rw [specMap_comp3, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (specMap_injective2 h1)⟩, Over.OverMorphism.ext h, fun _ => rfl⟩

theorem exists_affine_chart_at_point {Ω : Type} [Field Ω] [Algebra F Ω] (P : affineSpecOver F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : affineSpecOver F R ⟶ X) (_ : IsOpenImmersion (hasCompatibleGaloisLift θ))
      (w : R →ₐ[F] Ω), P = translateWitt w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := hasCompatibleGaloisLift P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := exists_ring_hom_of_spec_hom (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := factor_of_closed_point_mem (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := exists_algHom_of_factorization (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem exists_local_chart_transition (θ : affineSpecOver F R ⟶ X) [IsOpenImmersion (hasCompatibleGaloisLift θ)] (h : affineSpecOver F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : specMapOfRingHom z₀ ≫ hasCompatibleGaloisLift h = specMapOfRingHom w₀ ≫ hasCompatibleGaloisLift θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, translateWitt z ≫ h = translateWitt w ≫ θ ∧ ∀ a, w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ := exists_basicOpen_subset ((hasCompatibleGaloisLift θ).isOpenEmbedding.isOpen_range.preimage (hasCompatibleGaloisLift h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := exists_principal_open_fractions (hasCompatibleGaloisLift θ) (hasCompatibleGaloisLift h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [ringHom_eq_of_chart_comp_eq _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, hAnalytic48, h7⟩ := exists_algHom_of_factorization θ (P := translateWitt z ≫ h) h4
    exact ⟨u, hAnalytic48, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (affineSpecOver F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : affineSpecOver F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => translateWitt w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem continuous_affine_point_map (h : affineSpecOver F R ⟶ X) : Continuous fun w : R →ₐ[F] ℂ => translateWitt w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem continuous_of_affine_tests {Z : Type} [TopologicalSpace Z] {c : (affineSpecOver F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : affineSpecOver F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (translateWitt w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem continuous_postcomp (φ : X ⟶ Y) : Continuous fun P : affineSpecOver F ℂ ⟶ X => P ≫ φ :=
  continuous_of_affine_tests fun _ _ _ h => by simpa only [Category.assoc] using continuous_affine_point_map (h ≫ φ)

theorem openEmbedding_affine_chart (θ : affineSpecOver F R ⟶ X) [IsOpenImmersion (hasCompatibleGaloisLift θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => translateWitt w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => translateWitt w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (ringHom_eq_of_chart_comp_eq (hasCompatibleGaloisLift θ) (congrArg hasCompatibleGaloisLift e))
  refine .of_continuous_injective_isOpenMap (continuous_affine_point_map θ) inj fun V hV S _ _ h => ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := exists_local_chart_transition θ h (congrArg hasCompatibleGaloisLift e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (continuous_eval2 f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := tendsto_iff_forall_eval.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((continuous_eval2 (g a)).tendsto z₀).div (((continuous_eval2 f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z hAnalytic48 h7
  exact ⟨W z, h7, (h2 z hAnalytic48).symm⟩

theorem mul_affine_points [MonObj X] (θ : affineSpecOver F R ⟶ X) (κ : affineSpecOver F S ⟶ X) (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (translateWitt u ≫ θ) * (translateWitt w ≫ κ) =
      translateWitt (productMap u w) ≫ ((translateWitt includeLeft ≫ θ) * (translateWitt includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← specOverMap_comp, ← specOverMap_comp,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem continuous_productMap : Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  copyIndex.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b => exact ((continuous_eval2 a).comp continuous_fst).mul ((continuous_eval2 b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (affineSpecOver F ℂ ⟶ X) where
  continuous_inv := continuous_postcomp _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := exists_affine_chart_at_point P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := exists_affine_chart_at_point Q
    refine (((openEmbedding_affine_chart θ).prodMap (openEmbedding_affine_chart κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((continuous_affine_point_map _).comp continuous_productMap).congr fun x => (mul_affine_points θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

local notation "E" => Germ (𝒰 : Filter α) ℂ

noncomputable def germRingHom : (α → ℂ) →+* E := Germ.coeRingHom _

noncomputable def boundedGermValuationSubring : ValuationSubring E where
  carrier := {x | ∃ a C, x = germRingHom 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
  mul_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a * b, C * D, by simp, (h.and k).mono fun j h => norm_mul_le_of_le h.1 h.2⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a + b, C + D, by simp, (h.and k).mono fun j h => norm_add_le_of_le h.1 h.2⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, C, rfl, h⟩
    exact ⟨-a, C, by simp, by simpa using h⟩
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ : ∃ a, germRingHom 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem exists_limit_of_eventually_bounded2 (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰, ‖W t a‖ ≤ C) :
    ∃ o, Tendsto W 𝒰 (𝓝 o) := by
  have : ∀ a, ∃ c, Tendsto (fun t => W t a) 𝒰 (𝓝 c) := fun a => by
    obtain ⟨C, hC⟩ := h a
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (𝒰.map fun t => W t a) (le_principal_iff.2 (hC.mono fun _ => mem_closedBall_zero_iff.2))
    exact ⟨c, hc⟩
  choose o ho using this
  exact ⟨{ toFun := o
           map_one' := tendsto_nhds_unique (ho 1) (by simp)
           map_mul' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).mul (ho b))
           map_zero' := tendsto_nhds_unique (ho 0) (by simp)
           map_add' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).add (ho b))
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, tendsto_iff_forall_eval.2 ho⟩

end

theorem compact_space_of_proper [IsProper X.hom] : CompactSpace (affineSpecOver F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := exists_finite_affine_chart_cover X.hom
  let θ : ∀ j, affineSpecOver F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (hasCompatibleGaloisLift (θ j)) := fun j => (C j).hFderivInj
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = translateWitt w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (hasCompatibleGaloisLift P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := factor_of_closed_point_mem _ _ hj
      exact ⟨j, (exists_algHom_of_factorization (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : affineSpecOver F ℂ ⟶ X) (h : ∃ w, P = translateWitt w ≫ θ j) => h
  let z := (germRingHom 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = germRingHom 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ := nonempty_lift_int X.hom (boundedGermValuationSubring 𝒰) ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (specMapOfRingHom z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← specMap_comp3]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (boundedGermValuationSubring 𝒰)))
  obtain ⟨u, rfl⟩ := factor_of_closed_point_mem _ _ hk
  rw [← Category.assoc, ← specMap_comp3] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := exists_local_chart_transition (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := exists_limit_of_eventually_bounded2 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : germRingHom 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 hStep16
    rwa [v2 _ p1, ← hStep16, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((continuous_affine_point_map (θ k)).tendsto o).comp ho).congr' (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end AbelianVarietyArithmetic.ComplexPoints
