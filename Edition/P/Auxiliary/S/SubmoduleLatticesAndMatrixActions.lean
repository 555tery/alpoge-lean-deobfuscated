/- Reading edition
Develops lattice identities for matrix images, preimages and products of submodules, then
proves preservation results for morphisms, generated families and group actions.
-/

module

public import P.Auxiliary.S.SubmoduleSystemsAndLattices

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
set_option linter.unusedSectionVars false

namespace SubmoduleModel
variable {R : Type} [CommRing R] {M N P : SubmoduleModel.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem le_iff_pointwise {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem val_inf (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem val_sup (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem val_top : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem val_bot2 : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem val_map (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (act2 M.W t) := rfl
@[simp] theorem val_comap (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap2 t).1 = B.1.comap (act2 M.W t) := rfl
theorem mem_map2 {t : Matrix κ ι R} {A : M.Sub ι} {y} : y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, act2 M.W t x = y := Iff.rfl
theorem mem_comap2 {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.comap2 t).1 ↔ act2 M.W t x ∈ B.1 := Iff.rfl
theorem mem_prod2 {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.blockSum B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem mem_pi2 {A : J → M.Sub ι} {x} : x ∈ (Sub.stack A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem mem_step_iff_fixed {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem mem_vectorImage {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.mapVector v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun i => by simp [arithmeticAction_apply]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, funext fun i => by simp [arithmeticAction_apply]⟩
instance : IsModularLattice (M.Sub ι) := ⟨fun {x} y {z} h => sup_inf_le_assoc_of_le (x := x.1) y.1 (z := z.1) h⟩
theorem val_finset_sup (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 :=
  Finset.apply_sup_eq_sup_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl
theorem val_finset_inf (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 :=
  Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl

theorem gc_map_comap2 (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.comap2 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem map_le_iff_le_comap2 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.comap2 t :=
  gc_map_comap2 t A B
theorem map_mono2 (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (gc_map_comap2 t).monotone_l h
theorem comap_mono2 (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.comap2 t ≤ B.comap2 t :=
  (gc_map_comap2 t).monotone_u h
theorem map_sup2 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t := (gc_map_comap2 t).l_sup
theorem comap_inf2 (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).comap2 t = A.comap2 t ⊓ B.comap2 t :=
  (gc_map_comap2 t).u_inf
@[simp] theorem map_bot2 (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (gc_map_comap2 t).l_bot
@[simp] theorem comap_top2 (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap2 t = ⊤ := (gc_map_comap2 t).u_top
theorem map_map2 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) :=
  Subtype.ext <| by simp [arithmeticAction_mul, Submodule.map_comp]
theorem comap_comap2 (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) : (C.comap2 s).comap2 t = C.comap2 (s * t) :=
  Subtype.ext <| by simp [arithmeticAction_mul, Submodule.comap_comp]
@[simp] theorem map_one2 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap2 (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem map_zero2 (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ := Subtype.ext <| by simp
@[simp] theorem comap_zero2 (B : M.Sub κ) : B.comap2 (0 : Matrix κ ι R) = ⊤ := Subtype.ext <| by simp
theorem map_inf_comap (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) : (A ⊓ B.comap2 t).map t = A.map t ⊓ B :=
  Subtype.ext Submodule.map_inf_eq_map_inf_comap.symm
theorem map_comap_eq2 (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap2 t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← map_inf_comap, top_inf_eq]
theorem comap_map_eq2 (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).comap2 t = A ⊔ (⊥ : M.Sub κ).comap2 t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem map_eq_comap_of_inverse [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.comap2 s := by
  refine le_antisymm (map_le_iff_le_comap2.2 ?_) ?_
  · rw [comap_comap2, h', comap_one]
  · intro y hy
    exact ⟨_, hy, by rw [arithmeticAction_comp_apply, h, arithmeticAction_one_apply]⟩
theorem mem_comap_reindex {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.comap2 (selectionMatrix R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [mem_comap2, arithmeticAction_selection_apply]
theorem mem_map_reindex {f : κ → ι} {A : M.Sub ι} {y} : y ∈ (A.map (selectionMatrix R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [mem_map2, arithmeticAction_selection_apply]
theorem prod_eq_inf_comap (A : M.Sub ι) (B : M.Sub κ) : A.blockSum B = A.comap2 (selectionMatrix R Sum.inl) ⊓
    B.comap2 (selectionMatrix R Sum.inr) :=
  Sub.ext fun _ => mem_prod2.trans (and_congr mem_comap_reindex.symm mem_comap_reindex.symm)
theorem pi_eq_finset_inf_comap (A : J → M.Sub ι) : Sub.stack A = Finset.univ.inf fun j =>
    (A j).comap2 (selectionMatrix R fun i => (i, j)) :=
  Sub.ext fun x => by
    simp only [mem_pi2, val_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, mem_comap_reindex]
    rfl
theorem pow_eq_finset_inf_comap (U : M.Sub Unit) : U.pow ι = Finset.univ.inf fun i => U.comap2 (selectionMatrix R fun _ : Unit => i) :=
  Sub.ext fun x => by
    simp only [mem_step_iff_fixed, val_finset_inf, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, mem_comap_reindex]
    rfl
theorem prod_mono2 {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') : A.blockSum B ≤ A'.blockSum B' :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩
theorem pi_mono2 {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.stack A ≤ Sub.stack B :=
  fun _ hx => mem_pi2.2 fun j => h j (mem_pi2.1 hx j)
theorem pow_mono {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  fun _ hx => mem_step_iff_fixed.2 fun j => h (mem_step_iff_fixed.1 hx j)
theorem vectorImage_mono (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.mapVector v ≤ V.mapVector v := map_mono2 _ h
@[simp] theorem prod_top_top : (⊤ : M.Sub ι).blockSum (⊤ : M.Sub κ) = ⊤ := by simp [prod_eq_inf_comap]
@[simp] theorem pi_top : Sub.stack (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := top_unique fun _ _ => mem_pi2.2 fun _ => trivial
@[simp] theorem pow_top : (⊤ : M.Sub Unit).pow ι = ⊤ := top_unique fun _ _ => mem_step_iff_fixed.2 fun _ => trivial
@[simp] theorem prod_bot_bot : (⊥ : M.Sub ι).blockSum (⊥ : M.Sub κ) = ⊥ := bot_unique fun x hx => by
  funext k; cases k with
  | inl i => exact congrFun (show x ∘ Sum.inl = 0 from hx.1) i
  | inr i => exact congrFun (show x ∘ Sum.inr = 0 from hx.2) i
@[simp] theorem pi_bot : Sub.stack (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := bot_unique fun x hx => by
  funext p; exact congrFun (show (fun i => x (i, p.2)) = 0 from mem_pi2.1 hx p.2) p.1
@[simp] theorem pow_bot : (⊥ : M.Sub Unit).pow ι = ⊥ := bot_unique fun x hx => by
  funext i; exact congrFun (show (fun _ : Unit => x i) = 0 from mem_step_iff_fixed.1 hx i) ()
theorem prod_inf_prod (A A' : M.Sub ι) (B B' : M.Sub κ) : A.blockSum B ⊓ A'.blockSum B' = (A ⊓ A').blockSum (B ⊓ B') := by
  simp only [prod_eq_inf_comap, comap_inf2]; ac_rfl
theorem pi_inf (A B : J → M.Sub ι) : (Sub.stack fun j => A j ⊓ B j) = Sub.stack A ⊓ Sub.stack B :=
  Sub.ext fun x => by simp only [val_inf, Submodule.mem_inf, mem_pi2, forall_and]
theorem pow_inf (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι :=
  Sub.ext fun x => by simp only [val_inf, Submodule.mem_inf, mem_step_iff_fixed, forall_and]
theorem pi_sup (A B : J → M.Sub ι) : (Sub.stack fun j => A j ⊔ B j) = Sub.stack A ⊔ Sub.stack B := by
  refine le_antisymm (fun x hx => ?_) (sup_le (pi_mono2 fun _ => le_sup_left) (pi_mono2 fun _ => le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_pi2.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, mem_pi2.2 ha, fun p => b p.2 p.1, mem_pi2.2 hb,
    funext fun p => congrFun (e p.2) p.1⟩
theorem pow_sup (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx => ?_) (sup_le (pow_mono le_sup_left) (pow_mono le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (mem_step_iff_fixed.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun i => a i (), mem_step_iff_fixed.2 ha, fun i => b i (), mem_step_iff_fixed.2 hb,
    funext fun i => congrFun (e i) ()⟩
theorem prod_sup (A A' : M.Sub ι) (B B' : M.Sub κ) : (A ⊔ A').blockSum (B ⊔ B') = A.blockSum B ⊔ A'.blockSum B' := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (prod_mono2 le_sup_left le_sup_left) (prod_mono2 le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 hx.2
  refine Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext fun k => ?_⟩
  cases k with
  | inl i => exact congrFun e i
  | inr i => exact congrFun e' i
theorem map_vectorImage (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) : (U.mapVector v).map t = U.mapVector (t.mulVec v) := by
  rw [mapVector, map_map2]; rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact BoundedLatticeHom.ext (h ι)
protected def id2 (M : SubmoduleModel.{u} R) : M.Hom M := ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  mapComm t A := by simp only [BoundedLatticeHom.comp_apply, φ.mapComm, ψ.mapComm]
  comapComm t A := by simp only [BoundedLatticeHom.comp_apply, φ.comapComm, ψ.comapComm]
@[simp] theorem id_app2 (A : M.Sub ι) : (Hom.id2 M).app ι A = A := rfl
@[simp] theorem comp_app2 (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) : (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem app_inf (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := InfHomClass.map_inf _ A B
@[simp] theorem app_sup (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := SupHomClass.map_sup _ A B
@[simp] theorem app_top : φ.app ι ⊤ = ⊤ := (φ.app ι).map_top'
@[simp] theorem app_bot : φ.app ι ⊥ = ⊥ := (φ.app ι).map_bot'
theorem app_finset_sup (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) :=
  map_finset_sup _ s A
theorem app_finset_inf (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) :=
  map_finset_inf _ s A
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem app_prod (A : M.Sub ι) (B : M.Sub κ) : φ.app _ (A.blockSum B) = (φ.app ι A).blockSum (φ.app κ B) := by
  simp only [Sub.prod_eq_inf_comap, app_inf, φ.comapComm]
theorem app_pi (A : J → M.Sub ι) : φ.app _ (Sub.stack A) = Sub.stack fun j => φ.app ι (A j) := by
  simp only [Sub.pi_eq_finset_inf_comap, map_finset_inf, Function.comp_def, φ.comapComm]
theorem app_pow (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.pow_eq_finset_inf_comap, map_finset_inf, Function.comp_def, φ.comapComm]
theorem app_vectorImage (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.mapVector v) = (φ.app Unit U).mapVector v := φ.mapComm _ U
theorem generated_app {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, Generated 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : Generated 𝒰 ι A) : Generated 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [app_bot]; exact .bot _
  | inf _ _ a b => rw [app_inf]; exact a.inf b
  | sup _ _ a b => rw [app_sup]; exact a.sup b
  | map t _ a => rw [φ.mapComm]; exact a.map t
  | comap t _ a => rw [φ.comapComm]; exact a.comap t
theorem app_eq_of_eq_on_generators {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : Generated 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [app_bot, app_bot]
  | inf _ _ a b => rw [app_inf, app_inf, a, b]
  | sup _ _ a b => rw [app_sup, app_sup, a, b]
  | map t _ a => rw [φ.mapComm, ψ.mapComm, a]
  | comap t _ a => rw [φ.comapComm, ψ.comapComm, a]
end Hom

namespace Generated
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : Generated 𝒰 ι ⊤ := by
  simpa using (Generated.bot (𝒰 := 𝒰) ι).comap (0 : Matrix ι ι R)
theorem finset_sup2 (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, Generated 𝒰 ι (A j)) : Generated 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
theorem finset_inf (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, Generated 𝒰 ι (A j)) : Generated 𝒰 ι (s.inf A) :=
  Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
theorem blockSum {A : M.Sub ι} {B : M.Sub κ} (a : Generated 𝒰 ι A) (b : Generated 𝒰 κ B) : Generated 𝒰 _ (A.blockSum B) := by
  rw [Sub.prod_eq_inf_comap]; exact (a.comap _).inf (b.comap _)
theorem stack {A : J → M.Sub ι} (h : ∀ j, Generated 𝒰 ι (A j)) : Generated 𝒰 _ (Sub.stack A) := by
  rw [Sub.pi_eq_finset_inf_comap]; exact finset_inf _ fun j _ => (h j).comap _
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, Generated 𝒱 Unit U) {A : M.Sub ι} (hA : Generated 𝒰 ι A) : Generated 𝒱 ι A :=
  (Hom.id2 M).generated_app h hA
end Generated

namespace GroupAction2
variable {G : Type} [Group G] (a : GroupAction2 G M)
@[simp] theorem inv_app_app (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem app_inv_app (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def orderIso (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.inv_app_app g
  right_inv := a.app_inv_app g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem orderIso_apply (g : G) (A : M.Sub ι) : a.orderIso g ι A = (a.hom g).app ι A := rfl
def comap2 {H : Type} [Group H] (f : H →* G) : GroupAction2 H M where
  hom h := a.hom (f h)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
end GroupAction2
end SubmoduleModel

end AuxiliaryTheory
