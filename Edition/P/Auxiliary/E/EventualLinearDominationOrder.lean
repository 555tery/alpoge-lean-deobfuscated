/- Reading edition
Characterizes the order on sequences of subobjects with linear forms via eventual
domination by rational matrices of subexponential size, and computes limits of normalized
heights of joins with constant forms.
-/

module

public import P.Auxiliary.U.UltralimitRankOnOrderedPresentations
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_reindex {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (perm_matrix e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, AuxiliaryTheory.act2 A.M.W (equivMatrix ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [arithmeticAction_apply, equivMatrix, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩

theorem height_reindex_eq (d : DegreeTheory A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.Generated S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.rationalVolume S' t' = d.rationalVolume S t := by
  have h₁ : S' = perm_matrix e S := SubmoduleModel.Sub.ext fun x => (hm x).trans mem_reindex.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.rationalVolume_reindex e (Equiv.refl κ) hS]

def AffineCompatible (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, AuxiliaryTheory.act2 A.M.W g x ∈ S.1 ∧ AuxiliaryTheory.act2 A.M.W t' x =
      AuxiliaryTheory.act2 A.M.W t (AuxiliaryTheory.act2 A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem affineCompatible_iff {g : Matrix ι ι' ℚ} : AffineCompatible g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ SubmoduleModel.Sub.comap2 (t' - t * g) ⊥ := by
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2]
  simp only [AffineCompatible, SubmoduleModel.Sub.le_iff_mem, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2,
      arithmeticAction_sub_apply, arithmeticAction_mul_apply, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem affineCompatible_reindex_source (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    AffineCompatible g (perm_matrix e S') (t'.submatrix id e.symm) S t ↔ AffineCompatible (g.submatrix id e) S' t' S t := by
  simp only [AffineCompatible, mem_reindex, arithmeticAction_submatrix, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx

theorem affineCompatible_reindex_target (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    AffineCompatible g S' t' (perm_matrix e S) (t.submatrix id e.symm) ↔ AffineCompatible (g.submatrix e id) S' t' S t := by
  simp only [AffineCompatible, mem_reindex, arithmeticAction_submatrix, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm

section ImportedBelow
variable {ι ι' κ κ' : ℕ → Type}

def Small2 (σ : UltrafilterScale) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (g J) (Real.exp (ε * σ.u J))

theorem _root_.AuxiliaryTheory.UltrafilterScale.eventually_pos_scale (σ : UltrafilterScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.first_supplement_of_conjugation.eventually_gt_atTop 0

theorem boundedStructure_of_abs_le_one {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : Small2 σ g := by
  intro ε hε
  filter_upwards [σ.eventually_pos_scale] with J hIndexJ k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))

theorem boundedStructure_ofFun (f : ∀ J, ι J → ι' J) : Small2 σ fun J => selectionMatrix ℚ (f J) :=
  boundedStructure_of_abs_le_one fun J k i => by unfold selectionMatrix; split_ifs <;> simp

theorem boundedStructure_zero : Small2 σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := boundedStructure_of_abs_le_one fun J k i => by simp

theorem Small2.neg2 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : Small2 σ g) : Small2 σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J hIndexJ k i => by simpa using hIndexJ k i

theorem Small2.fromRows2 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : Small2 σ g)
    (h' : Small2 σ g') : Small2 σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J hIndexJ hJ' k i
  cases k with
  | inl k => exact hIndexJ k i
  | inr k => exact hJ' k i

theorem Small2.submatrix2 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : Small2 σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : Small2 σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ hIndexJ _ _ => hIndexJ _ _

variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def ImportedBelow (σ : UltrafilterScale) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, Small2 σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), AffineCompatible (g J) (S' J) (t' J) (S J) (t J)

theorem le_iff_eventuallyBelow {l' l : StageRepresentative A σ} : l' ≤ l ↔ ImportedBelow σ l'.S l'.t l.S l.t := by
  simp only [ImportedBelow, affineCompatible_iff]
  rfl

variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem eventuallyBelow_reindex_left (e : ∀ J, ι' J ≃ κ' J) :
    ImportedBelow σ (fun J => perm_matrix (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ ImportedBelow σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrix2 (fun _ => id) fun J => e J, h.mono fun J => (affineCompatible_reindex_source (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrix2 (fun _ => id) fun J => (e J).symm, h.mono fun J hIndexJ => (affineCompatible_reindex_source (e J)).2 ?_⟩
    simpa using hIndexJ

theorem eventuallyBelow_reindex_right (e : ∀ J, ι J ≃ κ J) :
    ImportedBelow σ S' t' (fun J => perm_matrix (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ ImportedBelow σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrix2 (fun J => e J) fun _ => id, h.mono fun J => (affineCompatible_reindex_target (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrix2 (fun J => (e J).symm) fun _ => id, h.mono fun J hIndexJ => (affineCompatible_reindex_target (e J)).2 ?_⟩
    simpa using hIndexJ

theorem mk_le_iff {w r n} {l : StageRepresentative A σ} : of_dist_le2 S t w r n ≤ l ↔ ImportedBelow σ S t l.S l.t :=
  le_iff_eventuallyBelow.trans (eventuallyBelow_reindex_left _)

theorem le_mk_iff {w r n} {l : StageRepresentative A σ} : l ≤ of_dist_le2 S t w r n ↔ ImportedBelow σ l.S l.t S t :=
  le_iff_eventuallyBelow.trans (eventuallyBelow_reindex_right _)

theorem mk_le_mk_iff {w r n w' r' n'} : (of_dist_le2 S' t' w' r' n' : StageRepresentative A σ) ≤ of_dist_le2 S t w r n ↔
    ImportedBelow σ S' t' S t :=
  mk_le_iff.trans (eventuallyBelow_reindex_right _)

theorem const_le_iff {φ : ℝ} {l : StageRepresentative A σ} : shift2 (-φ) o ≤ l ↔
    ImportedBelow σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => rationalExp (σ.u J) (-φ) • 1) l.S l.t :=
  le_iff_eventuallyBelow.trans (eventuallyBelow_reindex_left (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => rationalExp (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)

theorem const_le_mk_iff {φ : ℝ} {w r n} : shift2 (-φ) o ≤ (of_dist_le2 S t w r n : StageRepresentative A σ) ↔
    ImportedBelow σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => rationalExp (σ.u J) (-φ) • 1) S t :=
  const_le_iff.trans (eventuallyBelow_reindex_right _)

theorem height_mk (d : DegreeTheory A) {w r n} (J : ℕ) :
    d.rationalVolume ((of_dist_le2 S t w r n : StageRepresentative A σ).S J) ((of_dist_le2 S t w r n :
        StageRepresentative A σ).t J) = d.rationalVolume (S J) (t J) :=
  d.rationalVolume_reindex (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end ImportedBelow

section Window
variable {κ : Type} [Fintype κ]

theorem mem_blockSum_iff (l : κ → StageRepresentative A σ) (J : ℕ) (x) :
    x ∈ (augmentedSubobject Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [augmentedSubobject, SubmoduleModel.Sub.mem_prod2, ← Finset.inf_univ_eq_iInf, and_iff_left (SubmoduleModel.Sub.mem_top2 _)]
  refine (SubmoduleModel.Sub.mem_finset_inf (M := A.M.toSubmoduleModel)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine SubmoduleModel.Sub.mem_comap2.trans ?_
  congr! 1
  funext a
  simp [AuxiliaryTheory.act2]

variable {d : DegreeTheory A} (R : (rankStructure d σ).Real)

theorem tendsto_height_sup_finset (φ : ℝ) (l : κ → StageRepresentative A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.rationalVolume (blockSum2 (S J) ⊤) (Matrix.fromCols (t J) (rationalExp (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toMeasuredLattice.volume3 (R.C.joinShiftedUnit φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : SubmoduleModel.Sub.span_bounded_elements_eq_top (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => SubmoduleModel.Sub.map_one2 (R.U (l i)) ▸ congrArg (SubmoduleModel.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (tendsto_augmented_value_div d φ _ l).congr fun J => ?_
  congr 1
  refine (height_reindex_eq d ((e J).sumCongr (Equiv.refl Unit)) (augmentedSubobject_word l J) (fun x => ?_) ?_).symm
  · rw [mem_blockSum_iff, SubmoduleModel.Sub.mem_prod2, and_iff_left (SubmoduleModel.Sub.mem_top2 _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [augmentedMatrix, ht, Matrix.fromCols]

theorem tendsto_height_mk (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.rationalVolume (blockSum2 (S J) ⊤) (Matrix.fromCols (t J) (rationalExp (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toMeasuredLattice.volume3 (R.C.joinShiftedUnit φ (R.U (of_dist_le2 S t w r n))))) := by
  have h := tendsto_height_sup_finset R φ (fun _ : Unit => of_dist_le2 S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ mem_reindex.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm

theorem tendsto_height_sup (φ : ℝ) (l l' : StageRepresentative A σ) :
    Tendsto (fun J => d.rationalVolume (blockSum2 (blockSum2 (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (rationalExp (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toMeasuredLattice.volume3 (R.C.joinShiftedUnit φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := tendsto_height_sup_finset R φ (fun b => cond b l l') e (fun J => blockSum2 (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window

end StageRepresentative
end AuxiliaryTheory
