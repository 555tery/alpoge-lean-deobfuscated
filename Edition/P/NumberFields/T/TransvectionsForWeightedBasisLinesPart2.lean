/- Reading edition
Uses coordinate identities and transvections preserving selected hyperplanes to construct
compatible gradings for weighted sums of embedded basis vectors.
-/

import P.NumberFields.T.TransportedColumnGradingConditionsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
    AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

namespace UpdatedCoordinateGradingExistence

variable {p m : ℕ}

theorem coordForm_sum_smul (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (u : A → LevelVector p m) :
    coordForm ι (∑ k, c k • u k) = fun ω => ∑ k, c k * coordForm ι (u k) ω := by
  funext ω
  let L : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => coordForm ι a ω
      map_add' := fun a b => congrFun (PrimeCoordinates.linear_form_add ι a b) ω
      map_smul' := fun r a => congrFun (PrimeCoordinates.linear_form_smul ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem positive_index_ne_zero {A : Type} [Fintype A] (k : A) : positiveIndex A k ≠ 0 := by
  simp [positiveIndex]

theorem sum_smul_basisVector_apply_embedding {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • basisVector (j k') : LevelVector p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, basisVector, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem sum_smul_tagged_basis_zero {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • basisVector (positiveIndex A k) : LevelVector p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (positive_index_ne_zero k).symm]

theorem transvection_basisVector_of_ne {a b : ℕ} (u : LevelVector p m) (h : b ≠ a) : (transvectionElem a u).1
    (basisVector b) = basisVector b := by
  rw [transvectionElem_apply]
  simp [h]

theorem transvection_basisVector_of_coord_one {a : ℕ} {u : LevelVector p m} (h : u a =
    1) : (transvectionElem a u).1 (basisVector a) = u := by
  rw [transvectionElem_apply]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem transvection_fixes_hyp (a : ℕ) (u : LevelVector p m) : modularAction (transvectionElem a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [modularAction, Submodule.mem_map, mem_hyp_one_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((transvectionElem a u).1 x) a = 0
    rw [transvectionElem_apply]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (transvectionElem a u).1 w = w; rw [transvectionElem_apply, hw, zero_smul, add_zero]⟩

theorem transvection_fixes_hyp_zero {a : ℕ} {u : LevelVector p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    modularAction (transvectionElem a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [modularAction, Submodule.mem_map, mem_hyp_one_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((transvectionElem a u).1 x) 0 = 0
    rw [transvectionElem_apply]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(transvectionElem a (-u)).1 w, ?_, ?_⟩
    · rw [transvectionElem_apply]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (transvectionElem a u).1 ((transvectionElem a (-u)).1 w) = w
      rw [transvectionElem_apply, transvectionElem_apply]
      simp

variable [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem extended_rep_to_family_of_is_primitive (S : Scheme2 D) {γ : ℝ → ℝ≥0} (hγ : isWindowWeight p γ) (lam :
    ℝ≥0) (ι : ℕ ↪ ℕ) {u : LevelVector p m} (hu : IsPrimitive2 u) :
    S.extendedRep γ lam ι (toFamily2 u) = S.G γ (m + 1) (m + 1) (coordForm ι u) := by
  rw [show toFamily2 u = linearCombo u (m + 1) from (linePoint_full u).symm, S.extendedRep_of_fg (linePoint_fg _ _),
      S.finiteBlockFiltration_linePoint hγ hu le_rfl]

end UpdatedCoordinateGradingExistence

open UpdatedCoordinateGradingExistence in
theorem weighted_basis_line_grading : UpdatedCoordinateGradingExistence := by
  intro hInitial move hPairingCancels hFirst hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : LevelVector p m := ∑ k, c k • basisVector (i k) with hVDef3
  set v' : LevelVector p m := ∑ k, c k • basisVector (positiveIndex A k) with hVPrimeDef2
  have hVAtIL : v (i l) = 1 := by rw [hVDef3, sum_smul_basisVector_apply_embedding, hc]
  have hv' : v' (positiveIndex A l) = 1 := by rw [hVPrimeDef2, sum_smul_basisVector_apply_embedding, hc]
  have extend_apply : ∀ k, Function.extend (positiveIndex A) (fun k => ι (i k)) id (positiveIndex A k) = ι (i k) :=
    fun k => (positiveIndex A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : CoordSlot => (n.1, Function.extend (positiveIndex A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => PrimeCoordinates.digitIndex (p ^ (m + 1)) (positiveIndex A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [PrimeCoordinates.digitIndex, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, hSigmaExtends, hCardSigma⟩ := ConfigRenaming.exists_finite_perm_extending_inj _ _ inj fun _ _ => rfl
  have hSigmaDigitIndex : ∀ k, σ (PrimeCoordinates.digitIndex (p ^ (m + 1)) (positiveIndex A k)) =
      PrimeCoordinates.digitIndex (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [hSigmaExtends _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, hRenamingSpec, happ, hRenamingSupport⟩ := exists_renaming_of_index_perm σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T hCardSigma
  let h : PrimeCoordinates.RenamingGroup := ⟨h₀, ⟨T, hRenamingSpec⟩⟩
  have hRenameBasisCoord : ∀ k, PrimeCoordinates.rename2 h (coordForm (Function.Embedding.refl ℕ)
      (basisVector (positiveIndex A k) : LevelVector p m)) = coordForm ι (basisVector (i k)) := by
    intro k
    funext ω
    simp only [coordForm, basisVector, PrimeCoordinates.linear_form_single_one, PrimeCoordinates.rename2,
        Function.comp_apply, PrimeCoordinates.coord2,
      Function.Embedding.refl_apply]
    rw [← hSigmaDigitIndex k, ← happ (h₀.symm ω)]
    simp
  have hRenameVCoord : PrimeCoordinates.rename2 h (coordForm (Function.Embedding.refl ℕ) v') = coordForm ι v := by
    rw [hVPrimeDef2, hVDef3, coordForm_sum_smul, coordForm_sum_smul]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hRenameBasisCoord k]
    rfl
  set g : LinearGroup p m := transvectionElem (positiveIndex A l) v'
  have hg0 : g.1 (basisVector 0) = basisVector 0 := transvection_basisVector_of_ne v' (positive_index_ne_zero l).symm
  have hg1 : modularAction g (hyp 1 0) = hyp 1 0 := transvection_fixes_hyp_zero (positive_index_ne_zero l)
      (by rw [hVPrimeDef2]; exact sum_smul_tagged_basis_zero c)
  have hRenameGBasisCoord : ∀ k, PrimeCoordinates.rename2 h (coordForm (Function.Embedding.refl ℕ)
      (g.1 (basisVector (positiveIndex A k)))) =
      Function.update (fun k => coordForm ι (basisVector (i k) : LevelVector p m)) l (coordForm ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [transvection_basisVector_of_coord_one hv', Function.update_self, hRenameVCoord]
    · rw [transvection_basisVector_of_ne v' ((positiveIndex A).injective.ne hk), Function.update_of_ne hk, hRenameBasisCoord k]
  have hUpdateNondegenerate : PrimeCoordinates.Uniform2 (fun ω α => Function.update (fun k =>
      coordForm ι (basisVector (i k) : LevelVector p m)) l (coordForm ι v) α ω) := by
    have := (PrimeCoordinates.ShearSymmetry.nondegenerate_coord_forms_of_embedding (Function.Embedding.refl ℕ) g
        (positiveIndex A)).rename2 h
    convert this using 1
    funext ω α
    rw [← hRenameGBasisCoord α]
    rfl
  refine ⟨transportedCoordGrading R h g (positiveIndex A l), ⟨hPairingCancels p W D S U lam m hU hI ok R _ h
      g l hUpdateNondegenerate hg0 hg1 hRenameGBasisCoord,
    hFirst hInitial move p W D S U lam m hU hI ok R _ h g l hUpdateNondegenerate hg0 hg1 hRenameGBasisCoord⟩, ?_, ?_⟩
  · change h • mapFilt R.hφ (R.X.a g • (R.X.coordGrading (positiveIndex A l)).up) = _
    rw [TorusOrbits.coordGrading_up, R.X.action_smul_zeta g (.inl (Submodule.fg_span_singleton _)), toFamily2,
        act_span, Set.image_singleton,
      transvection_basisVector_of_coord_one hv', R.val _ (.inl (Submodule.fg_span_singleton _)),
          extended_rep_to_family_of_is_primitive S ok.pf lam _ (basis_image_of_coord_eq_one hv'),
      extended_rep_to_family_of_is_primitive S ok.pf lam _ (basis_image_of_coord_eq_one hVAtIL),
          (S.up_symmetric ok.pf le_rfl).eqv h _ (nondegenerate_of_primitive (basis_image_of_coord_eq_one hv')),
          hRenameVCoord]
  · change h • mapFilt R.hφ (R.X.a g • (R.X.coordGrading (positiveIndex A l)).down2) = _
    have hneg : h • PrimeCoordinates.indexElement W {pairIndex p m (Function.Embedding.refl ℕ) (positiveIndex A l)} =
        PrimeCoordinates.indexElement W {pairIndex p m ι (i l)} := by
      have e := PrimeCoordinates.SignedDigitExpansion.neg_eq_of_agreeOff_eq (W := W) (B :=
          ⟨h, {pairIndex p m (Function.Embedding.refl ℕ) (positiveIndex A l)}⟩)
        (B' := PrimeCoordinates.SignedDigitExpansion.copySupport {pairIndex p m ι (i l)}) (by
          show CoordIndex.move h₀ (agreeOff _) = CoordIndex.move (1 : Equiv.Perm SampleDomain) (agreeOff _)
          rw [(hRenamingSupport _).2, Finset.image_singleton, CoordIndex.move_one]
          exact congrArg (fun n => agreeOff ({n} : Finset CoordSlot)) (hSigmaDigitIndex l))
      simpa [PrimeCoordinates.SignedDigitExpansion.neg2, PrimeCoordinates.SignedDigitExpansion.copySupport] using e
    rw [TorusOrbits.coordGrading_down, R.X.action_smul_zeta g (.inr (cofinite_hyp 1 _)), transvection_fixes_hyp,
        R.val _ (.inr (cofinite_hyp 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (positiveIndex A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, PrimeCoordinates.smul_box2, smul_comm h lam,
      (S.co_symmetric ok.pf lam (m + 1)).eqv h _ (nondegenerate_of_primitive basisVector_is_basis_image), hRenameBasisCoord l, hneg]

end ArithmeticCore.NumberFields.AuxiliaryEstimates
