/- Reading edition
Extends independent residue rows, lifts them to a Witt matrix with unit determinant and
adjoins the inverse determinant to obtain a determinant one completion.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart2

noncomputable section
namespace ArithmeticCore.NumberFields
namespace WittFrameCompletion

open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

theorem exists_independent_residue_extension {A σ : Type} [Fintype A] (w : Matrix σ A (ResidueClosureWittVectors p)) (hw : IsFrame2 w) :
    ∃ (i : σ ↪ A) (v : A → A → PrimeFieldClosure p), LinearIndependent (PrimeFieldClosure p) v ∧ ∀ α l, v (i α) l = (w α l).coeff 0 := by
  let r : σ → A → PrimeFieldClosure p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (PrimeFieldClosure p) r := hw
  have hs : LinearIndepOn (PrimeFieldClosure p) id (Set.range r) := (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (PrimeFieldClosure p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h => hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → PrimeFieldClosure p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem isUnit_det_of_independent_residues {A : Type} [Fintype A] [DecidableEq A] (h :
    Matrix A A (ResidueClosureWittVectors p)) (v : A → A → PrimeFieldClosure p)
    (hWitness : LinearIndependent (PrimeFieldClosure p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hMapMatrix : (WittVector.constantCoeff : ResidueClosureWittVectors p →+* PrimeFieldClosure p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have hDetCoeff : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← hMapMatrix, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [hDetCoeff]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hWitness)).ne_zero

theorem det_adjoin_inverse_det {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (ResidueClosureWittVectors p)) (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : ResidueClosureWittVectors p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (ResidueClosureWittVectors p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : ResidueClosureWittVectors p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0 (Matrix.of fun _ _ => (↑hu.unit⁻¹ : ResidueClosureWittVectors p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : ResidueClosureWittVectors p))]
  exact hu.mul_val_inv

end WittFrameCompletion

open WittFrameCompletion in
theorem witt_frame_completion : WittFrameCompletion := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, hWitness, hvw⟩ := exists_independent_residue_extension w hw
  let h : Matrix A A (ResidueClosureWittVectors p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have hEntryEq : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [hEntryEq, hvw]
    · simp [h, hx]
  have hu := isUnit_det_of_independent_residues h v hWitness hres
  exact ⟨i, _, det_adjoin_inverse_det h hu, fun α => ⟨rfl, fun l => hEntryEq α l⟩⟩

end ArithmeticCore.NumberFields
