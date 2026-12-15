/- Reading edition
Shows that derivations vanishing on field generators vanish everywhere and establishes
independence and determinant transformation laws for derivation frames.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds
import P.Hyperbolicity.V.ValuativeDominationAndHomogeneousRelationsPart2
import P.Hyperbolicity.T.TranscendenceBasisDualDerivations

noncomputable section

open ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2

namespace DerivationFrames

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem exists_minor_ne_zero_of_linear_independent2 {m N : ℕ} (B : Fin m → Fin N → K) (hB : LinearIndependent K B) :
    ∃ α : Fin m → Fin N, columnMinor B α ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin N) K := Matrix.of B
  have hrank : A.rank = m := by
    rw [LinearIndependent.rank_matrix (M := A) hB, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_cols] at hrank
  obtain ⟨κ, a, ha, homogeneous_eq_span_variable_pow, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    rw [← finrank_span_eq_card hli, homogeneous_eq_span_variable_pow, hrank]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hS : LinearIndependent K (Matrix.of fun i b => B i ((a ∘ e) b)).col :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hS)).ne_zero

def constantField7 (E : Derivation k K K) : IntermediateField k K where
  carrier := {z | E z = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Derivation.leibniz, ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  algebraMap_mem' r := E.map_algebraMap r
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Derivation.leibniz_inv, ha]

theorem derivation_eq_zero_of_generators4 {ι : Type} (x : ι → K) (hx : IntermediateField.adjoin k (Set.range x) = ⊤)
    (E : Derivation k K K) (h : ∀ i, E (x i) = 0) (z : K) : E z = 0 := by
  have hle : IntermediateField.adjoin k (Set.range x) ≤ constantField7 E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [hx] at hle
  exact hle IntermediateField.mem_top

theorem linearIndependent_derivation_frame (Y : ImportedModel k K) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) :
    LinearIndependent K (derivationFrame Y.x D) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hCoord : ∀ i, g 0 * Y.x i + ∑ j, g j.succ * D j (Y.x i) = 0 := by
    intro i
    have := congrFun hg i
    simpa [Fin.sum_univ_succ, derivationFrame] using this
  have h0 : g 0 = 0 := by simpa [Y.x_zero] using hCoord 0
  let E : Derivation k K K := ∑ j, g j.succ • D j
  have hE : ∀ z, E z = ∑ j, g j.succ * D j z := by
    intro z
    simp [E]
  have hEAux3 : ∀ z, E z = 0 :=
    derivation_eq_zero_of_generators4 Y.x Y.auxProof E fun i => by simpa [hE, h0] using hCoord i
  have hs : ∀ m : Fin n, g m.succ = 0 := by
    intro m
    have := hEAux3 (ξ m)
    simpa [hE, hD] using this
  intro i
  cases i using Fin.cases with
  | zero => exact h0
  | succ m => exact hs m

def blockDiagOne (T : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 (T j))

theorem det_extended_matrix (T : Matrix (Fin n) (Fin n) K) : (blockDiagOne T).det = T.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [blockDiagOne, Matrix.submatrix]
  rfl

theorem derivation_frame_minor_change_basis {N : ℕ} (x : Fin N → K) (D D' : Fin n → Derivation k K K)
    (T : Matrix (Fin n) (Fin n) K) (hT : ∀ j z, D' j z = ∑ m, T j m * D m z)
    (α : Fin (n + 1) → Fin N) :
    columnMinor (derivationFrame x D') α = T.det * columnMinor (derivationFrame x D) α := by
  have hMapEq2 : (Matrix.of fun a b => derivationFrame x D' a (α b)) =
      blockDiagOne T * Matrix.of fun a b => derivationFrame x D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, blockDiagOne, derivationFrame]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, blockDiagOne, derivationFrame, hT]
  rw [columnMinor, columnMinor, hMapEq2, Matrix.det_mul, det_extended_matrix]

end DerivationFrames

open DerivationFrames

theorem derivation_frame_consequence : DominatingMinorSystemExistenceStep := by
  intro hLocalData8 k K _ _ _ _ n Y hK
  classical
  obtain ⟨hXi2, hXiNeZero⟩ := hK
  obtain ⟨D_one_pos, hD0⟩ := exists_dual_derivations4 hXiNeZero
  obtain ⟨α0, hα0⟩ := exists_minor_ne_zero_of_linear_independent2 _ (linearIndependent_derivation_frame Y hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin (Y.M + 1)) → K := fun p =>
    Y.x p.1 * columnMinor (derivationFrame Y.x D_one_pos) p.2
  have hZero : z (0, α0) ≠ 0 := by simp [z, Y.x_zero, hα0]
  have hadj : IntermediateField.adjoin k (Set.range fun p => z p / z (0, α0)) = ⊤ := by
    rw [eq_top_iff, ← Y.auxProof]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, α0), by simp [z, Y.x_zero, hα0]⟩
  obtain ⟨ζ, hSpan, hZeta, hbasis, hdom⟩ := hLocalData8 k K _ n z (0, α0) ⟨hXi2, hXiNeZero⟩ hZero hadj
  obtain ⟨D, hD⟩ := exists_dual_derivations4 hbasis
  let T : Matrix (Fin n) (Fin n) K := Matrix.of fun j m => D_one_pos j (ζ m.succ / ζ 0)
  have hT : ∀ j w, D_one_pos j w = ∑ m, T j m * D m w := fun j w => derivation_eq_sum_dual_derivations hbasis hD (D_one_pos j) w
  have hDetAux4 : T.det ≠ 0 := by
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun m j => D m (hXi2 j)
    have hTS : T * S = 1 := by
      ext j j'
      have h := hD0 j' j
      rw [hT] at h
      simp only [T, Matrix.of_apply] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [T, S, Matrix.of_apply]
      rw [h]
      by_cases hj : j = j'
      · simp [hj]
      · simp [hj, Ne.symm hj]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hTS, Matrix.det_one])
  have hDet3 := derivation_frame_minor_change_basis Y.x D D_one_pos T hT
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (hSpan i)
  have hVal2 : ∀ i, (Fin.cons 1 (fun j => ζ j.succ / ζ 0) : Fin (n + 1) → K) i * (ζ 0 / T.det) =
      (T.det)⁻¹ * ζ i := by
    intro i
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j => simp; field_simp
  refine ⟨fun j => ζ j.succ / ζ 0, D, fun i a α => c i (a, α), ζ 0 / T.det, hbasis, hD,
    div_ne_zero hZeta hDetAux4, ?_, ?_⟩
  · intro i
    rw [hVal2, ← hc i]
    simp only [partner_orientation_spec, z, hDet3, Fintype.sum_prod_type, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
  · intro a α
    have h := (hdom (a, α)).mul_left2 (T.det)⁻¹
    simp only [z, hDet3] at h
    convert h using 1
    · funext i
      exact hVal2 i
    · field_simp

end ArithmeticCore.Hyperbolic2
