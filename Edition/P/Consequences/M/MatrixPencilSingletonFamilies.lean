/- Reading edition
For an anisotropic traceless J, shows the pencil s·1 + t·J has p² elements and builds
singleton families that are pencil invariant, equivariant under units, and disjoint.
-/

module
public import P.Consequences.I.IndependentSumStepStatements

public section

namespace ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma entry11_eq_neg_entry00 (hIndexJ : IsAnisotropicTraceless J) : J 1 1 = -J 0 0 := by
  have h := hIndexJ.1
  rw [trace_fin_two] at h
  linear_combination h

private lemma entry01_ne_zero (hIndexJ : IsAnisotropicTraceless J) : J 0 1 ≠ 0 := by
  intro h
  apply hIndexJ.2 (J 0 0)
  rw [det_fin_two, h, entry11_eq_neg_entry00 hIndexJ]
  ring

private lemma entry10_ne_zero (hIndexJ : IsAnisotropicTraceless J) : J 1 0 ≠ 0 := by
  intro h
  apply hIndexJ.2 (J 0 0)
  rw [det_fin_two, h, entry11_eq_neg_entry00 hIndexJ]
  ring

private lemma smul_one_add_smul_apply (s t : ZMod p) (i j : Fin 2) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J) i j = s * (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j + t * J i j := by
  simp

private lemma commute_J_of_mem_pencil {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrixPencil J) : Commute J g := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_right J).smul_right s).add_right ((Commute.refl J).smul_right t)

private lemma commute_of_mem_cartan {g h : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrixPencil J)
    (hh : h ∈ matrixPencil J) : Commute g h := by
  obtain ⟨s, t, rfl⟩ := hg
  exact ((Commute.one_left h).smul_left s).add_left ((commute_J_of_mem_pencil hh).smul_left t)

private lemma det_ne_zero_of_ne_zero_linear_combination (hIndexJ : IsAnisotropicTraceless J) {s t : ZMod p} (h :
    s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det ≠ 0 := by
  have hEleven := entry11_eq_neg_entry00 hIndexJ
  rw [det_fin_two]
  simp only [smul_one_add_smul_apply, one_apply_eq, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), hEleven]
  by_cases ht : t = 0
  · subst ht
    have hs : s ≠ 0 := by
      rintro rfl
      simp at h
    simpa using hs
  · intro hDetAux4
    apply hIndexJ.2 (s / t)
    rw [det_fin_two, hEleven]
    field_simp
    linear_combination hDetAux4

private lemma quadratic_form_ne_zero_of_anisotropic (hIndexJ : IsAnisotropicTraceless J) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) :
    J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 ≠ 0 := by
  intro hD
  by_cases h1 : v 1 = 0
  · apply hWitness
    have h0 : v 0 = 0 := by
      rw [h1] at hD
      have h : J 0 1 * v 0 ^ 2 = 0 := by linear_combination hD
      exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp h).resolve_left (entry01_ne_zero hIndexJ))
    ext i
    fin_cases i <;> simp [h0, h1]
  · apply hIndexJ.2 ((J 0 1 * v 0 - J 0 0 * v 1) / v 1)
    rw [det_fin_two, entry11_eq_neg_entry00 hIndexJ]
    field_simp
    linear_combination J 0 1 * hD

private lemma exists_pencil_vecMul_eq_basis (hIndexJ : IsAnisotropicTraceless J) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) :
    ∃ k ∈ matrixPencil J, v ᵥ* k = basisVecFirst p := by
  obtain ⟨D, hScoreEq⟩ : ∃ D, D = J 0 1 * v 0 ^ 2 - 2 * J 0 0 * v 0 * v 1 - J 1 0 * v 1 ^ 2 := ⟨_, rfl⟩
  have hD : D ≠ 0 := hScoreEq ▸ quadratic_form_ne_zero_of_anisotropic hIndexJ hWitness
  refine ⟨((J 0 1 * v 0 - J 0 0 * v 1) / D) • 1 + (-v 1 / D) • J, ⟨_, _, rfl⟩, ?_⟩
  ext i
  fin_cases i <;> simp [basisVecFirst, vecMul, dotProduct, Fin.sum_univ_two, entry11_eq_neg_entry00 hIndexJ] <;>
    field_simp <;> rw [hScoreEq] <;> ring

private lemma isUnit_of_pencil_vecMul_basis (hIndexJ : IsAnisotropicTraceless J) {v : Fin 2 →
    ZMod p} {k : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hk : k ∈ matrixPencil J) (hRepr3 : v ᵥ* k = basisVecFirst p) : IsUnit k := by
  obtain ⟨s, t, rfl⟩ := hk
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  refine det_ne_zero_of_ne_zero_linear_combination hIndexJ fun h => ?_
  rw [h, vecMul_zero] at hRepr3
  have h0 := congrFun hRepr3 0
  simp [basisVecFirst] at h0

private noncomputable def normalizedGenerator2 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (J 0 1)⁻¹ • (J - J 0 0 • 1)

private lemma basis_vecMul_normalizedJ (hIndexJ : IsAnisotropicTraceless J) : basisVecFirst p ᵥ* normalizedGenerator2 J =
    Pi.single 1 1 := by
  have h := entry01_ne_zero hIndexJ
  ext i
  fin_cases i <;> simp [basisVecFirst, normalizedGenerator2, vecMul, dotProduct, Fin.sum_univ_two, h]

private lemma normalizedJ_commute_pencil {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g ∈ matrixPencil J) :
    Commute (normalizedGenerator2 J) g :=
  ((commute_J_of_mem_pencil hg).sub_left ((Commute.one_left g).smul_left (J 0 0))).smul_left (J 0 1)⁻¹

private noncomputable def pencilResidue (J m : Matrix (Fin 2) (Fin 2) (ZMod p)) : Fin 2 → ZMod p :=
  m 1 - m 0 ᵥ* normalizedGenerator2 J

private lemma mul_row_eq_vec_mul2 (m g : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m * g) i = m i ᵥ* g := rfl

private lemma matrix_add_row (m a : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : Fin 2) : (m + a) i = m i + a i := rfl

private lemma pencilResidue_of_mem (hIndexJ : IsAnisotropicTraceless J) {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ matrixPencil J) :
    pencilResidue J a = 0 := by
  have h1 : a 1 = Pi.single 1 1 ᵥ* a := (single_one_vecMul 1 a).symm
  have h0 : a 0 = basisVecFirst p ᵥ* a := (single_one_vecMul 0 a).symm
  rw [pencilResidue, sub_eq_zero, h1, h0, ← basis_vecMul_normalizedJ hIndexJ, vecMul_vecMul, vecMul_vecMul,
    (normalizedJ_commute_pencil ha).eq]

private lemma pencilResidue_add_pencil (hIndexJ : IsAnisotropicTraceless J) (m : Matrix (Fin 2) (Fin 2) (ZMod p))
    {a : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : a ∈ matrixPencil J) : pencilResidue J (m + a) = pencilResidue J m := by
  have h := pencilResidue_of_mem hIndexJ ha
  rw [pencilResidue, sub_eq_zero] at h
  rw [pencilResidue, pencilResidue, matrix_add_row, matrix_add_row, add_vecMul, h]
  abel

private lemma pencilResidue_mul (m : Matrix (Fin 2) (Fin 2) (ZMod p)) {g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hg : g ∈ matrixPencil J) : pencilResidue J (m * g) = pencilResidue J m ᵥ* g := by
  rw [pencilResidue, pencilResidue, mul_row_eq_vec_mul2, mul_row_eq_vec_mul2, sub_vecMul, vecMul_vecMul, vecMul_vecMul,
    (normalizedJ_commute_pencil hg).eq]

private lemma matrixPencil_ncard (hIndexJ : IsAnisotropicTraceless J) : (matrixPencil J).ncard = p ^ 2 := by
  have hLevelSet : matrixPencil J = Set.range fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    ext a
    constructor
    · rintro ⟨s, t, rfl⟩
      exact ⟨(s, t), rfl⟩
    · rintro ⟨⟨s, t⟩, rfl⟩
      exact ⟨s, t, rfl⟩
  have hinj : Function.Injective fun st : ZMod p × ZMod p => st.1 • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + st.2 • J := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    have hAux2 := congrFun (congrFun h 1) 0
    have hZeroAux := congrFun (congrFun h 0) 0
    simp only [smul_one_add_smul_apply, one_apply_eq, one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at hAux2 hZeroAux
    have ht : t = t' := by
      have h := entry10_ne_zero hIndexJ
      simpa [h] using hAux2
    subst ht
    simp only [Prod.mk.injEq, and_true]
    linear_combination hZeroAux
  rw [hLevelSet, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_zmod, sq]

private lemma image_singleton_erase_zero {f : (Fin 2 → ZMod p) → Fin 2 → ZMod p} (hf : Function.Injective f)
    (h0 : f 0 = 0) (u : Fin 2 → ZMod p) : (({u} : Finset _).erase 0).image f = ({f u} : Finset _).erase 0 := by
  by_cases hu : u = 0
  · subst hu
    simp [h0]
  · have hfu : f u ≠ 0 := fun h => hu (hf (h.trans h0.symm))
    rw [Finset.erase_eq_of_notMem (by simpa using Ne.symm hu),
      Finset.erase_eq_of_notMem (by simpa using Ne.symm hfu), Finset.image_singleton]

private def secondRowMatrix (w : Fin 2 → ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of ![0, w]

private lemma pencilResidue_secondRowMatrix (w : Fin 2 → ZMod p) : pencilResidue J (secondRowMatrix w) = w := by
  change w - 0 ᵥ* normalizedGenerator2 J = w
  rw [zero_vecMul, sub_zero]

theorem pencil_singleton_family_holds : PencilSingletonFamilies := by
  intro p _ J _ hIndexJ
  choose k hCast hk using fun v : {v : Fin 2 → ZMod p // v ≠ 0} => exists_pencil_vecMul_eq_basis hIndexJ v.2
  have hunit : ∀ v, IsUnit (k v) := fun v => isUnit_of_pencil_vecMul_basis hIndexJ (hCast v) (hk v)
  refine ⟨fun v m => ({pencilResidue J m ᵥ* k v} : Finset _).erase 0, fun w => secondRowMatrix w.1,
    matrixPencil_ncard hIndexJ, fun v m => Finset.notMem_erase 0 _,
        fun v m a ha => by dsimp only; rw [pencilResidue_add_pencil hIndexJ m ha],
    fun v m g hg _ => ?_, fun v w w' hww' => ?_, fun v => ?_⟩
  · dsimp only
    rw [image_singleton_erase_zero (vecMul_injective_of_isUnit ‹IsUnit g›) (zero_vecMul g), pencilResidue_mul m hg,
      vecMul_vecMul, vecMul_vecMul, (commute_of_mem_cartan hg (hCast v)).eq]
  · refine Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (Finset.disjoint_singleton.mpr ?_))
    rw [pencilResidue_secondRowMatrix, pencilResidue_secondRowMatrix]
    exact fun h => hww' (Subtype.ext (vecMul_injective_of_isUnit (hunit v) h))
  · dsimp only
    rw [pencilResidue_secondRowMatrix, hk v]
    refine Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr fun h => ?_)
    simpa [basisVecFirst] using (congrFun h 0).symm

end ArithmeticResults.EllipticTorsionTheory.SecondDerivSumIndependence
