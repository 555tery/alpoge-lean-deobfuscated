/- Reading edition
Iterates a bounded single-variable shift step to produce integer linear combinations of a
bounded family that are algebraically independent over the generated field and over which
every original element is integral.
-/

module
public import P.Vojta.N.NormalizationStepStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

namespace iteratedNormalizationStatement

theorem bounded_mono90 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hWitness⟩ := hx
  exact ⟨H, hH, bounded_mono90 h hb, hWitness⟩

theorem graded_family_mono6 (E : IndependentParameterField) {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.StructuralData g w) :
    E.StructuralData g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => alg_of_size_mono2 h (hw.2.2 l)⟩

theorem is_integral_trans_of_forall_mem {k K : Type} [Field k] [Field K] [Algebra k K] {S T : Subalgebra k K} {x : K}
    (hT : ∀ y ∈ T, IsIntegral S y) (hx : IsIntegral T x) : IsIntegral S x := by
  let M := integralClosure S K
  have hTLower : ∀ y ∈ T, y ∈ M := fun y hy => (mem_integralClosure_iff S K).2 (hT y hy)
  let φ : T →+* M :=
    { toFun := fun y => ⟨y, hTLower y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra T M := φ.toAlgebra
  have : IsScalarTower T M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isIntegral_trans (A := M) x (hx.tower_top (A := M))

theorem is_integral_of_mem_subalgebra {k K : Type} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x : K}
    (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (x := ⟨x, hx⟩)

theorem independent_family_base_case (E : IndependentParameterField) {γ ι : Type} [Fintype γ] [Fintype ι] {c : γ → E.K} {z : ι → E.K} {g g' : ℕ}
    (hg : g ≤ g') (hz : E.StructuralData g z) (hi : AlgebraicIndependent (gen c) z) :
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.StructuralData g' (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hSumEq47 : (fun k => ∑ i, ((if e k = i then 1 else 0 : ℤ) : E.K) * z i) = z ∘ e := by
    funext k
    simp
  refine ⟨Fintype.card ι, fun k i => if e k = i then 1 else 0, ?_, ?_, ?_⟩
  · rw [hSumEq47]
    refine ⟨hz.1.trans hg, ?_, fun k => alg_of_size_mono2 hg (hz.2.2 (e k))⟩
    simpa using hz.2.1.trans hg
  · rw [hSumEq47]
    exact hi.comp e e.injective
  · intro i
    rw [hSumEq47]
    exact is_integral_of_mem_subalgebra (Algebra.subset_adjoin ⟨e.symm i, by simp⟩)

end iteratedNormalizationStatement

open iteratedNormalizationStatement

theorem iterated_normalization_holds : iteratedNormalizationStatement := by
  classical
  intro F hF hle E step g γ ι _ _ c z hc hz
  have hIterate : ∀ n b, b ≤ F^[n] b := fun n b => Function.id_le_iterate_of_id_le hle n b
  suffices key : ∀ (m g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), Fintype.card ι = m → E.StructuralData g c → E.StructuralData g z →
      ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.StructuralData (F^[m] g) (fun k => ∑ i, ℓ k i * z i) ∧
        AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
        ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) from
    key _ g ι z rfl hc hz
  intro m
  induction m with
  | zero =>
    intro g ι _ z hcard hc hz
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    exact independent_family_base_case E (hIterate 0 g) hz algebraicIndependent_empty_type
  | succ m ih =>
    intro g ι _ z hcard hc hz
    by_cases hi : AlgebraicIndependent (gen c) z
    · exact independent_family_base_case E (hIterate _ g) hz hi
    have hNonzero : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨j⟩ := hNonzero
    obtain ⟨n, hn, hj⟩ := step g γ ι c z j hc hz hi
    let z' : {i // i ≠ j} → E.K := fun i => z i - (n i : E.K) * z j
    have hCardCast : Fintype.card {i // i ≠ j} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      simp
    have hc' : E.StructuralData (F g) c := graded_family_mono6 E (hle g) hc
    have hz' : E.StructuralData (F g) z' :=
      ⟨hz.1.trans (hle g), (Fintype.card_subtype_le _).trans (hz.2.1.trans (hle g)), fun i => (hn i).2⟩
    obtain ⟨r, scaledForm, hFrameCond, hind, hint⟩ := ih (F g) {i // i ≠ j} z' hCardCast hc' hz'
    let ℓ : Fin r → ι → ℤ := fun k i =>
      if h : i = j then -∑ i' : {i // i ≠ j}, scaledForm k i' * (n i' : ℤ) else scaledForm k ⟨i, h⟩
    have hSumEq47 : (fun k => ∑ i, (ℓ k i : E.K) * z i) = fun k => ∑ i, (scaledForm k i : E.K) * z' i := by
      funext k
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
      simp only [ℓ, z', ↓reduceDIte]
      have : ∀ i : {i // i ≠ j}, (if h : (i : ι) = j then -∑ i' : {i // i ≠ j}, scaledForm k i' * (n i' : ℤ)
          else scaledForm k ⟨i, h⟩) = scaledForm k i := fun i => by simp [i.2]
      simp only [this]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib]
      have e : ∑ x : {i // i ≠ j}, (scaledForm k x : E.K) * ((n x : E.K) * z j) =
          (∑ x : {i // i ≠ j}, (scaledForm k x : E.K) * (n x : E.K)) * z j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      ring
    refine ⟨r, ℓ, ?_, ?_, ?_⟩
    · rw [hSumEq47, Function.iterate_succ_apply]
      exact hFrameCond
    · rw [hSumEq47]
      exact hind
    · rw [hSumEq47]
      set A := Algebra.adjoin (gen c) (Set.range fun k => ∑ i, (scaledForm k i : E.K) * z' i)
      have hValMem2 : IsIntegral A (z j) := by
        refine is_integral_trans_of_forall_mem (T := Algebra.adjoin (gen c) (Set.range z')) ?_ hj
        intro y hy
        have hle' : Algebra.adjoin (gen c) (Set.range z') ≤ (integralClosure A E.K).restrictScalars (gen c) := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨i, rfl⟩
          exact (mem_integralClosure_iff A E.K).2 (hint i)
        exact (mem_integralClosure_iff A E.K).1 (hle' hy)
      intro i
      by_cases hij : i = j
      · subst hij
        exact hValMem2
      · have hzi : z i = z' ⟨i, hij⟩ + (n i : E.K) * z j := by simp [z']
        rw [hzi]
        refine (hint ⟨i, hij⟩).add (IsIntegral.mul ?_ hValMem2)
        simpa using isIntegral_algebraMap (R := A) (A := E.K) (x := (n i : A))

end ArithmeticCore.V.Vojta.Size2
