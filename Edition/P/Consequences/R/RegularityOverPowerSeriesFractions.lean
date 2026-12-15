/- Reading edition
Characterizes regularity by a restricted Jacobian determinant and lifts regularity from a
point to a formal solution over the fraction field of power series.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def complementJacobian2 {A : Type} [CommRing A] [Algebra ℤ A] (T : Finset ι) (polys5 : ι → MvPolynomial ι ℤ)
    (x : ι → A) :
    Matrix {i // i ∉ T} {i // i ∉ T} A :=
  Matrix.of fun i l => aeval x (pderiv l.1 (polys5 i.1))

private lemma aeval_comp_ring_hom_int2 {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (φ : A →+* B) (w : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (φ ∘ w) p = φ (aeval w p) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private lemma sum_eq_sum_compl_of_zero_on2 {M : Type} [AddCommMonoid M] (T : Finset ι)
    (f : ι → M) (hf : ∀ l ∈ T, f l = 0) :
    ∑ l, f l = ∑ l : {l // l ∉ T}, f l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f,
    Finset.sum_eq_zero (fun l _ => hf l.1 l.2), zero_add]

private lemma is_regular_system_at_iff {F : Type} [Field F] [Algebra ℤ F] (T : Finset ι)
    (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F) :
    IsRegularSystemAt T polys5 x ↔ (∀ i ∉ T, aeval x (polys5 i) = 0) ∧ (complementJacobian2 T polys5 x).det ≠ 0 := by
  refine and_congr_right fun _ => ⟨fun h hDetAux4 => ?_, fun hDetAux4 v hWitness hs => ?_⟩
  · obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetAux4
    let v : ι → F := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have hWitness : v = 0 := by
      refine h v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
      rw [sum_eq_sum_compl_of_zero_on2 T _ (fun l hl => by simp [v, hl])]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, complementJacobian2, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    exact hu0 (funext fun d => by simpa [v, d.2] using congrFun hWitness d.1)
  · by_contra hNonzero
    let u : {i // i ∉ T} → F := fun d => v d.1
    have hu : (complementJacobian2 T polys5 x).mulVec u = 0 := by
      funext i
      have := hs i.1 i.2
      rw [sum_eq_sum_compl_of_zero_on2 T _ (fun l hl => by simp [hWitness l hl])] at this
      simp only [Matrix.mulVec, dotProduct, complementJacobian2, Matrix.of_apply, Pi.zero_apply, u]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 : u ≠ 0 := by
      intro h0
      refine hNonzero (funext fun l => ?_)
      by_cases hl : l ∈ T
      · exact hWitness l hl
      · exact congrFun h0 ⟨l, hl⟩
    exact hDetAux4 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, hu⟩)

theorem regular_at_formal_fraction_point {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : IsRegularSystemAt T polys5 x) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) :
    IsRegularSystemAt T polys5
      (fun i => algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F)) (w i)) := by
  classical
  set φ := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hW : (fun i => φ (w i)) = φ ∘ w := rfl
  have hx0 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) ∘ w = x := funext hw0
  rw [is_regular_system_at_iff] at hx ⊢
  refine ⟨fun i hi => by rw [hW, aeval_comp_ring_hom_int2, hw i hi, map_zero], ?_⟩
  have hJInv : complementJacobian2 T polys5 (φ ∘ w) = φ.mapMatrix (complementJacobian2 T polys5 w) := by
    ext i l
    simp [complementJacobian2, aeval_comp_ring_hom_int2]
  have hSpanMem2 : (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F).mapMatrix
      (complementJacobian2 T polys5 w) = complementJacobian2 T polys5 x := by
    ext i l
    simp [complementJacobian2, ← hx0, aeval_comp_ring_hom_int2]
  rw [hW, hJInv, ← RingHom.map_det]
  intro h0
  apply hx.2
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  rw [← hSpanMem2, ← RingHom.map_det, hinj (h0.trans (map_zero φ).symm), map_zero]

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
