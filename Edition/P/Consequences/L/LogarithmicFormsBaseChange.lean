/- Reading edition
Defines base change of logarithmic forms along a field homomorphism and proves that
compatible algebra structures preserve evaluations and chart membership.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.Specialization16

variable {k k' : Type} [Field k] [Field k'] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aeval_map_of_compatible (f : k →+* k') {L : Type} [CommRing L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) {n : Type} (x : n → L) (p : MvPolynomial n k) :
    aeval x (map f p) = aeval x p := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext hf

def importedLogForms.baseChange2 (f : k →+* k') (ω : importedLogForms ρ) : importedLogForms fun i => map f (ρ i) where
  M := ω.M
  g := ω.g
  c a b l := map f (ω.c a b l)
  Λ := ω.Λ
  homogeneous a b l := (ω.homogeneous a b l).map f
  unit L _ _ x hx hint b hb l hl := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    exact ω.unit L x (fun i => by rw [← aeval_map_of_compatible f hf]; exact hx i) hint b hb l hl
  linearRelation2 L _ _ x hx hint a b hb := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have h := ω.linearRelation2 L x (fun i => by rw [← aeval_map_of_compatible f hf]; exact hx i) hint a b hb
    simpa only [logValue2, aeval_map_of_compatible f hf] using h
  glue L _ _ x y hxy hint a b b' hb hb' := by
    letI : Algebra k L := ((algebraMap k' L).comp f).toAlgebra
    have hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a := fun _ => rfl
    have ht : IsTangentData ρ x y := ⟨hxy.1, fun i => by
      have h := hxy.2 i
      simp only [pderiv_map, aeval_map_of_compatible f hf] at h
      exact h⟩
    have h := ω.glue L x y ht hint a b b' hb hb'
    simpa only [logValue2, aeval_map_of_compatible f hf] using h

theorem importedLogForms.value_base_change (f : k →+* k') (ω : importedLogForms ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L)
    (D : L → L) : (ω.baseChange2 f).value2 a o x D = ω.value2 a o x D := by
  simp only [importedLogForms.value2, importedLogForms.baseChange2, aeval_map_of_compatible f hf]

theorem importedLogForms.in_chart_base_change_iff (f : k →+* k') (ω : importedLogForms ρ) {L : Type} [Field L] [Algebra k L] [Algebra k' L]
    (hf : ∀ a, algebraMap k' L (f a) = algebraMap k L a) (o : Fin (r + 1)) (x : Fin (r + 1) → L) :
    (ω.baseChange2 f).InChart2 o x ↔ ω.InChart2 o x := by
  simp only [importedLogForms.InChart2, importedLogForms.baseChange2, aeval_map_of_compatible f hf]

end ArithmeticResults.LogCotangent2
