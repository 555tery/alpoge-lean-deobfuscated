/- Reading edition
Shows finiteness and formal unramifiedness transfer back along compatible ring
isomorphisms, then uses this in assembling a discriminant-based reduction result.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace unramified_transfer_assembly

theorem transfer {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (e : R ≃+* R') (ψ : A ≃+* A')
    (h : ∀ r, ψ (algebraMap R A r) = algebraMap R' A' (e r)) :
    (Module.Finite R' A' → Module.Finite R A) ∧
      (Algebra.FormallyUnramified R' A' → Algebra.FormallyUnramified R A) := by
  let : Algebra R R' := e.toRingHom.toAlgebra
  let : Algebra R A' := ((algebraMap R' A').comp e.toRingHom).toAlgebra
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψ' : A ≃ₐ[R] A' := { ψ with commutes' := h }
  have hs : Function.Surjective (algebraMap R R') := e.surjective
  constructor
  · intro _
    have : Module.Finite R R' := Module.Finite.of_surjective (Algebra.linearMap R R') hs
    have : Module.Finite R A' := Module.Finite.trans R' A'
    exact Module.Finite.equiv ψ'.symm.toLinearEquiv
  · intro _
    have : Algebra.FormallyUnramified R R' :=
      Algebra.FormallyUnramified.of_surjective (Algebra.ofId R R') hs
    have : Algebra.FormallyUnramified R A' := Algebra.FormallyUnramified.comp R R' A'
    exact Algebra.FormallyUnramified.of_equiv ψ'.symm

end unramified_transfer_assembly

theorem unramified_transfer_assembly : IntegralPoleDataOfCharts := by
  intro b hFBound hRefinement F K _ _ _ _ g w O j hO hg ht hg0 T I hI hD
  obtain ⟨ι, μ, O', B, hdisc, hOAux, hB, hSpan, hOff2, hfin, huAux⟩ := hD
  have e : O' = O.toSubring := Subring.ext fun a => (hOAux a).trans (hO a).symm
  subst e
  obtain ⟨V, φ, hfoc, hV⟩ := hRefinement F K g w O j hO hg ht hg0 ι μ B hdisc hB hSpan hOff2
  obtain ⟨hClosed4, -, -, -⟩ := hFBound F K g w O j hO hg ht V φ hfoc
  have hreg := (b.place_properties F K g j hg ht).1
  refine ⟨V, φ, hfoc, ?_⟩
  have hmem : ∀ c : integralClosureAdjoin O φ.1, j c.1 ∈ regularOff2 j := fun c =>
    (hreg _).2 ⟨c.1, ((hClosed4 c.1).1 c.2).1, rfl⟩
  have hPreserved2 : ∀ c : integralClosureAdjoin O φ.1, (⟨j c.1, hmem c⟩ : regularOff2 j) ∈ B := fun c =>
    (hV c.1 _ rfl).2 ((hClosed4 c.1).1 c.2).2
  let chart_reciprocal_coord : integralClosureAdjoin O φ.1 →+* B :=
    { toFun := fun c => ⟨⟨j c.1, hmem c⟩, hPreserved2 c⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hinj : Function.Injective chart_reciprocal_coord := fun x y hxy => by
    have := congrArg (fun z : B => z.1.1) hxy
    exact Subtype.ext (j.toRingHom.injective this)
  have hsurj : Function.Surjective chart_reciprocal_coord := by
    intro z
    obtain ⟨f, hf, hfz⟩ := (hreg z.1.1).1 z.1.2
    have hMapAux2 : f ∈ V := (hV f z.1 hfz).1 z.2
    exact ⟨⟨f, (hClosed4 f).2 ⟨hf, hMapAux2⟩⟩, Subtype.ext (Subtype.ext hfz)⟩
  let ψ := RingEquiv.ofBijective chart_reciprocal_coord ⟨hinj, hsurj⟩
  let J : Ideal (integralClosureAdjoin O φ.1) := (I.comap B.val).comap (ψ : integralClosureAdjoin O φ.1 →+* B)
  have hIndexJ : I.comap B.val = J.map (ψ : integralClosureAdjoin O φ.1 →+* B) :=
    (Ideal.map_comap_of_surjective (ψ : integralClosureAdjoin O φ.1 →+* B) ψ.surjective _).symm
  let Q := Ideal.quotientEquiv J (I.comap B.val) ψ hIndexJ
  let e : O ≃+* O.toSubring :=
    { toFun := fun a => ⟨a.1, a.2⟩, invFun := fun a => ⟨a.1, a.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  have hc : ∀ r, Q (algebraMap O _ r) = algebraMap O.toSubring _ (e r) := by
    intro r
    show Q (Ideal.Quotient.mk J (algebraMap O _ r)) =
      Ideal.Quotient.mk (I.comap B.val) (algebraMap O.toSubring B (e r))
    rw [Ideal.quotientEquiv_mk]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    show j (algebraMap F K r.1) = algebraMap F _ r.1
    exact j.commutes r.1
  exact ⟨J, fun c => hI c.1 (ψ c).1 rfl, (unramified_transfer_assembly.transfer e Q hc).1 hfin,
    (unramified_transfer_assembly.transfer e Q hc).2 huAux⟩

end ArithmeticCore.SmoothCurveData
