/- Reading edition
Builds a ring map into a pair ring from a twisted derivation, shows the first projection
has nilpotent kernel, and deduces twisted derivations extend along formally smooth
algebras.
-/

module

public import P.AbelianHeights.A.AlgebraicInputStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

variable {p : ℕ} {V K : Type} [CommRing V] [CommRing K] {first : V →+* K} {second : V → K}
  {ε : K}

private theorem first_ofBijective_symm (hbij : Function.Bijective fun v => (first v, second v)) (x : K × K) :
    first ((Equiv.ofBijective _ hbij).symm x) = x.1 :=
  congrArg Prod.fst ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem second_ofBijective_symm (hbij : Function.Bijective fun v => (first v, second v))
    (x : K × K) : second ((Equiv.ofBijective _ hbij).symm x) = x.2 :=
  congrArg Prod.snd ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem ext_of_first_second (hbij : Function.Bijective fun v => (first v, second v))
    {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
  hbij.1 (Prod.ext h₁ h₂)

private noncomputable def pDerivationLift (hV : IsPDerivation p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : IsPDerivation p π ε δ) : B →+* V where
  toFun b := (Equiv.ofBijective _ hbij).symm (π b, δ b)
  map_one' := ext_of_first_second hbij (by simp [first_ofBijective_symm])
    (by rw [second_ofBijective_symm hbij, hV.map_one2, hδ.map_one2])
  map_mul' a b := ext_of_first_second hbij (by simp [first_ofBijective_symm])
    (by simp only [second_ofBijective_symm, hV.map_mul, hδ.map_mul, first_ofBijective_symm])
  map_zero' := ext_of_first_second hbij (by simp [first_ofBijective_symm])
    (by rw [second_ofBijective_symm hbij, hV.map_zero5, hδ.map_zero5])
  map_add' a b := ext_of_first_second hbij (by simp [first_ofBijective_symm])
    (by simp only [second_ofBijective_symm, hV.map_add, hδ.map_add, first_ofBijective_symm, map_add])

private theorem first_jetsAlgHom (hV : IsPDerivation p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : IsPDerivation p π ε δ) (b : B) :
    first (pDerivationLift hV hbij π δ hδ b) = π b :=
  first_ofBijective_symm hbij _

private theorem second_jetsAlgHom (hV : IsPDerivation p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : IsPDerivation p π ε δ) (b : B) :
    second (pDerivationLift hV hbij π δ hδ b) = δ b :=
  second_ofBijective_symm hbij _

private theorem ker_first_isNilpotent [Fact p.Prime] (hV : IsPDerivation p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) : IsNilpotent (RingHom.ker first) := by
  refine ⟨2, le_bot_iff.1 ?_⟩
  rw [sq, Ideal.mul_le]
  intro v hvKer w hw
  rw [RingHom.mem_ker] at hvKer hw
  refine (Submodule.mem_bot _).2 (ext_of_first_second hbij ?_ ?_)
  · rw [map_mul, hvKer, zero_mul, map_zero]
  · rw [hV.map_mul, hvKer, hw, zero_pow (Fact.out : p.Prime).ne_zero, hV.map_zero5]
    ring

theorem twisted_derivation_extends_formally_smooth : SmoothLiftReduction := by
  intro hSplit p _ B A K _ _ _ _ _ _ π ε δ hδ
  obtain ⟨V, _, first, second, hV, hbij⟩ := hSplit p K ε
  let := (pDerivationLift hV hbij _ δ hδ).toAlgebra
  let := (π.comp (algebraMap B A)).toAlgebra
  let f : A →ₐ[B] K := { π with commutes' := fun _ => rfl }
  let g : V →ₐ[B] K := { first with commutes' := first_jetsAlgHom hV hbij _ δ hδ }
  have hg : Function.Surjective g := fun k =>
    ⟨(Equiv.ofBijective _ hbij).symm (k, 0), first_ofBijective_symm hbij _⟩
  let L := Algebra.FormallySmooth.liftOfSurjective f g hg (ker_first_isNilpotent hV hbij)
  have hL : first.comp (L : A →+* V) = π :=
    RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply f g hg _)
  exact ⟨fun a => second (L a), hL ▸ hV.comp (L : A →+* V), fun b =>
    (congrArg second (L.commutes b)).trans (second_jetsAlgHom hV hbij _ δ hδ b)⟩

end ArithmeticCore.AbelianHeights2.SlotRelation
