/- Reading edition
Lifts a root of a generating polynomial relation to a specialisation of integral
coordinates whose prescribed integer linear combination equals that root.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates
public import P.Consequences.V.ValuationControlledAlgebraExtension

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.NormalizationToSpecialisation
open MvPolynomial ArithmeticCore.V.Vojta

theorem map_aeval_int {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (x : σ → A) (p : MvPolynomial σ ℤ) :
    k (aeval x p) = aeval (k ∘ x) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem isIntegral_of_le {K : Type} [CommRing K] [Algebra ℚ K] {B S : Subalgebra ℚ K} (h : B ≤ S) {x : K}
    (hx : IsIntegral B x) : IsIntegral S x := by
  obtain ⟨p, hm, hp⟩ := hx
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [Polynomial.eval₂_map]; exact hp⟩

theorem exists_specialisation_with_linear_sum {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
    {r : ℕ} {ι : Type} [Fintype ι] (y : Fin r → K) (hy : AlgebraicIndependent ℚ y) (w : ι → K)
    (hw : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (w i)) (t : ι → ℤ) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) P = 0)
    (hgen : ∀ Q : MvPolynomial (Option (Fin r)) ℚ,
      aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) Q = 0 → P ∣ Q)
    (y' : Fin r → L) (α : L) (hα : aeval (fun o : Option (Fin r) => o.elim α y') P = 0) :
    ∃ v : ι → L, Specialises2 (Sum.elim y w) (Sum.elim y' v) ∧ ∑ i, (t i : L) * v i = α := by
  classical
  set u : K := ∑ i, (t i : K) * w i with huDef
  let chart_reciprocal_coord : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] K := aeval fun o => o.elim u y
  let evalHom7 : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] L := aeval fun o => o.elim α y'
  have hKer : ∀ p, chart_reciprocal_coord p = 0 → evalHom7 p = 0 := fun p hp => by
    obtain ⟨q, rfl⟩ := hgen p hp
    rw [map_mul, show evalHom7 P = 0 from hα, zero_mul]
  let S0 : Subalgebra ℚ K := chart_reciprocal_coord.range
  let f : MvPolynomial (Option (Fin r)) ℚ →+* S0 := chart_reciprocal_coord.rangeRestrict.toRingHom
  have hf : Function.Surjective f := chart_reciprocal_coord.rangeRestrict_surjective
  let evalLift : S0 →+* L := RingHom.liftOfSurjective f hf ⟨evalHom7.toRingHom, fun p hp =>
    RingHom.mem_ker.mpr (hKer p (by simpa [f] using congrArg Subtype.val (RingHom.mem_ker.mp hp)))⟩
  have hEvalAux19 : ∀ p, evalLift (f p) = evalHom7 p := fun p => RingHom.liftOfSurjective_comp_apply f hf _ p
  let S1 : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range (Sum.elim y w))
  have hyMemBase : ∀ k, y k ∈ S0 := fun k => ⟨X (some k), by simp [chart_reciprocal_coord]⟩
  have huMemExtension : u ∈ S1 := Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩)
  have hBaseLe8 : S0 ≤ S1 := by
    rintro _ ⟨p, rfl⟩
    change chart_reciprocal_coord p ∈ S1
    induction p using MvPolynomial.induction_on with
    | C a => simpa [chart_reciprocal_coord] using S1.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S1.add_mem hp hq
    | mul_X p o hp =>
      rw [map_mul]
      refine S1.mul_mem hp ?_
      cases o with
      | none => rw [show chart_reciprocal_coord (X none) = u by simp [chart_reciprocal_coord]]; exact huMemExtension
      | some k => rw [show chart_reciprocal_coord (X (some k)) =
          y k by simp [chart_reciprocal_coord]]; exact Algebra.subset_adjoin ⟨Sum.inl k, rfl⟩
  letI : Algebra S0 S1 := (Subalgebra.inclusion hBaseLe8).toRingHom.toAlgebra
  let χ : S1 →ₐ[S0] K := { toRingHom := S1.val.toRingHom, commutes' := fun _ => rfl }
  have hAdjoinLeBase : Algebra.adjoin ℚ (Set.range y) ≤ S0 := Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact hyMemBase k)
  have hRegularity : ∀ s : S1, IsIntegral S0 (s : K) := by
    have hle : S1 ≤ (integralClosure S0 K).restrictScalars ℚ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
      cases j with
      | inl k => exact isIntegral_algebraMap (R := S0) (A := K) (x := ⟨y k, hyMemBase k⟩)
      | inr i => exact isIntegral_of_le hAdjoinLeBase (hw i)
    intro s
    have := hle s.2
    rwa [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at this
  obtain ⟨ψ, hψ, -⟩ := ValuationControlledExtension.extend2 (R := S0) (S := S1) (F := K) (L := L) Subtype.val_injective χ 1
    one_ne_zero (fun s => ⟨0, by rw [pow_zero, one_smul]; exact hRegularity s⟩) evalLift (by rw [map_one]; exact one_ne_zero)
  have hRestrictEq10 : ∀ s : S0, ψ (Subalgebra.inclusion hBaseLe8 s) = evalLift s := fun s => RingHom.congr_fun hψ s
  let coneGenerators : Fin r ⊕ ι → S1 := fun j => ⟨Sum.elim y w j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let v : ι → L := fun i => ψ (coneGenerators (Sum.inr i))
  have hgy : ∀ k, ψ (coneGenerators (Sum.inl k)) = y' k := fun k => by
    have : coneGenerators (Sum.inl k) = Subalgebra.inclusion hBaseLe8 (f (X (some k))) :=
        Subtype.ext (by simp [coneGenerators, f, chart_reciprocal_coord])
    rw [this, hRestrictEq10, hEvalAux19]
    simp [evalHom7]
  have hgu : ψ ⟨u, huMemExtension⟩ = α := by
    have : (⟨u, huMemExtension⟩ : S1) = Subalgebra.inclusion hBaseLe8 (f (X none)) := Subtype.ext (by simp [f, chart_reciprocal_coord])
    rw [this, hRestrictEq10, hEvalAux19]
    simp [evalHom7]
  have hcomp : ψ ∘ coneGenerators = Sum.elim y' v := by
    funext j
    cases j with
    | inl k => exact hgy k
    | inr i => rfl
  refine ⟨v, fun F hF => ?_, ?_⟩
  · have h1 : ((aeval coneGenerators F : S1) : K) = 0 := by
      rw [← hF]
      exact map_aeval_int S1.val.toRingHom coneGenerators F
    have h0 : aeval coneGenerators F = 0 := Subtype.ext h1
    calc aeval (Sum.elim y' v) F = aeval (ψ ∘ coneGenerators) F := by rw [hcomp]
      _ = ψ (aeval coneGenerators F) := (map_aeval_int ψ coneGenerators F).symm
      _ = 0 := by rw [h0, map_zero]
  · have hsum : (∑ i, (t i : S1) * coneGenerators (Sum.inr i)) = ⟨u, huMemExtension⟩ := Subtype.ext (by simp [coneGenerators, u])
    calc ∑ i, (t i : L) * v i = ψ (∑ i, (t i : S1) * coneGenerators (Sum.inr i)) := by simp [v, map_sum]
      _ = α := by rw [hsum, hgu]

end ArithmeticResults.LogCotangent2.NormalizationToSpecialisation
