/- Reading edition
Constructs a common denominator from a monic pole and bounded marked values that puts the
transformed polar form in the span of products of derivatives.
-/

import P.GeometricBounds.D.DifferentialHeightReductionFramework

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalGermData

variable {F E : Type} [Field F] [Field E] [Algebra F E]

private lemma algebraMap_laurent_self_eq_C (e : E) : algebraMap E E⸨X⸩ e = HahnSeries.C e := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]; rfl

private lemma algebraMap_laurent_tower2 (x : F) :
    algebraMap F E⸨X⸩ x = algebraMap E E⸨X⸩ (algebraMap F E x) := by
  rw [algebraMap_laurent_self_eq_C, HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C,
    PowerSeries.algebraMap_apply]

private lemma map_mem_span_adjoin_image {A : Subalgebra F F⸨X⸩} {ι : A →ₐ[F] E⸨X⸩} {Ψ : F⸨X⸩ →+* E⸨X⸩}
    (hΨ : ∀ b : A, Ψ b.1 = ι b) {S : Set F⸨X⸩} {x : F⸨X⸩} (hx : x ∈ Submodule.span A S) :
    Ψ x ∈ Submodule.span (Algebra.adjoin E (Set.range ι)) (Ψ '' S) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have ha : ι a ∈ Algebra.adjoin E (Set.range ι) := Algebra.subset_adjoin ⟨a, rfl⟩
    have h : Ψ (a • y) = (⟨ι a, ha⟩ : Algebra.adjoin E (Set.range ι)) • Ψ y := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul, hΨ]
    rw [h]; exact Submodule.smul_mem _ _ hy

theorem pointed_form_disk_of_compatible_data : CommonDenominatorBound2 := by
  intro F E _ _ _ g n m A χ v ι μ η hD hη
  obtain ⟨hμ, hValEq, hk⟩ := hD
  refine ⟨⟨hμ, hValEq, fun k hk' => ?_⟩, ?_⟩
  · obtain ⟨c, f, rfl, ho, hl, hWitness, -⟩ := hk k hk'
    refine ⟨_, ?_, ho, hl, hWitness⟩
    refine Submodule.finsuppSum_mem _ _ _ _ fun a _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
  obtain ⟨c, y, rfl, ho, hl, hWitness, hχ⟩ := hk (2 * g) ⟨le_rfl, by omega⟩
  obtain ⟨-, N, hN⟩ := hη
  set R := Algebra.adjoin E (Set.range ι)
  have hIota4 : ∀ a : A, ι a ∈ R := fun a => Algebra.subset_adjoin ⟨a, rfl⟩
  let ιR : A → R := fun a => ⟨ι a, hIota4 a⟩
  let d : Fin n → A → A := fun i a => a - algebraMap F A (χ i a)
  have hd : ∀ i a, χ i (d i a) = 0 := fun i a => by simp [d]
  let G : Finset (Fin n) → Set R := fun s => {r | ∃ b : A, (∀ i ∈ s, χ i b = 0) ∧ (r : E⸨X⸩) = ι b}
  have hProdBound : ∀ s : Finset (Fin n),
      ∏ i ∈ s, (c.sum fun a e => e • ιR (d i a)) ∈ Ideal.span (G s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact Ideal.subset_span ⟨1, by simp, by simp⟩
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hx : (c.sum fun a e => e • ιR (d i a)) ∈ Ideal.span (G {i}) :=
        Submodule.finsuppSum_mem _ _ _ _ fun a _ =>
          Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨d i a, by simp [hd], rfl⟩)
      have hmul := Ideal.mul_mem_mul hx ih
      rw [Ideal.span_mul_span] at hmul
      refine Ideal.span_mono ?_ hmul
      rintro _ ⟨u, ⟨b, hb, hu⟩, w, ⟨b', hb', hw⟩, rfl⟩
      refine ⟨b * b', fun j hj => ?_, by simp [hu, hw]⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp [hb j (Finset.mem_singleton_self j)]
      · simp [hb' j hj]
  let H : Ideal R := Ideal.span ((· ^ N) '' G Finset.univ)
  have hMemRadical : Ideal.span (G Finset.univ) ≤ H.radical :=
    Ideal.span_le.2 fun r hr => ⟨N, Ideal.subset_span ⟨r, hr, rfl⟩⟩
  obtain ⟨K, hK⟩ := hMemRadical (hProdBound Finset.univ)
  refine ⟨_, fun i => c.sum fun a e => e * algebraMap F E (χ i a), K, ?_, fun j => hWitness j, hχ, fun Ψ hΨ => ?_⟩
  · refine ⟨?_, fun j hj => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hj)⟩
    rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]
  have hPrime6 : ((∏ i, (c.sum fun a e => e • ιR (d i a)) : R) : E⸨X⸩) = ∏ i, ((c.sum fun a e => e • ι a) -
      algebraMap E E⸨X⸩ (c.sum fun a e => e * algebraMap F E (χ i a))) := by
    rw [← Subalgebra.val_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_finsuppSum, map_finsuppSum, ← Finsupp.sum_sub]
    refine Finsupp.sum_congr fun a _ => ?_
    simp only [d, ιR, Subalgebra.val_apply, map_sub, AlgHom.commutes]
    rw [Algebra.smul_def (A := R), Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subtype.coe_mk,
      algebraMap_laurent_tower2 (F := F) (E := E) (χ i a), mul_sub, ← map_mul]
    rw [algebraMap_laurent_self_eq_C (c a), HahnSeries.C_mul_eq_smul]
  have hH : H ≤ (Submodule.span R (Set.range fun b : Fin m → A =>
      ∏ i, Ψ (LaurentSeries.derivative F (b i).1))).colon {Ψ η} := by
    rw [Ideal.span_le]
    rintro _ ⟨r, ⟨b, hb, hr⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton]
    have h : r ^ N • Ψ η = Ψ (b.1 ^ N * η) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow, hΨ, SubmonoidClass.coe_pow, hr]
    rw [h]
    refine Submodule.span_mono ?_ (map_mem_span_adjoin_image hΨ (hN b fun i => hb i (Finset.mem_univ i)))
    rintro _ ⟨_, ⟨b', rfl⟩, rfl⟩
    exact ⟨b', by simp [map_prod]⟩
  have h := Submodule.mem_colon_singleton.1 (hH hK)
  rwa [Subalgebra.smul_def, smul_eq_mul, SubmonoidClass.coe_pow, hPrime6] at h

end ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
