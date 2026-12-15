/- Reading edition
Constructs points from rational algebra homomorphisms, verifies their values on the source
subalgebra and combines covering, bound, series and counting hypotheses.
-/

module
public import P.Vojta.L.LogFormChartsAndHeightApplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.importedCharts
open StatementData NumberField Height Real Module

def pointOfAlgHom {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) : RationalPoint2 K F where
  A := A.toSubring
  φ :=
    { toFun := fun y => φ ⟨y.1, y.2⟩
      map_one' := by first | exact map_one φ | (convert map_one φ using 2)
      map_mul' := fun y y' => by first | exact map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2)
      map_zero' := by first | exact map_zero φ | (convert map_zero φ using 2)
      map_add' := fun y y' => by first | exact map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2) }

theorem point_of_alg_hom_val {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) {y : K} (hy : y ∈ A) : (pointOfAlgHom φ).val y = φ ⟨y, hy⟩ := by
  unfold RationalPoint2.val
  split_ifs with h
  · rfl
  · exact absurd hy h

theorem form_estimates_of_cover_and_count : SpecializationFromChartEstimates := by
  intro hcover hbounds hSeries hCount 𝒟 err frame P m k N f hf hfNeZero2 ε hε
  classical
  obtain ⟨cast_val_of_dvd⟩ := hcover P m k N f hf
  obtain ⟨n, R, u, G, hR, hu, hIndexJ, hb⟩ := hbounds P m k N f hfNeZero2 cast_val_of_dvd
  have hε' : 0 < ε / (m + 1) := by positivity
  obtain ⟨G', hG'⟩ := frame P (Fin n) u hu hIndexJ (ε / (m + 1)) hε'
  let t : Finset P.K := Finset.univ.image P.x ∪ Finset.univ.image f ∪ G ∪ G'
  let U : P.SpecializationModel f :=
    { A := Algebra.adjoin ℚ (t : Set P.K)
      fg := ⟨t, rfl⟩
      mapped_mem_singleton_field := fun i => Algebra.subset_adjoin (by simp [t])
      adjoinMem := fun i => Algebra.subset_adjoin (by simp [t]) }
  refine ⟨U, fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG' d hd
  refine ⟨C, (m + 2) * Real.log R, ?_⟩
  intro F _ _ hF φ
  let z : RationalPoint2 P.K F := pointOfAlgHom φ
  have hVal2 : ∀ (y : P.K) (hy : y ∈ U.A), z.val y = φ ⟨y, hy⟩ := fun y hy => point_of_alg_hom_val φ hy
  have hAnalyticAux : ∀ y ∈ t, y ∈ z.A := fun y hy =>
    (Algebra.subset_adjoin (Finset.mem_coe.2 hy) : y ∈ Algebra.adjoin ℚ (t : Set P.K))
  have hG : ∀ g ∈ G, g ∈ z.A := fun g hg => hAnalyticAux g (by simp [t, hg])
  have hGPrimeMem : ∀ g ∈ G', g ∈ z.A := fun g hg => hAnalyticAux g (by simp [t, hg])
  have hQ : ∀ q : ℚ, (q : P.K) ∈ z.A := fun q => by
    first
      | exact (U.A.algebraMap_mem q : _)
      | simpa using U.A.algebraMap_mem q
      | exact (by simpa [cast_eq_algebraMap] using U.A.algebraMap_mem q : (q : P.K) ∈ U.A)
  obtain ⟨hy0, hJ7, huZ, hg, archChart, hLoc2, hloc⟩ := hb F z hG
  have hfin := (hCount P F (fun b => z.val (P.x b))).2.2 hg
  have hStepError := (hCount P F (fun b => z.val (P.x b))).1
  have hx0 : (fun b => z.val (P.x b)) ≠ 0 := by
    intro h
    have h0 : z.val (P.x 0) = 0 := congrFun h 0
    have h1 : (⟨P.x 0, U.mapped_mem_singleton_field 0⟩ : U.A) = 1 := Subtype.ext P.x_zero
    rw [hVal2 _ (U.mapped_mem_singleton_field 0), h1, map_one] at h0
    exact one_ne_zero h0
  have hsum := hSeries F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i))
    (fun b => z.val (P.x b)) (fun a => z.val (P.logJacobian2 (u a))) (fun a i => z.val (u a i))
    (IsBadFinitePlace P fun b => z.val (P.x b)) archChart hLoc2 hR hy0 hx0 hJ7 huZ hfin hloc
  have hframe : ∀ l : Fin m, placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i))
      (archChart l) (hLoc2 l) ≤ ε / (m + 1) * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|) :=
    fun l => hC F hF z hGPrimeMem hQ (archChart l) (hLoc2 l)
  have hS : ∑ l : Fin m, placeLogSum (fun β => z.val (P.logJacobian2 (u β))) (fun β i => z.val (u β i))
      (archChart l) (hLoc2 l) ≤ m * (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
        err C (Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
          err C (Real.log |(discr F : ℝ)|)) := Finset.sum_le_sum fun l _ => hframe l
      _ = _ := by
        first
          | rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          | simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
          | (simp; ring)
  have hH : 0 ≤ logHeight (fun i => z.val (P.x i)) := by
    first
      | exact logHeight_nonneg _
      | exact Real.log_nonneg (one_le_mulHeight _)
      | (unfold logHeight; positivity)
  have hm : (m : ℝ) * (ε / (m + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hHAux10 : (m : ℝ) * (ε / (m + 1)) * logHeight (fun i => z.val (P.x i)) ≤
      ε * logHeight (fun i => z.val (P.x i)) := mul_le_mul_of_nonneg_right hm hH
  have hD : (0 : ℝ) < d := by
    rw [← hF]
    first
      | exact_mod_cast Module.finrank_pos
      | exact_mod_cast FiniteDimensional.finrank_pos
  have hdNonneg : (d : ℝ) ≠ 0 := hD.ne'
  rw [hF] at hStepError hsum
  have hScale8 : logHeight (fun i => φ ⟨f i, U.adjoinMem i⟩) = logHeight (fun i => z.val (f i)) := by
    congr 1; funext i; exact (hVal2 _ _).symm
  have ex : logHeight (fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩) = logHeight (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (hVal2 _ _).symm
  have intervalProjection2 : P.truncCount2 (fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩) = P.truncCount2 (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (hVal2 _ _).symm
  show logHeight (fun i => φ ⟨f i, U.adjoinMem i⟩) / d ≤ m * P.truncCount2 (fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩) +
    (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩) / d) +
      (m * (err C (Real.log |(discr F : ℝ)|) / d) + (m + 2) * Real.log R)
  rw [hScale8, ex, intervalProjection2, hStepError, div_le_iff₀ hD]
  calc _ ≤ (m : ℝ) * (∑ᶠ (w) (_ : IsBadFinitePlace P (fun b => z.val (P.x b)) w), logNorm2 w) +
        (k + ε) * logHeight (fun i => z.val (P.x i)) + m * err C (Real.log |(discr F : ℝ)|) +
        (m + 2) * Real.log R * d := by linear_combination hsum + hS + hHAux10
    _ = _ := by
      first
        | (field_simp; ring)
        | field_simp
        | (rw [eq_comm]; field_simp; ring)

end ArithmeticCore.V.importedCharts
