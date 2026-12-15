/- Reading edition
Shows two-variable polynomial values lie in generated subrings and that denominators clear
by powers of one element, then proves the bounded fibers property from the free
coordinates bundle.
-/

import P.Arithmetic.F.FinitelyDeterminedSubringProperties
import P.Arithmetic.B.BaseChangeOfGeneratedSubrings

namespace ArithmeticCore.Pipeline
open coordinateData.V Polynomial TensorProduct
open scoped Classical Polynomial.Bivariate

namespace BoundedFibers
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem val_mem_gen_of_coeff_mem2 {R : Subring K} (c : GaussianRayAgreement K L m) {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) :
    c.val p ∈ gen R {c.φ, c.z} := by
  rw [GaussianRayAgreement.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem (mem_gen_of_mem (by simp)) _)
  rw [Algebra.smul_def]
  exact mul_mem (algebraMap_mem_gen (hp i j)) (pow_mem (mem_gen_of_mem (by simp)) _)

theorem exists_pow_mul_mem_gen {R : Subring K} {s t : Set L} {h : L} (hh : h ∈ gen R s)
    (ht : ∀ y ∈ t, ∃ n : ℕ, h ^ n * y ∈ gen R s) : ∀ y ∈ gen R t, ∃ n : ℕ, h ^ n * y ∈ gen R s := by
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨0, by simpa using algebraMap_mem_gen ha⟩
    · exact ht x hx
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert add_mem (mul_mem (pow_mem hh k) hn) (mul_mem (pow_mem hh n) hk) using 1; ring⟩
  | neg x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by simpa using hn⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert mul_mem hn hk using 1; ring⟩

end BoundedFibers
open BoundedFibers

theorem bounded_fibers_of_free_coordinates (h : HypFreeCoordinates) : GeneratedRingDescentAndBaseChange := by
  intro K L _ _ _ _ _ _
  refine ⟨finitely_determined_mem_gen, fun m Q d k Δ => ⟨finitely_determined_datum Q d k Δ, fun R R' G le _ H => ?_⟩⟩
  have part : ∀ b z, mul H (Set.range fun i => Δ.e i / Δ.u b) z = 0 → z = 0 := fun b z hz => by
    obtain ⟨β, hβ, e⟩ := G.cover b
    have l : ∀ c ∈ Δ.toImportedCharts b, gen R {c.φ, c.z} ≤ Δ.ring R b := fun c hc => by
      obtain ⟨e, -, hz, -⟩ := G.chart2 b c hc
      exact gen_le_iff.2 ⟨fun _ => algebraMap_mem_gen, Set.pair_subset (e ▸ (G.mem b).2) hz⟩
    have hh : ∀ c ∈ Δ.toImportedCharts b, c.val c.h ∈ Δ.ring R b := fun c hc =>
      l c hc (val_mem_gen_of_coeff_mem2 c fun i j => ((G.chart2 b c hc).2.1.coeff i j).2)
    refine eq_zero_of_partition_unity_annihilated (Δ.toImportedCharts b).attach (fun c => 1 ⊗ₜ ⟨β c, hβ c⟩) (fun c => 1 ⊗ₜ ⟨_, hh c c.2⟩) ?_ z ?_
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [← tmul_sum, Algebra.TensorProduct.one_def]
      congr 1
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e, ← Finset.sum_attach (Δ.toImportedCharts b)]
      rfl
    · rintro ⟨c, hc⟩ -
      obtain ⟨-, g, -, he, -⟩ := G.chart2 b c hc
      obtain ⟨-, -, -, f, f'⟩ := h.transfer19 K L m Q R c g
      exact (mul_injective_transfer_of_localization H (t := {c.φ, c.z, (c.val c.h)⁻¹}) (gen_le_iff.2 ⟨fun _ => algebraMap_mem_gen, Set.range_subset_iff.2 he⟩)
        ⟨_, hh c hc⟩ g.ne (mem_gen_of_mem (by simp)) fun y hy => ((f y).1 hy).imp fun _ a => l c hc a).1
        ((tensor_gen_equiv_iff_mul_injective H _).1 (f' R' le H)) z hz
  rintro s (rfl | rfl | rfl) <;> rw [tensor_gen_equiv_iff_mul_injective H]
  · exact part false
  · exact part true
  · have hAtZero3 : Δ.f ≠ 0 := fun e => G.tr (e ▸ isAlgebraic_zero)
    have l : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2) := fun b =>
      gen_mono le_rfl (Set.range_subset_iff.2 fun i => ⟨(i, b), rfl⟩)
    refine (mul_injective_transfer_of_localization H (l false) ⟨Δ.f, (G.mem false).2⟩ hAtZero3 (l true (G.mem true).2)
      (exists_pow_mul_mem_gen (G.mem false).2 ?_)).2 (part false)
    rintro _ ⟨⟨i, _ | _⟩, rfl⟩
    · exact ⟨0, mem_gen_of_mem ⟨i, by simp⟩⟩
    · refine ⟨2, mem_gen_of_mem ⟨i, ?_⟩⟩
      change Δ.e i / Δ.η = Δ.f ^ 2 * (Δ.e i / (Δ.η * Δ.f ^ 2))
      rw [← div_div, mul_div_cancel₀ _ (pow_ne_zero 2 hAtZero3)]

end ArithmeticCore.Pipeline
