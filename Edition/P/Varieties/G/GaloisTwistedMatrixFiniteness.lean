/- Reading edition
Shows that matrices twisted by Galois automorphisms within a finite group have algebraic
entry ratios of bounded degree, leaving finitely many classes up to scaling and rational
change.
-/

import P.Hypersurfaces.M.MatrixCocycleDescentFiniteness
set_option autoImplicit false

namespace ProjectiveVarieties2.D.Descent9
open Matrix SmoothHypersurfaces2.MatrixCocycleDescent
variable {n : ℕ} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A : Subgroup (GL (Fin n) Ω)} [Finite A]

theorem norm2 (g : GL (Fin n) Ω) : ∃ μ ≠ (0 : Ω), ∀ _ : Fin n, ∃ i j, μ = g.val i j := by
  rcases isEmpty_or_nonempty (Fin n) with e | ⟨⟨i⟩⟩
  · exact ⟨1, one_ne_zero, e.elim⟩
  obtain ⟨j, z⟩ := not_forall.1 fun z => GeneralLinearGroup.det_ne_zero g (det_eq_zero_of_row_eq_zero i z)
  exact ⟨_, z, fun _ => ⟨i, j, rfl⟩⟩

theorem embed2 {g : Matrix (Fin n) (Fin n) Ω} {σ : Ω ≃ₐ[K] Ω} {ζ : Ω} (e : g.map σ = ζ • g) (i j i' j' : Fin n) : σ (g i j / g i' j') = g i j / g i' j' := by
  have k : ∀ i j, σ (g i j) = ζ * g i j := congrFun₂ e
  by_cases z : g i' j' = 0
  · rw [z, div_zero, map_zero]
  · rw [map_div₀, k, k, mul_div_mul_left _ _ (left_ne_zero_of_mul ((k i' j').symm.trans_ne ((map_ne_zero σ).2 z)))]

variable [IsGalois K Ω]
theorem indexWeight {g : GL (Fin n) Ω} (c : ∀ σ : Ω ≃ₐ[K] Ω, galoisActionGL σ g * g⁻¹ ∈ A) (i j i' j' : Fin n) : (minpoly K (g.val i j / g.val i' j')).natDegree ≤ Nat.card A := by
  rw [← Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K _) (Normal.splits inferInstance (g.val i j / g.val i' j')), ← Nat.card_eq_fintype_card]
  refine (Nat.card_mono (Set.finite_range fun a : A => (a.1 * g).val i j / (a.1 * g).val i' j') fun y m => ?_).trans (Finite.card_range_le _)
  obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (g.val i j / g.val i' j')) (Polynomial.aeval_eq_zero_of_mem_rootSet m)
  exact ⟨⟨_, c σ⟩, (congrArg (fun u : GL (Fin n) Ω => u.val i j / u.val i' j') (inv_mul_cancel_right _ g)).trans (map_div₀ σ _ _).symm⟩

theorem fin {ι : Type} (S : Set ι) (g : ι → GL (Fin n) Ω) (c : ∀ F ∈ S, ∀ σ : Ω ≃ₐ[K] Ω, galoisActionGL σ (g F) * (g F)⁻¹ ∈ A) (M : IntermediateField K Ω) [FiniteDimensional K M]
    (h : ∀ F ∈ S, ∀ i j i' j', (g F).val i j / (g F).val i' j' ∈ M) :
    ∃ s ⊆ S, s.Finite ∧ ∀ F ∈ S, ∃ F₀ ∈ s, ∃ (γ : GL (Fin n) K) (μ : Ω), (g F).val = (g F₀).val * μ • γ.val.map (algebraMap K Ω) := by
  obtain ⟨r, hr⟩ : ∃ r : (M →ₐ[K] Ω) → Ω ≃ₐ[K] Ω, ∀ σ : Ω ≃ₐ[K] Ω, ∃ φ, ∀ y ∈ M, r φ y = σ y :=
    ⟨Function.invFun fun σ : Ω ≃ₐ[K] Ω => σ.toAlgHom.comp M.val, fun σ => ⟨_, fun y m =>
      DFunLike.congr_fun (Function.invFun_eq (f := fun σ : Ω ≃ₐ[K] Ω => σ.toAlgHom.comp M.val) ⟨σ, rfl⟩) ⟨y, m⟩⟩⟩
  have sc : ∀ σ τ : Ω ≃ₐ[K] Ω, (∀ y ∈ M, τ y = σ y) → ∀ F ∈ S, ∃ l : Ω, (galoisActionGL σ (g F)).val = l • (galoisActionGL τ (g F)).val := fun σ τ q F m => by
    obtain ⟨μ, hNeZero66, e⟩ := norm2 (g F)
    refine ⟨σ μ / τ μ, Matrix.ext fun i j => ?_⟩
    obtain ⟨i', j', rfl⟩ := e i
    show σ _ = _ * τ _
    rw [div_mul_comm, ← map_div₀, q _ (h F m i j i' j'), ← map_mul, div_mul_cancel₀ _ hNeZero66]
  obtain ⟨s, l, b⟩ := Set.exists_subset_bijOn S fun F φ => galoisActionGL (r φ) (g F) * (g F)⁻¹
  refine ⟨s, l, b.finite_iff_finite.2 ((Set.Finite.pi' fun _ => (Set.toFinite (A : Set (GL (Fin n) Ω)))).subset ?_), fun F m => ?_⟩
  · rintro _ ⟨F, m, rfl⟩ φ
    exact c F m _
  obtain ⟨F₀, m₀, e⟩ := b.surjOn ⟨F, m, rfl⟩
  obtain ⟨x, ex⟩ : ∃ x, g F = g F₀ * x := ⟨_, (mul_inv_cancel_left (g F₀) (g F)).symm⟩
  have k : ∀ σ : Ω ≃ₐ[K] Ω, ∃ ζ : Ω, x.val.map σ = ζ • x.val := fun σ => by
    obtain ⟨φ, q⟩ := hr σ
    have t : galoisActionGL (r φ) (g F₀) * (g F₀)⁻¹ = galoisActionGL (r φ) (g F) * (g F)⁻¹ := congrFun e φ
    obtain ⟨a, hFactorEq2⟩ := sc σ _ q F m
    obtain ⟨a', ea'⟩ := sc _ σ (fun y m => (q y m).symm) F₀ (l m₀)
    rw [← eq_mul_inv_iff_mul_eq.1 t, ex, map_mul, mul_assoc, inv_mul_cancel_left, Units.val_mul, Units.val_mul, ea', smul_mul_assoc, smul_smul, ← mul_smul_comm] at hFactorEq2
    exact ⟨a * a', (galoisActionGL σ (g F₀)).isUnit.mul_left_cancel hFactorEq2⟩
  obtain ⟨μ, hNeZero66, hSumEq11⟩ := norm2 x
  choose γ hγ using fun i j => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (x.val i j / μ)).2 fun σ => by
    obtain ⟨i', j', rfl⟩ := hSumEq11 i
    exact (k σ).elim fun ζ q => embed2 q i j i' j'
  have y : μ • (algebraMap K Ω).mapMatrix (of γ) = x.val := Matrix.ext fun i j => (congrArg (μ * ·) (hγ i j)).trans (mul_div_cancel₀ _ hNeZero66)
  refine ⟨F₀, m₀, .mkOfDetNeZero (of γ) fun z => GeneralLinearGroup.det_ne_zero x (by rw [← y, det_smul, ← RingHom.map_det, z, map_zero, mul_zero]), μ, ?_⟩
  exact (congrArg Units.val ex).trans (congrArg ((g F₀).val * ·) y.symm)
end ProjectiveVarieties2.D.Descent9
