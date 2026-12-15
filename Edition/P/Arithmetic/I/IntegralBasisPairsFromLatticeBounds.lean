/- Reading edition
Constructs a spanning finitely generated lattice and bounded archimedean norms from basis
estimates, then obtains an integral basis pair with discriminant dependent bounds.
-/

module
public import P.Arithmetic.B.BoundedLatticeBasisMinima
public import P.Arithmetic.R.ReducedBasisAssembly

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain StatementData

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
  {m M : ℕ} {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {b : Fin m → K}

omit [NumberField F] in
private theorem norm_nonneg_of_add_le_smul (hAdd2 : ∀ v s t, N v (s + t) ≤ N v s + N v t)
    (hSmulCompat : ∀ v (a : F) s, N v (a • s) = v a * N v s) (v : InfinitePlace F) (s : K) : 0 ≤ N v s := by
  have h0 : N v 0 = 0 := by simpa using hSmulCompat v 0 s
  have h1 : v (-1 : F) = 1 := by
    show v.1 (-1) = 1
    simp
  have hneg : N v (-s) = N v s := by simpa [h1] using hSmulCompat v (-1) s
  have := hAdd2 v s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

omit [NumberField F] in
private def basisOfBounds (h : BoundedLatticeBasis E Λ N M b) : Basis (Fin m) F E :=
  (Basis.span h.linearIndependent).map (LinearEquiv.ofEq _ _ h.span_eq)

omit [NumberField F] in
private theorem basis_of_bounds_apply (h : BoundedLatticeBasis E Λ N M b) (a : Fin m) :
    (basisOfBounds h a : K) = b a := by
  simp [basisOfBounds, Basis.span_apply]

omit [NumberField F] in
private theorem eq_sum_repr_smul (h : BoundedLatticeBasis E Λ N M b) (s : E) :
    (s : K) = ∑ i, (basisOfBounds h).repr s i • b i := by
  calc (s : K) = ((∑ i, (basisOfBounds h).repr s i • basisOfBounds h i : E) : K) := by
        rw [(basisOfBounds h).sum_repr]
    _ = _ := by simp only [Submodule.coe_sum, Submodule.coe_smul, basis_of_bounds_apply]

private def infinitePlaceNormsOfBounds (h : BoundedLatticeBasis E Λ N M b) (hAdd2 : ∀ v s t, N v (s + t) ≤ N v s + N v t)
    (hSmulCompat : ∀ v (a : F) s, N v (a • s) = v a * N v s) : ReducedBasisEstimates.PlaceNorm F E where
  toFun v s := N v s
  add_le v s t := hAdd2 v s t
  smul v a s := hSmulCompat v a s
  bounded f w := by
    set e := basisOfBounds h
    refine ⟨M * ∑ i, w (f (e i)), fun s => ?_⟩
    have hN := norm_nonneg_of_add_le_smul hAdd2 hSmulCompat w s
    have hf : f s = ∑ i, e.repr s i * f (e i) := by
      conv_lhs => rw [← e.sum_repr s]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    calc w (f s) = w (∑ i, e.repr s i * f (e i)) := by rw [hf]
      _ ≤ ∑ i, w (e.repr s i) * w (f (e i)) := by
          refine (w.1.sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          exact map_mul w.1 _ _
      _ ≤ ∑ i, (M * N w s) * w (f (e i)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [eq_sum_repr_smul h s]
          exact h.abs_le_inv_diag_add w _ i
      _ = (M * ∑ i, w (f (e i))) * N w s := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring

private def restrictedLattice (E : Submodule F K) (Λ : Submodule (𝓞 F) K) : Submodule (𝓞 F) E :=
  Λ.comap (E.subtype.restrictScalars (𝓞 F))

private theorem restricted_lattice_fg (h : BoundedLatticeBasis E Λ N M b) : (restrictedLattice E Λ).FG := by
  set e := basisOfBounds h
  have hM : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  refine (Submodule.fg_span (Set.finite_range fun a => (M : F)⁻¹ • e a)).of_le fun s hs => ?_
  have hLatticeSum : ∑ i, e.repr s i • b i ∈ Λ := eq_sum_repr_smul h s ▸ hs
  choose z hz using h.integral (e.repr s) hLatticeSum
  have hs' : s = ∑ a, z a • ((M : F)⁻¹ • e a) := by
    conv_lhs => rw [← e.sum_repr s]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← algebraMap_smul F (z a), smul_smul]
    congr 1
    have hza : algebraMap (𝓞 F) F (z a) = (M : F) * e.repr s a := hz a
    rw [hza]
    field_simp
  rw [hs']
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

private theorem span_restricted_lattice_eq_top (h : BoundedLatticeBasis E Λ N M b) :
    Submodule.span F (restrictedLattice E Λ : Set E) = ⊤ := by
  set e := basisOfBounds h
  have hM : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  have hmem : (M : F) • e a ∈ restrictedLattice E Λ := by
    change ((M : F) • (e a : K)) ∈ Λ
    rw [basis_of_bounds_apply]
    exact h.smul_mem a
  have := Submodule.smul_mem (Submodule.span F (restrictedLattice E Λ : Set E)) (M : F)⁻¹
    (Submodule.subset_span hmem)
  rwa [smul_smul, inv_mul_cancel₀ hM, one_smul] at this

theorem exists_integral_basis_pair_of_bounds : ∃ c : ℕ → ℕ → ℕ,
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (m M : ℕ) (E : Submodule F K)
      (Λ : Submodule (𝓞 F) K) (N : InfinitePlace F → K → ℝ) (b : Fin m → K), BoundedLatticeBasis E Λ N M b →
      (∀ v s t, N v (s + t) ≤ N v s + N v t) → (∀ v (a : F) s, N v (a • s) = v a * N v s) →
      ∃ (f : Fin m → K) (lam : Fin m → ℝ), IsReducedBasis E Λ N
        (c m (finrank ℚ F) * ((discr F).natAbs : ℝ) ^ c m (finrank ℚ F)) f lam := by
  obtain ⟨c₀, hc₀⟩ := ReducedBasisEstimates.reduced_basis_exists
  refine ⟨c₀, fun F K _ _ _ _ m M E Λ N b h hAdd2 hSmulCompat => ?_⟩
  have : FiniteDimensional F E := Module.Finite.of_basis (basisOfBounds h)
  have hm : finrank F E = m := by simpa using Module.finrank_eq_card_basis (basisOfBounds h)
  obtain ⟨b', lam, N₀, C, hmem, -, hN₀, hint, hnorm, hCoord, hNLe11, hUpperBound3⟩ :=
    hc₀ F E (infinitePlaceNormsOfBounds h hAdd2 hSmulCompat) (restrictedLattice E Λ) (restricted_lattice_fg h)
        (span_restricted_lattice_eq_top h)
  subst hm
  refine ⟨fun a => (b' a : K), lam, ⟨?_, ?_, fun a => hmem a, ?_, fun v a => hnorm a v, ?_⟩⟩
  · exact b'.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  · have he : (fun a => (b' a : K)) = E.subtype ∘ b' := rfl
    rw [he, Set.range_comp, Submodule.span_image, b'.span_eq, Submodule.map_subtype_top]
  · refine ⟨N₀, hN₀, hNLe11, fun s hs => ?_⟩
    set s' : E := ⟨s, h.subset s hs⟩
    have hs' : s' ∈ restrictedLattice E Λ := hs
    refine ⟨fun a => ⟨(N₀ : F) * b'.repr s' a, hint s' hs' a⟩, ?_⟩
    calc (N₀ : F) • s = (N₀ : F) • (s' : K) := rfl
      _ = _ := by
        conv_lhs => rw [← b'.sum_repr s']
        rw [Submodule.coe_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Submodule.coe_smul, smul_smul]
        rfl
  · intro v x a
    have key := hCoord a v (∑ i, x i • b' i)
    rw [b'.repr_sum_self] at key
    have hsum : ((∑ i, x i • b' i : E) : K) = ∑ i, x i • (b' i : K) := by
      rw [Submodule.coe_sum]
      rfl
    calc v (x a) * lam a ≤ C * N v (∑ i, x i • (b' i : K)) := by rw [← hsum]; exact key
      _ ≤ _ := mul_le_mul_of_nonneg_right hUpperBound3 (norm_nonneg_of_add_le_smul hAdd2 hSmulCompat v _)

end ArithmeticCore.FrobeniusProjectiveFiltration
