/- Reading edition
Transports places along field automorphisms, shows differential orders and pluricanonical
spaces are invariant, and computes base change span and dimension (2n−1)(g−1) of regular
sections.
-/

module
public import P.Arithmetic.P.PluricanonicalDescentAndParameterChange

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open IntermediateField Module coordinateData.V FunctionFields

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k] [Algebra K L]
  [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsAlgClosed k] [hasGraphSizeBound k L] [IsGalois F k] [CharZero F]

private def transportPlace2 (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : Place2 k L) : Place2 k L :=
  ⟨P.1.comap (φ : L →+* L), fun g => by
      obtain ⟨f, hf⟩ := P.2.1 g
      exact ⟨φ.symm f, by simp [hf]⟩,
    fun a ha => by simpa [hφ] using P.2.2 (s a) ((map_ne_zero s).2 ha)⟩

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [hasGraphSizeBound k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem transportPlace_ord (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : Place2 k L) (f : L) :
    (transportPlace2 φ s hφ P).ord2 f = P.ord2 (φ f) := rfl

omit [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F] in
private theorem differential_order_eq_neg_order {x : L} (hx : isSeparatingParameter k x) (P : Place2 k L) :
    differentialOrder k x P = -P.ord2 (derivWithRespectTo k x P.u) := by
  have h := normalized_deriv_chain_rule hx (uniformizer_is_separating P) x
  rw [deriv_self_of_separating hx] at h
  have ha : derivWithRespectTo k x P.u ≠ 0 := left_ne_zero_of_mul_eq_one h.symm
  have hb : derivWithRespectTo k P.u x ≠ 0 := right_ne_zero_of_mul_eq_one h.symm
  have e := congrArg P.ord2 h
  rw [P.order_mul3 ha hb, ← map_one (algebraMap k L), P.order_algebraMap] at e
  rw [differentialOrder]
  linarith

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem differentialX_map_aut {x : K} (hsep : isSeparatingParameter k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (f : L) :
    derivWithRespectTo k (algebraMap K L x) (φ f) = φ (derivWithRespectTo k (algebraMap K L x) f) := by
  set d := derivWithRespectTo k (algebraMap K L x)
  have hs : ∀ c, φ.symm (algebraMap k L (s c)) = algebraMap k L c := fun c => by
    rw [AlgEquiv.symm_apply_eq, hφ]
  let D : L →ₗ[k] L :=
    { toFun := fun f => φ.symm (d (φ f))
      map_add' := fun a b => by simp
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, hφ, ← Algebra.smul_def, Derivation.map_smul,
          Algebra.smul_def, map_mul, hs, ← Algebra.smul_def] }
  let D' : Derivation k L L := Derivation.mk' D fun a b => by
    simp [D, Derivation.leibniz, smul_eq_mul]
  have h1 : D' (algebraMap K L x) = 1 := by
    simp [D', D, d, AlgEquiv.commutes, deriv_self_of_separating hsep]
  have e := congrArg (fun δ : Derivation k L L => δ f) (derivation_eq_smul_normalized hsep D')
  simp only [h1, one_smul] at e
  exact (AlgEquiv.symm_apply_eq φ).mp e

omit [Algebra F K] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [Algebra.IsPushout F K k L]
  [IsGalois F k] [CharZero F] in
private theorem differentialOrder_transportPlace {x : K} (hsep : isSeparatingParameter k (algebraMap K L x)) (φ : L ≃ₐ[K] L)
    (s : k ≃ₐ[F] k) (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) (P : Place2 k L) :
    differentialOrder k (algebraMap K L x) (transportPlace2 φ s hφ P) = differentialOrder k (algebraMap K L x) P := by
  set P' := transportPlace2 φ s hφ P
  have hd : derivWithRespectTo k (algebraMap K L x) ≠ 0 := fun e => by
    simpa [e] using deriv_self_of_separating hsep
  have hu : P.ord2 (φ P'.u) = 1 := P'.uniformizer_spec.2.1
  rw [differential_order_eq_neg_order hsep, differential_order_eq_neg_order hsep, transportPlace_ord, ← differentialX_map_aut hsep φ s hφ, Place2.ord2, Place2.ord2,
    (deriv_uniformizer_ne_zero_and_val_eq hd P hu).2]

theorem aut_mem_pluricanonicalSpace {x : K} (hx : Transcendental F x) (φ : L ≃ₐ[K] L) (s : k ≃ₐ[F] k)
    (hφ : ∀ c : k, φ (algebraMap k L c) = algebraMap k L (s c)) {n : ℕ} {u : L}
    (hu : u ∈ pluricanonicalSpace k (algebraMap K L x) n) : φ u ∈ pluricanonicalSpace k (algebraMap K L x) n := by
  have hsep := separating_of_transcendental_map k L hx
  rw [pluricanonicalSpace, mem_riemann_roch_iff_valuation_le] at hu ⊢
  intro P
  have h := hu (transportPlace2 φ s hφ P)
  rwa [Finsupp.smul_apply, differential_divisor_apply hsep, differentialOrder_transportPlace hsep, ← differential_divisor_apply hsep,
    ← Finsupp.smul_apply] at h

variable (k L)

theorem span_regularFunctions_eq_pluricanonical {x : K} (hx : Transcendental F x) (n : ℕ) :
    Submodule.span k (algebraMap K L '' (descendedPluricanonicalSpace F k L x n : Set K)) = pluricanonicalSpace k (algebraMap K L x) n := by
  obtain ⟨act, hact⟩ := exists_extended_automorphism_action F K k L
  exact span_descended_eq_of_invariant hact _ fun s _ hu => aut_mem_pluricanonicalSpace hx (act s) s (hact s) hu

omit [IsGalois F k] [CharZero F] in
theorem regularFunctions_finiteDimensional {x : K} (hx : Transcendental F x) (n : ℕ) :
    FiniteDimensional F (descendedPluricanonicalSpace F k L x n) := by
  obtain ⟨ι, b⟩ := Module.Free.exists_basis F (descendedPluricanonicalSpace F k L x n)
  have hli : LinearIndependent F ((descendedPluricanonicalSpace F k L x n).subtype ∘ b) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hk := linear_independent_base_change k L hli
  have : FiniteDimensional k (pluricanonicalSpace k (algebraMap K L x) n) := finiteDimensionalRiemannRoch _
  let v : _ → pluricanonicalSpace k (algebraMap K L x) n := fun i => ⟨algebraMap K L (b i), (b i).2⟩
  have hWitness : LinearIndependent k v := LinearIndependent.of_comp (Submodule.subtype _) hk
  have := hWitness.finite_of_isNoetherian
  exact Module.Finite.of_basis b

theorem finrank_regularFunctions_eq {x : K} (hx : Transcendental F x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ genus2 k L) :
    finrank F (descendedPluricanonicalSpace F k L x n) = (2 * n - 1) * (genus2 k L - 1) := by
  have h := pluricanonical_finrank (separating_of_transcendental_map k L hx) hn hg
  rw [← span_regularFunctions_eq_pluricanonical k L hx n, finrank_span_image_base_change k L] at h
  have h2 : 1 ≤ 2 * n := by omega
  have h3 : 1 ≤ genus2 k L := by omega
  zify [h2, h3]
  exact h

variable {k L} in
theorem span_basis_eq_pluricanonical {x : K} (hx : Transcendental F x) {n : ℕ} {ι : Type} {e : ι → K}
    (he : Submodule.span F (Set.range e) = descendedPluricanonicalSpace F k L x n) :
    Submodule.span k (Set.range fun i => algebraMap K L (e i)) = pluricanonicalSpace k (algebraMap K L x) n := by
  rw [← span_regularFunctions_eq_pluricanonical k L hx n, ← he]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨e i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' := Submodule.mem_map_of_mem (f := (IsScalarTower.toAlgHom F K L).toLinearMap) hy
    rw [Submodule.map_span, ← Set.range_comp] at hy'
    exact Submodule.span_le_restrictScalars F k _ hy'

end ArithmeticCore.FrobeniusProjectiveFiltration
