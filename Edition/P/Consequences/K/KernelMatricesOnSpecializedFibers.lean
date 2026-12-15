/- Reading edition
Constructs a basis for the quotient at a fixed coordinate, represents multiplication by
matrices, and computes the kernel matrix trace while proving compatibility with partial
derivatives.
-/

module
public import P.Consequences.D.DifferentialKernelExpansionStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Module IntermediateField Finset Polynomial

namespace KernelMatrixRepresentation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} (Y : IndependentDifferentialExtension P)

theorem aeval_gen_injective : Function.Injective (aeval (R := k) (AdjoinSimple.gen k 𝓑.t)) := by
  intro p q hpq
  apply transcendental_iff_injective.mp 𝓑.transcendental
  have := congrArg (k⟮𝓑.t⟯).val hpq
  simpa [← aeval_algHom_apply] using this

theorem gen_powers_linear_independent (N : ℕ) :
    LinearIndependent k fun n : Fin N => (AdjoinSimple.gen k 𝓑.t) ^ (n : ℕ) := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (aeval (AdjoinSimple.gen k 𝓑.t)).toLinearMap (LinearMap.ker_eq_bot.mpr aeval_gen_injective)
  have h' := h.comp (fun n : Fin N => (n : ℕ)) Fin.val_injective
  convert h' using 1
  ext n
  simp

theorem powers_mul_basis_linear_independent (N : ℕ) :
    LinearIndependent k fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2 := by
  have h := linearIndependent_smul (gen_powers_linear_independent (𝓑 := 𝓑) N) 𝓑.ω.linearIndependent
  convert h using 1
  ext q
  simp [Algebra.smul_def]

def coord2 : Y.E := Y.y 𝓑.t

theorem coeff_eq_zero_of_expansion_eq_zero (a : Fin (𝓑.m + 1) → P.L[X])
    (h : ∑ l, aeval (coord2 Y) (a l) * Y.y (𝓑.ω l) = 0) (l : Fin (𝓑.m + 1)) : a l = 0 := by
  set N := (univ.sup fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l =>
    Nat.lt_succ_of_le (le_sup (f := fun l => (a l).natDegree) (mem_univ l))
  let v : Fin N × Fin (𝓑.m + 1) → K := fun q => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  have hWitness : LinearIndependent P.L (Y.y ∘ v) := by
    have h1 := Y.independent _ (v ∘ finProdFinEquiv.symm)
      ((powers_mul_basis_linear_independent N).comp _ finProdFinEquiv.symm.injective)
    have h2 := h1.comp _ finProdFinEquiv.injective
    convert h2 using 1
    ext q
    simp
  have hsum : ∑ q, (a q.2).coeff q.1 • (Y.y ∘ v) q = 0 := by
    rw [← h, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun n => (a l).coeff n • coord2 Y ^ n * Y.y (𝓑.ω l)) N]
    refine sum_congr rfl fun n _ => ?_
    simp [v, coord2]
  ext n
  by_cases hn : n < N
  · simpa using Fintype.linearIndependent_iff.mp hWitness _ hsum (⟨n, hn⟩, l)
  · simp [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN l) (not_lt.mp hn))]

def HasPolynomialExpansion (f : Y.E) : Prop :=
  ∃ a : Fin (𝓑.m + 1) → P.L[X], f = ∑ l, aeval (coord2 Y) (a l) * Y.y (𝓑.ω l)

variable {Y}

theorem HasPolynomialExpansion.add {f g : Y.E} (hf : HasPolynomialExpansion Y f) (hg : HasPolynomialExpansion Y g) :
    HasPolynomialExpansion Y (f + g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a + b, by simp [add_mul, sum_add_distrib]⟩

theorem HasPolynomialExpansion.aeval_mul2 {f : Y.E} (hf : HasPolynomialExpansion Y f) (h : P.L[X]) :
    HasPolynomialExpansion Y (aeval (coord2 Y) h * f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨fun l => h * a l, by simp [mul_sum, mul_assoc]⟩

theorem HasPolynomialExpansion.sum2 {α : Type} (s : Finset α) {f : α → Y.E} (hf : ∀ i ∈ s, HasPolynomialExpansion Y (f i)) :
    HasPolynomialExpansion Y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => HasPolynomialExpansion.add) ⟨0, by simp⟩ hf

theorem map_basis_zero_eq_one : Y.y (𝓑.ω 0) = 1 := by
  rw [𝓑.atZero]
  simp

theorem aeval_has_polynomial_expansion (h : P.L[X]) : HasPolynomialExpansion Y (aeval (coord2 Y) h) :=
  ⟨Pi.single 0 h, by simp [Pi.single_apply, apply_ite (aeval (coord2 Y)), ite_mul, map_basis_zero_eq_one]⟩

theorem basis_has_polynomial_expansion (l : Fin (𝓑.m + 1)) : HasPolynomialExpansion Y (Y.y (𝓑.ω l)) :=
  ⟨Pi.single l 1, by simp [Pi.single_apply]⟩

theorem map_aeval_coord (q : k[X]) : Y.y (aeval 𝓑.t q) = aeval (coord2 Y) (q.map (algebraMap k P.L)) := by
  rw [aeval_map_algebraMap, ← aeval_algHom_apply]
  rfl

theorem mapped_basis_mul_eq_table_sum (l l' : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) * Y.y (𝓑.ω l') =
    ∑ a, aeval (coord2 Y) ((𝓑.table l l' a).map (algebraMap k P.L)) * Y.y (𝓑.ω a) := by
  rw [← map_mul, 𝓑.mul_eq, map_sum]
  simp [map_aeval_coord]

theorem HasPolynomialExpansion.mul {f g : Y.E} (hf : HasPolynomialExpansion Y f) (hg : HasPolynomialExpansion Y g) :
    HasPolynomialExpansion Y (f * g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [sum_mul_sum]
  refine HasPolynomialExpansion.sum2 _ fun l _ => HasPolynomialExpansion.sum2 _ fun l' _ => ?_
  have : aeval (coord2 Y) (a l) * Y.y (𝓑.ω l) * (aeval (coord2 Y) (b l') * Y.y (𝓑.ω l')) =
      aeval (coord2 Y) (a l * b l') * (Y.y (𝓑.ω l) * Y.y (𝓑.ω l')) := by
    rw [map_mul]; ring
  rw [this, mapped_basis_mul_eq_table_sum]
  exact (HasPolynomialExpansion.sum2 _ fun a _ => (basis_has_polynomial_expansion a).aeval_mul2 _).aeval_mul2 _

theorem partial_aeval_eq_aeval (j : 𝓑.Index2 ⊕ ι) (h : P.L[X]) : ∃ h' : P.L[X], Y.pd j (aeval (coord2 Y) h) = aeval (coord2 Y) h' := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by simp [hp', hq']⟩
  | monomial n c =>
    refine ⟨monomial n (P.pd j c), ?_⟩
    have hU : Y.pd j (coord2 Y) = 0 := Y.hPdYZero j _
    simp [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, hU, Y.pd_algebraMap, mul_comm]

theorem HasPolynomialExpansion.partial_derivation {f : Y.E} (hf : HasPolynomialExpansion Y f) (j : 𝓑.Index2 ⊕ ι) : HasPolynomialExpansion Y (Y.pd j f) := by
  obtain ⟨a, rfl⟩ := hf
  rw [map_sum]
  refine HasPolynomialExpansion.sum2 _ fun l _ => ?_
  obtain ⟨h', hh'⟩ := partial_aeval_eq_aeval (Y := Y) j (a l)
  rw [Derivation.leibniz, Y.hPdYZero, smul_zero, zero_add, hh', smul_eq_mul, mul_comm]
  exact (basis_has_polynomial_expansion l).aeval_mul2 _

variable (Y) in
def localExpansionAlgebra (e : ℕ) : Subalgebra P.L Y.E where
  carrier := {f | ∃ h : P.L[X], h.eval (e : P.L) ≠ 0 ∧ HasPolynomialExpansion Y (aeval (coord2 Y) h * f)}
  mul_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := hf.mul hg
    rwa [map_mul, mul_mul_mul_comm]
  add_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := (hf.aeval_mul2 h').add (hg.aeval_mul2 h)
    convert this using 1
    simp only [map_mul]
    ring
  algebraMap_mem' c := ⟨1, by simp, by simpa using aeval_has_polynomial_expansion (Y := Y) (C c)⟩

theorem HasPolynomialExpansion.sub2 {f g : Y.E} (hf : HasPolynomialExpansion Y f) (hg : HasPolynomialExpansion Y g) :
    HasPolynomialExpansion Y (f - g) := by
  have := hf.add (hg.aeval_mul2 (-1))
  simpa [sub_eq_add_neg] using this

theorem mem_local_algebra_of_expansion {e : ℕ} {f : Y.E} (hf : HasPolynomialExpansion Y f) : f ∈ localExpansionAlgebra Y e :=
  ⟨1, by simp, by simpa using hf⟩

theorem partial_mem_local_algebra {e : ℕ} (j : 𝓑.Index2 ⊕ ι) {f : Y.E} (hf : f ∈ localExpansionAlgebra Y e) : Y.pd j f ∈ localExpansionAlgebra Y e := by
  obtain ⟨h, hh, hb⟩ := hf
  obtain ⟨h', hh'⟩ := partial_aeval_eq_aeval (Y := Y) j h
  refine ⟨h * h, by simp [hh], ?_⟩
  have := ((hb.partial_derivation j).aeval_mul2 h).sub2 (hb.aeval_mul2 h')
  convert this using 1
  rw [Derivation.leibniz, hh', smul_eq_mul, smul_eq_mul, map_mul]
  ring

variable (Y) in
def localCoord (e : ℕ) : localExpansionAlgebra Y e := ⟨coord2 Y, mem_local_algebra_of_expansion (by simpa using aeval_has_polynomial_expansion (Y := Y) X)⟩

variable (Y) in
def localBasisElement (e : ℕ) (l : Fin (𝓑.m + 1)) : localExpansionAlgebra Y e := ⟨Y.y (𝓑.ω l), mem_local_algebra_of_expansion (basis_has_polynomial_expansion l)⟩

theorem coe_aeval_local_coord {e : ℕ} (q : P.L[X]) : ((aeval (localCoord Y e) q : localExpansionAlgebra Y e) : Y.E) = aeval (coord2 Y) q :=
  (aeval_algHom_apply (localExpansionAlgebra Y e).val (localCoord Y e) q).symm.trans rfl

variable (Y) in
def fiberIdeal (e : ℕ) : Ideal (localExpansionAlgebra Y e) := Ideal.span {localCoord Y e - (e : localExpansionAlgebra Y e)}

variable (Y) in
abbrev FiberAlgebra (e : ℕ) : Type := localExpansionAlgebra Y e ⧸ fiberIdeal Y e

variable (Y) in
def reduce (e : ℕ) : localExpansionAlgebra Y e →ₐ[P.L] FiberAlgebra Y e := Ideal.Quotient.mkₐ P.L (fiberIdeal Y e)

theorem reduce_local_coord (e : ℕ) : reduce Y e (localCoord Y e) = (e : FiberAlgebra Y e) := by
  have h : reduce Y e (localCoord Y e - (e : localExpansionAlgebra Y e)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_natCast, sub_eq_zero] at h
  exact h

theorem reduce_aeval_local_coord (e : ℕ) (q : P.L[X]) :
    reduce Y e (aeval (localCoord Y e) q) = algebraMap P.L (FiberAlgebra Y e) (q.eval (e : P.L)) := by
  rw [← aeval_algHom_apply, reduce_local_coord, ← map_natCast (algebraMap P.L (FiberAlgebra Y e)),
    aeval_algebraMap_apply, coe_aeval_eq_eval]

variable (Y) in
def reducedBasisElement (e : ℕ) (l : Fin (𝓑.m + 1)) : FiberAlgebra Y e := reduce Y e (localBasisElement Y e l)

theorem reduce_polynomial_expansion (e : ℕ) (x : localExpansionAlgebra Y e) (a : Fin (𝓑.m + 1) → P.L[X])
    (hx : (x : Y.E) = ∑ l, aeval (coord2 Y) (a l) * Y.y (𝓑.ω l)) :
    reduce Y e x = ∑ l, (a l).eval (e : P.L) • reducedBasisElement Y e l := by
  have : x = ∑ l, aeval (localCoord Y e) (a l) * localBasisElement Y e l := by
    apply Subtype.ext
    simp [hx, coe_aeval_local_coord, localBasisElement]
  rw [this, map_sum]
  simp [reduce_aeval_local_coord, reducedBasisElement, Algebra.smul_def]

theorem top_le_span_reduced_basis (e : ℕ) : ⊤ ≤ Submodule.span P.L (Set.range (reducedBasisElement Y e)) := by
  rintro z -
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨h, hh, a, ha⟩ := x.2
  have hr := reduce_polynomial_expansion e (aeval (localCoord Y e) h * x) a (by simpa [coe_aeval_local_coord] using ha)
  rw [map_mul, reduce_aeval_local_coord, ← Algebra.smul_def] at hr
  have : Ideal.Quotient.mk _ x = reduce Y e x := rfl
  rw [this, ← inv_smul_smul₀ hh (reduce Y e x), hr]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

theorem reduced_basis_linear_independent (e : ℕ) : LinearIndependent P.L (reducedBasisElement Y e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hmem : (∑ l, c l • localBasisElement Y e l) ∈ fiberIdeal Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simpa [map_sum, map_smul, reducedBasisElement] using hc
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨h, hh, a, ha⟩ := o.2
  have ho' : (o : Y.E) * (coord2 Y - e) = ∑ l, c l • Y.y (𝓑.ω l) := by
    simpa [localCoord, localBasisElement] using congrArg Subtype.val ho
  have hz := coeff_eq_zero_of_expansion_eq_zero Y (fun l => h * C (c l) - (X - C (e : P.L)) * a l) (by
    calc _ = aeval (coord2 Y) h * ((o : Y.E) * (coord2 Y - e)) -
          (coord2 Y - e) * (aeval (coord2 Y) h * o) := by
            rw [ho', ha, mul_sum, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun l _ => ?_
            simp [Algebra.smul_def]
            ring
      _ = 0 := by ring) l
  have := congrArg (eval (e : P.L)) hz
  simpa [hh] using this

variable (Y) in
def fiberBasis (e : ℕ) : Basis (Fin (𝓑.m + 1)) P.L (FiberAlgebra Y e) :=
  Basis.mk (reduced_basis_linear_independent e) (top_le_span_reduced_basis e)

variable (Y) in
def fiberMulMatrix (e : ℕ) : localExpansionAlgebra Y e →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  (Algebra.leftMulMatrix (fiberBasis Y e)).comp (reduce Y e)

theorem fiber_basis_apply (e : ℕ) (l : Fin (𝓑.m + 1)) : fiberBasis Y e l = reducedBasisElement Y e l :=
  Basis.mk_apply _ _ _

theorem fiber_basis_repr_sum (e : ℕ) (c : Fin (𝓑.m + 1) → P.L) (a : Fin (𝓑.m + 1)) :
    (fiberBasis Y e).repr (∑ i, c i • reducedBasisElement Y e i) a = c a := by
  simp_rw [← fiber_basis_apply]
  rw [Basis.repr_sum_self]

theorem fiber_mul_matrix_apply (e : ℕ) (f : localExpansionAlgebra Y e) (a b : Fin (𝓑.m + 1)) :
    fiberMulMatrix Y e f a b = (fiberBasis Y e).repr (reduce Y e (f * localBasisElement Y e b)) a := by
  simp [fiberMulMatrix, Algebra.leftMulMatrix_eq_repr_mul, fiber_basis_apply, reducedBasisElement]

theorem partial_smul_mapped_basis (j : 𝓑.Index2 ⊕ ι) (c : P.L) (i : Fin (𝓑.m + 1)) :
    Y.pd j (c • Y.y (𝓑.ω i)) = P.pd j c • Y.y (𝓑.ω i) := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.hPdYZero, Y.pd_algebraMap]
  simp [Algebra.smul_def, mul_comm]

theorem reduce_partial_expansion (e : ℕ) (j : 𝓑.Index2 ⊕ ι) (x : localExpansionAlgebra Y e) (c : Fin (𝓑.m + 1) → P.L)
    (hx : reduce Y e x = ∑ i, c i • reducedBasisElement Y e i) :
    reduce Y e ⟨Y.pd j x, partial_mem_local_algebra j x.2⟩ = ∑ i, P.pd j (c i) • reducedBasisElement Y e i := by
  have h0 : x - ∑ i, c i • localBasisElement Y e i ∈ fiberIdeal Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simp [map_sum, map_smul, hx, reducedBasisElement]
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp h0
  have ho' : (o : Y.E) * (coord2 Y - e) = x - ∑ i, c i • Y.y (𝓑.ω i) := by
    simpa [localCoord, localBasisElement] using congrArg Subtype.val ho
  have hd := congrArg (Y.pd j) ho'
  have hU : Y.pd j (coord2 Y - e) = 0 := by simp [coord2, Y.hPdYZero]
  rw [Derivation.leibniz, hU, smul_zero, zero_add, map_sub, map_sum, smul_eq_mul] at hd
  simp only [partial_smul_mapped_basis] at hd
  have h1 : (⟨Y.pd j x, partial_mem_local_algebra j x.2⟩ : localExpansionAlgebra Y e) - ∑ i, P.pd j (c i) • localBasisElement Y e i =
      ⟨Y.pd j o, partial_mem_local_algebra j o.2⟩ * (localCoord Y e - e) := by
    apply Subtype.ext
    simp [localCoord, localBasisElement]
    linear_combination -hd
  have h2 : reduce Y e ((⟨Y.pd j x, partial_mem_local_algebra j x.2⟩ : localExpansionAlgebra Y e) -
      ∑ i, P.pd j (c i) • localBasisElement Y e i) = 0 := by
    rw [h1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  rw [map_sub, sub_eq_zero, map_sum] at h2
  simpa [reducedBasisElement] using h2

theorem fiber_mul_matrix_partial (e : ℕ) (j : 𝓑.Index2 ⊕ ι) (f : localExpansionAlgebra Y e) :
    fiberMulMatrix Y e ⟨Y.pd j f, partial_mem_local_algebra j f.2⟩ = (fiberMulMatrix Y e f).map (P.pd j) := by
  ext a b
  rw [Matrix.map_apply, fiber_mul_matrix_apply, fiber_mul_matrix_apply]
  set c := fun i => (fiberBasis Y e).repr (reduce Y e (f * localBasisElement Y e b)) i with hcEq
  have hc : reduce Y e (f * localBasisElement Y e b) = ∑ i, c i • reducedBasisElement Y e i := by
    conv_lhs => rw [← (fiberBasis Y e).sum_repr (reduce Y e (f * localBasisElement Y e b))]
    simp [c, fiber_basis_apply]
  have hd := reduce_partial_expansion e j (f * localBasisElement Y e b) c hc
  have : (⟨Y.pd j ((f * localBasisElement Y e b : localExpansionAlgebra Y e) : Y.E), partial_mem_local_algebra j (f * localBasisElement Y e b).2⟩ :
      localExpansionAlgebra Y e) = ⟨Y.pd j f, partial_mem_local_algebra j f.2⟩ * localBasisElement Y e b :=
    Subtype.ext (by simp [Derivation.leibniz, localBasisElement, Y.hPdYZero, mul_comm])
  rw [this] at hd
  rw [hd, fiber_basis_repr_sum]

theorem nat_cast_sub_mapped_coord_ne_zero (e : ℕ) (p : 𝓑.Index2 ⊕ ι) : (e : P.L) - P.x p 𝓑.t ≠ 0 := by
  intro h
  rw [sub_eq_zero, ← map_natCast (algebraMap k P.L), ← (P.x p).commutes] at h
  apply 𝓑.transcendental
  rw [← (P.x p).toRingHom.injective h]
  exact isAlgebraic_algebraMap _

theorem coord_diff_eq_aeval (p : 𝓑.Index2 ⊕ ι) : Y.chartDisplacement p = aeval (coord2 Y) (X - C (P.x p 𝓑.t)) := by
  simp [IndependentDifferentialExtension.chartDisplacement, coord2]

theorem coord_diff_ne_zero (p : 𝓑.Index2 ⊕ ι) : Y.chartDisplacement p ≠ 0 := by
  intro h
  rw [coord_diff_eq_aeval] at h
  have := coeff_eq_zero_of_expansion_eq_zero Y (Pi.single 0 (X - C (P.x p 𝓑.t)))
    (by simpa [Pi.single_apply, apply_ite (aeval (coord2 Y)), ite_mul, map_basis_zero_eq_one] using h) 0
  exact X_sub_C_ne_zero _ (by simpa using this)

theorem coord_diff_mul_kernel (p : 𝓑.Index2 ⊕ ι) :
    Y.chartDisplacement p * Y.kernel p = ∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l) := by
  rw [IndependentDifferentialExtension.kernel, mul_div_cancel₀ _ (coord_diff_ne_zero p)]

theorem kernel_mem_local_algebra (e : ℕ) (p : 𝓑.Index2 ⊕ ι) : Y.kernel p ∈ localExpansionAlgebra Y e := by
  refine ⟨X - C (P.x p 𝓑.t), by simpa using nat_cast_sub_mapped_coord_ne_zero (P := P) e p, ?_⟩
  rw [← coord_diff_eq_aeval, coord_diff_mul_kernel]
  refine HasPolynomialExpansion.sum2 _ fun l _ => ?_
  rw [Algebra.smul_def, ← aeval_C (coord2 Y)]
  exact (basis_has_polynomial_expansion l).aeval_mul2 _

variable (Y) in
def localKernel (e : ℕ) (p : 𝓑.Index2 ⊕ ι) : localExpansionAlgebra Y e := ⟨Y.kernel p, kernel_mem_local_algebra e p⟩

theorem reduce_local_kernel (e : ℕ) (p : 𝓑.Index2 ⊕ ι) : reduce Y e (localKernel Y e p) =
    reduce Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • localBasisElement Y e l) := by
  have h : aeval (localCoord Y e) (X - C (P.x p 𝓑.t)) * localKernel Y e p = ∑ l, P.x p (𝓑.dual l) • localBasisElement Y e l := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, coe_aeval_local_coord, localKernel, localBasisElement]
    rw [← coord_diff_eq_aeval, coord_diff_mul_kernel]
    simp
  have h' := congrArg (reduce Y e) h
  rw [map_mul, reduce_aeval_local_coord, ← Algebra.smul_def] at h'
  rw [map_smul, ← h', smul_smul, eval_sub, eval_X, eval_C,
    inv_mul_cancel₀ (nat_cast_sub_mapped_coord_ne_zero e p), one_smul]

theorem fiber_basis_mul_matrix_entry (e : ℕ) (l a b : Fin (𝓑.m + 1)) :
    fiberMulMatrix Y e (localBasisElement Y e l) a b = aeval (e : P.L) (𝓑.table l b a) := by
  rw [fiber_mul_matrix_apply, reduce_polynomial_expansion e _ (fun c => (𝓑.table l b c).map (algebraMap k P.L))
    (by simp [localBasisElement, mapped_basis_mul_eq_table_sum]), fiber_basis_repr_sum,
    eval_map_algebraMap]

theorem fiber_kernel_matrix_eq_sum (e : ℕ) (p : 𝓑.Index2 ⊕ ι) : fiberMulMatrix Y e (localKernel Y e p) =
    ((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • fiberMulMatrix Y e (localBasisElement Y e l) := by
  have : fiberMulMatrix Y e (localKernel Y e p) =
      fiberMulMatrix Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • localBasisElement Y e l) := by
    simp only [fiberMulMatrix, AlgHom.comp_apply, reduce_local_kernel]
  rw [this, map_smul, map_sum]
  simp only [map_smul]

theorem aeval_nat_cast_mem_singleton_field (e : ℕ) (p : 𝓑.Index2 ⊕ ι) (q : k[X]) : aeval (e : P.L) q ∈ P.sub2 {p} := by
  rw [← map_natCast (algebraMap k P.L), aeval_algebraMap_apply]
  exact IntermediateField.algebraMap_mem _ _

theorem mapped_mem_singleton_field (p : 𝓑.Index2 ⊕ ι) (f : K) : P.x p f ∈ P.sub2 {p} :=
  IntermediateField.subset_adjoin k _ (Set.mem_biUnion (Set.mem_singleton p) ⟨f, rfl⟩)

theorem kernel_entry_mem_singleton_field (e : ℕ) (p : 𝓑.Index2 ⊕ ι) (a b : Fin (𝓑.m + 1)) :
    fiberMulMatrix Y e (localKernel Y e p) a b ∈ P.sub2 {p} := by
  rw [fiber_kernel_matrix_eq_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine mul_mem (inv_mem (sub_mem (IntermediateField.natCast_mem _ _) (mapped_mem_singleton_field p _))) (sum_mem fun l _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, fiber_basis_mul_matrix_entry]
  exact mul_mem (mapped_mem_singleton_field p _) (aeval_nat_cast_mem_singleton_field e p _)

theorem algebra_map_aeval_adjoin_gen (q : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) = aeval 𝓑.t q := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem basis_trace_eq_aeval_diagonal_sum (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = aeval (AdjoinSimple.gen k 𝓑.t) (∑ a, 𝓑.table l a a) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, 𝓑.mul_eq]
  have : ∑ c, aeval 𝓑.t (𝓑.table l a c) * 𝓑.ω c =
      ∑ c, aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l a c) • 𝓑.ω c := by
    refine sum_congr rfl fun c _ => ?_
    rw [Algebra.smul_def, algebra_map_aeval_adjoin_gen]
  rw [this, Basis.repr_sum_self]

theorem basis_trace_eq_ite (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = if l = 0 then ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) else 0 := by
  split_ifs with h
  · subst h
    rw [𝓑.atZero, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.trace_pow_eq l h

theorem sum_table_diagonal (l : Fin (𝓑.m + 1)) :
    ∑ a, 𝓑.table l a a = if l = 0 then ((𝓑.m + 1 : ℕ) : k[X]) else 0 := by
  apply aeval_gen_injective (𝓑 := 𝓑)
  rw [← basis_trace_eq_aeval_diagonal_sum, basis_trace_eq_ite]
  split_ifs <;> simp

variable [CharZero k]

theorem dual_zero_mul_rank_eq_one : 𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable k⟮𝓑.t⟯ K := Algebra.IsSeparable.of_integral _ _
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate k⟮𝓑.t⟯ K).1 _ fun n => ?_
  have h : Algebra.traceForm k⟮𝓑.t⟯ K (𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) - 1) = 0 := by
    refine 𝓑.ω.ext fun l => ?_
    have hc : ((𝓑.m + 1 : ℕ) : K) = algebraMap k⟮𝓑.t⟯ K ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) := by simp
    rw [Algebra.traceForm_apply, LinearMap.zero_apply, sub_mul, one_mul, map_sub, hc,
      mul_assoc, mul_comm, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul,
      𝓑.trace_dualBasis_mul, basis_trace_eq_ite]
    split_ifs <;> simp
  exact LinearMap.congr_fun h n

theorem fiber_kernel_matrix_trace (e : ℕ) (p : 𝓑.Index2 ⊕ ι) :
    (fiberMulMatrix Y e (localKernel Y e p)).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹ := by
  have h : ∀ l, (fiberMulMatrix Y e (localBasisElement Y e l)).trace = if l = 0 then ((𝓑.m + 1 : ℕ) : P.L) else 0 := by
    intro l
    simp only [Matrix.trace, Matrix.diag_apply, fiber_basis_mul_matrix_entry]
    rw [← map_sum, sum_table_diagonal]
    split_ifs <;> simp
  rw [fiber_kernel_matrix_eq_sum, Matrix.trace_smul, Matrix.trace_sum]
  have hd : P.x p (𝓑.dual 0) * ((𝓑.m + 1 : ℕ) : P.L) = 1 := by
    rw [← map_natCast (P.x p), ← map_mul, dual_zero_mul_rank_eq_one, map_one]
  simp only [Matrix.trace_smul, h, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [hd, mul_one]

end KernelMatrixRepresentation

theorem exists_kernel_matrix_representation : KernelMatrixRepresentation := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  exact ⟨{
    O := KernelMatrixRepresentation.localExpansionAlgebra Y e
    mat := KernelMatrixRepresentation.fiberMulMatrix Y e
    bounded_images_form_sublattice := fun j _ hf => KernelMatrixRepresentation.partial_mem_local_algebra j hf
    matPd := fun j f => KernelMatrixRepresentation.fiber_mul_matrix_partial e j f
    kernelMem := fun p => KernelMatrixRepresentation.kernel_mem_local_algebra e p
    entryMem := fun p a b => KernelMatrixRepresentation.kernel_entry_mem_singleton_field e p a b
    traceEq := fun p => KernelMatrixRepresentation.fiber_kernel_matrix_trace e p }⟩

end ArithmeticResults.Curves2
