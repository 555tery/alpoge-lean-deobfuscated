/- Reading edition
Collects Galois-theoretic facts about the algebraic closure of ℚ, including countability,
conjugacy of primes over a common prime, lifting automorphisms to ℂ, and a Baire-type
selection for countable covers of fixing groups.
-/

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import P.ExplicitBounds.C.ComplexFieldAutomorphismExtensions

section

namespace ArithBounds.Embedding6

open Matrix

theorem exists_quotient_action_of_compatible_lift {A G Γ : Type} [AddCommGroup A] [AddCommGroup G] [Group Γ]
    {L : AddSubgroup A}
    (π : A →+ G) (hk : π.ker ≤ L) (α : Γ → G →+ G) (h1 : ∀ y, α 1 y = y)
    (hm : ∀ g g' y, α (g * g') y = α g (α g' y))
    (ex : ∀ g a, ∃ a', α g (π a) = π a' ∧ (a ∈ L → a' ∈ L)) :
    ∃ Φ : Γ →* AddMonoid.End (A ⧸ L), ∀ g (a a' : A), α g (π a) = π a' → Φ g a = a' := by
  choose r r1 r2 using ex
  have k : ∀ {a a' : A}, π a = π a' → (a : A ⧸ L) = a' := fun e =>
    QuotientAddGroup.eq_iff_sub_mem.2 (hk (by rw [AddMonoidHom.mem_ker, map_sub, e, sub_self]))
  let φ : Γ → AddMonoid.End (A ⧸ L) := fun g => QuotientAddGroup.lift L
    (AddMonoidHom.mk' (fun a => (r g a : A ⧸ L)) fun a b =>
      k (by rw [map_add, ← r1, ← r1, ← r1, map_add, map_add]))
    fun a ha => (QuotientAddGroup.eq_zero_iff _).2 (r2 g a ha)
  have e : ∀ g (a a' : A), α g (π a) = π a' → φ g a = a' :=
    fun g a a' h => k ((r1 g a).symm.trans h)
  refine ⟨⟨⟨φ, AddMonoidHom.ext fun y => ?_⟩, fun g g' => AddMonoidHom.ext fun y => ?_⟩, e⟩ <;>
    induction y using QuotientAddGroup.induction_on with | H a => ?_
  · exact e 1 a a (h1 _)
  · exact (e _ a _ (by rw [hm, r1, r1])).trans (e g _ _ (r1 g _)).symm

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

open Matrix MvPolynomial
section

theorem exists_coprime_mul_pow_dvd {r : ℕ} (A : ℕ) (hA : A ≠ 0) :
    ∃ k c, c.Coprime r ∧ A ∣ c * r ^ k := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    by_cases h : A.Coprime r
    · exact ⟨0, A, h, by simp⟩
    obtain ⟨B, hB⟩ := Nat.gcd_dvd_left A r
    have importedConstantZero : B ≠ 0 := by rintro rfl; exact hA hB
    have : 1 < A.gcd r := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hA))
      (Ne.symm h)
    obtain ⟨k, c, h₁, h₂⟩ := ih B (by nlinarith [Nat.pos_of_ne_zero importedConstantZero]) importedConstantZero
    refine ⟨k + 1, c, h₁, ?_⟩
    rw [hB, pow_succ, ← mul_assoc, mul_comm (A.gcd r)]
    exact mul_dvd_mul h₂ (Nat.gcd_dvd_right A r)

end

end ArithBounds.Embedding6

end

section

section
open ArithBounds.AbelianVariety2
namespace ArithBounds.Embedding6

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem exists_fixing_group_elem_of_complex_aut (e : RationalAlgebraicClosure →+* ℂ) {K : AlgebraicIntermediateField} {σ : RingAut ℂ}
    (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : absoluteFixingGroup K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ RationalAlgebraicClosure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ RationalAlgebraicClosure := IsAlgClosure.isGalois ℚ RationalAlgebraicClosure
  let _ : Algebra RationalAlgebraicClosure ℂ := e.toAlgebra
  have : IsScalarTower ℚ RationalAlgebraicClosure ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : RationalAlgebraicClosure →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' RationalAlgebraicClosure x) := fun x =>
    (ψ.restrictNormal_commutes RationalAlgebraicClosure x).symm
  exact ⟨⟨(ψ.restrictNormal' RationalAlgebraicClosure).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem complex_aut_comp_fixes_subfield_embedding (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M RationalAlgebraicClosure)) = e.comp (algebraMap M RationalAlgebraicClosure) :=
  RingHom.ext fun z => hσ z z.2

end ArithBounds.Embedding6

end

namespace ArithBounds.Embedding6

open NumberField IntermediateField
section
variable (k : Type) [Field k] [NumberField k] [Algebra k RationalAlgebraicClosure]

theorem isGalois_rational_algebraic_closure : IsGalois k RationalAlgebraicClosure := by
  have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k RationalAlgebraicClosure := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k RationalAlgebraicClosure

instance : SMulCommClass (RationalAlgebraicClosure ≃ₐ[k] RationalAlgebraicClosure) (𝓞 k) (𝓞 RationalAlgebraicClosure) :=
  ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k RationalAlgebraicClosure a * x) = algebraMap k RationalAlgebraicClosure a * g x
  rw [map_mul, g.commutes])⟩

theorem ringOfIntegers_isInvariant :
    Algebra.IsInvariant (𝓞 k) (𝓞 RationalAlgebraicClosure) (RationalAlgebraicClosure ≃ₐ[k] RationalAlgebraicClosure) := ⟨fun x hx => by
  have := isGalois_rational_algebraic_closure k
  have h1 : (x : RationalAlgebraicClosure) ∈ (⊥ : IntermediateField k RationalAlgebraicClosure) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k RationalAlgebraicClosure).toIntAlgHom
      (algebraMap k RationalAlgebraicClosure).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k RationalAlgebraicClosure q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem exists_galois_conj_of_primes_same_under (P Q : Ideal (𝓞 RationalAlgebraicClosure)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : RationalAlgebraicClosure ≃ₐ[k] RationalAlgebraicClosure, ∀ x : 𝓞 RationalAlgebraicClosure, x ∈ Q ↔ g • x ∈ P := by
  have := isGalois_rational_algebraic_closure k
  have := ringOfIntegers_isInvariant k
  let _ : TopologicalSpace (𝓞 RationalAlgebraicClosure) := ⊥
  have : DiscreteTopology (𝓞 RationalAlgebraicClosure) := ⟨rfl⟩
  have : ContinuousSMul (RationalAlgebraicClosure ≃ₐ[k] RationalAlgebraicClosure) (𝓞 RationalAlgebraicClosure) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : RationalAlgebraicClosure) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := RationalAlgebraicClosure ≃ₐ[k] RationalAlgebraicClosure) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

end

end ArithBounds.Embedding6

section
open ArithBounds.AbelianVariety2
namespace ArithBounds.Embedding6

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : AlgebraicIntermediateField} {e : RationalAlgebraicClosure →+* ℂ} {B : AbelianVariety4 M}
    {σ τ : RingAut ℂ}

theorem exists_complex_aut_lifting_aut (e : RationalAlgebraicClosure →+* ℂ) (g : RingAut RationalAlgebraicClosure) :
    ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact exists_complex_aut_extending_field_aut e g

theorem countable_rational_algebraic_closure : Countable RationalAlgebraicClosure :=
  Set.countable_univ_iff.1 ((Algebraic.countable ℚ RationalAlgebraicClosure).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem exists_basic_open_subset_of_countable_cover {ι : Type} [Countable ι] (S₀ : Finset RationalAlgebraicClosure)
    (C : ι → Set (absoluteFixingGroup M))
    (h₁ : ∀ g : absoluteFixingGroup M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : absoluteFixingGroup M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset RationalAlgebraicClosure,
      ∀ g' : absoluteFixingGroup M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : absoluteFixingGroup M) (S : Finset RationalAlgebraicClosure), (∀ z ∈ S₀, g₀.1 z = z) ∧
      ∀ g : absoluteFixingGroup M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := countable_rational_algebraic_closure
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × RationalAlgebraicClosure)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : absoluteFixingGroup M // ∀ z ∈ S₀, g.1 z = z} × Finset RationalAlgebraicClosure),
      ∃ y : {g : absoluteFixingGroup M // ∀ z ∈ S₀, g.1 z = z} × Finset RationalAlgebraicClosure, x.2 ⊆ y.2 ∧
        (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : absoluteFixingGroup M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, hComp10⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 hComp10
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 hInverse14 hConstraint using st
  let x : ℕ → {g : absoluteFixingGroup M // ∀ z ∈ S₀, g.1 z = z} × Finset RationalAlgebraicClosure :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (hInverse14 _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : RationalAlgebraicClosure => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have degree_blockSum_ge : ∀ a b c, ∃ g : RingAut RationalAlgebraicClosure, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : RationalAlgebraicClosure →+* RationalAlgebraicClosure :=
    ⟨⟨⟨G, (degree_blockSum_ge 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (degree_blockSum_ge a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (degree_blockSum_ge 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (degree_blockSum_ge a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : absoluteFixingGroup M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have hStepAux5 : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g hStepAux5
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine hConstraint n (x n) g hStepAux5 (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end ArithBounds.Embedding6

end

namespace ArithBounds.Embedding6

open Complex ComplexConjugate

variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
section

theorem algebraic_complex_in_range_of_embedding (ι : RationalAlgebraicClosure →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ RationalAlgebraicClosure))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

open Complex ComplexConjugate

theorem exists_preimage_of_is_algebraic (e : RationalAlgebraicClosure →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, e y = x := by
  let _ : Algebra RationalAlgebraicClosure ℂ := e.toAlgebra
  have : IsScalarTower ℚ RationalAlgebraicClosure ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral RationalAlgebraicClosure x := (h.tower_top RationalAlgebraicClosure).isIntegral
  exact minpoly.mem_range_of_degree_eq_one RationalAlgebraicClosure x
    (IsAlgClosed.degree_eq_one_of_irreducible RationalAlgebraicClosure (minpoly.irreducible h1))

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : RationalAlgebraicClosure →+* Ω}
variable [IsAlgClosed Ω]

private theorem exists_aut_of_mvPolynomial_equiv [Algebra RationalAlgebraicClosure Ω] {s : Set Ω}
    (hs : IsTranscendenceBasis RationalAlgebraicClosure ((↑) : s → Ω))
    (τ : MvPolynomial s RationalAlgebraicClosure ≃+* MvPolynomial s RationalAlgebraicClosure) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem exists_aut_extending_closure_aut (e : RationalAlgebraicClosure →+* Ω) (σ : RingAut RationalAlgebraicClosure) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis RationalAlgebraicClosure Ω
  obtain ⟨ψ, h⟩ := exists_aut_of_mvPolynomial_equiv hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end ArithBounds.Embedding6

namespace ArithBounds.Embedding6

variable {p : ℕ} [Fact p.Prime]

theorem exists_aut_relating_embeddings {Ω : Type} [Field Ω] [CharZero Ω]
    (e e' : RationalAlgebraicClosure →+* Ω) :
    ∃ σ : RingAut RationalAlgebraicClosure, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ RationalAlgebraicClosure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ RationalAlgebraicClosure := IsAlgClosure.isGalois ℚ RationalAlgebraicClosure
  let _ : Algebra RationalAlgebraicClosure Ω := e.toAlgebra
  have : IsScalarTower ℚ RationalAlgebraicClosure Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' RationalAlgebraicClosure).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes RationalAlgebraicClosure z⟩

end ArithBounds.Embedding6

end
