/- Reading edition
Inducts over selected coordinates to construct a common zero whose coordinates are bounded
natural numbers or roots of bounded nonzero specialized polynomials.
-/

module
public import P.Arithmetic.E.EffectiveCommonZeroCertificateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.HeightGrowth
open MvPolynomial StatementData ArithmeticCore.V.Vojta
open Fintype (card)

namespace CoordinateCertificateInduction

theorem bounded_rename_of_injective22 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem map_aeval_map_rename {σ τ F : Type} [CommRing F] (P : Polynomial (MvPolynomial σ ℤ)) (ρ : σ → τ)
    (v : τ → F) :
    (P.map (rename ρ).toRingHom).map (aeval v).toRingHom = P.map (aeval (v ∘ ρ)).toRingHom := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun q => by
    change aeval v (rename ρ q) = aeval (v ∘ ρ) q
    rw [aeval_rename]

theorem promote_option_var_injective {γ ι : Type} : Function.Injective (promoteOptionVar : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι) := by
  rintro (a | _ | a) (b | _ | b) h <;> simp_all [promoteOptionVar]

def restoreDistinguishedVar {γ ι : Type} (l : ι) : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι :=
  Sum.elim (Sum.elim Sum.inl fun _ => Sum.inr l) fun i => Sum.inr i.1

theorem restore_distinguished_var_injective {γ ι : Type} (l : ι) : Function.Injective (restoreDistinguishedVar (γ := γ) l) := by
  rintro ((a | _) | ⟨a, ha⟩) ((b | _) | ⟨b, hb⟩) h <;> simp only [restoreDistinguishedVar, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq] at h ⊢
  · exact h
  · exact hb h.symm
  · exact ha h
  · exact Subtype.ext h

def CoordinateCertificate {γ ι F : Type} [Field F] (E : ℕ) (c : γ → F) (y : ι → AlgebraicClosure F) (n : ι → ℕ)
    (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (l : ι) : Prop :=
  y l = n l ∨ ((P l).natDegree ≤ E ∧ (∀ k, Bounded2 E ((P l).coeff k)) ∧
    (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
    Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0)

theorem normalize_with_positions (hStepDistLe : BoundedCoordinateElimination) (m : ℕ) : ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F]
    [CharZero F] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F) (S : Finset ι), S.card = m →
    card ι ≤ M → (∀ i, Bounded2 g (Y i)) → ArithmeticCore.HeightGrowth.HasCommonZeroAt Y (algebraMap F (AlgebraicClosure F) ∘ c) →
    ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧
      ∀ l, n l ≤ ArithmeticCore.HeightGrowth.certificateBound M g ∧ (l ∈ S → CoordinateCertificate (ArithmeticCore.HeightGrowth.certificateBound M g) c y n P l) := by
  induction m with
  | zero =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS _ _ hSolution
    obtain ⟨y, hy⟩ := hSolution
    refine ⟨y, 0, 0, hy, fun l => ⟨Nat.zero_le _, fun hl => ?_⟩⟩
    simp [Finset.card_eq_zero.mp hS] at hl
  | succ m ih =>
    intro γ ι κ F _ _ _ _ _ M g Y c S hS hM hY hSolution
    classical
    obtain ⟨l, hl⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS' : (S.erase l).card = m := by rw [Finset.card_erase_of_mem hl, hS]; rfl
    set φ := Equiv.optionSubtypeNe l
    set Y' : κ → MvPolynomial (γ ⊕ Option {i // i ≠ l}) ℤ := fun k => rename (Sum.map id φ.symm) (Y k) with hY'
    have hinj : Function.Injective (Sum.map id φ.symm : γ ⊕ ι → _) :=
      Sum.map_injective.mpr ⟨Function.injective_id, φ.symm.injective⟩
    have hM' : card (Option {i // i ≠ l}) ≤ M := by rw [Fintype.card_congr φ]; exact hM
    have hBounded7 : ∀ k, Bounded2 g (Y' k) := fun k => bounded_rename_of_injective22 hinj (hY k)
    have hcomp : ∀ w : ι → AlgebraicClosure F,
        Sum.elim (algebraMap F _ ∘ c) (w ∘ φ) ∘ Sum.map id φ.symm = Sum.elim (algebraMap F _ ∘ c) w := by
      intro w; funext x; rcases x with j | i <;> simp
    rcases hStepDistLe γ {i // i ≠ l} κ F M g Y' c hM' hBounded7 with ⟨t, ht, hTEval⟩ | ⟨Q, hQDegLe, hQb, hQNeZero6, hIsRoot⟩
    ·
      set S'' : Finset {i // i ≠ l} := (S.erase l).subtype (· ≠ l)
      have hS'' : S''.card = m := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi => Finset.ne_of_mem_erase hi, hS']
      obtain ⟨y', n', P', hy', h'⟩ := ih (γ ⊕ Unit) {i // i ≠ l} κ F M g (fun k => rename promoteOptionVar (Y' k))
        (Sum.elim c fun _ => (t : F)) S'' hS'' ((Fintype.card_subtype_le _).trans hM)
        (fun k => bounded_rename_of_injective22 promote_option_var_injective (hBounded7 k)) hTEval
      set ρ : (γ ⊕ Unit) ⊕ {i // i ≠ l} → γ ⊕ ι := restoreDistinguishedVar l
      have hρ : Function.Injective ρ := restore_distinguished_var_injective l
      let y : ι → AlgebraicClosure F := fun i => if h : i = l then (t : AlgebraicClosure F) else y' ⟨i, h⟩
      let n : ι → ℕ := fun i => if h : i = l then t else n' ⟨i, h⟩
      let P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ) :=
        fun i => if h : i = l then 0 else (P' ⟨i, h⟩).map (rename ρ).toRingHom
      have hCompEq : (Sum.elim (algebraMap F _ ∘ Sum.elim c fun _ => (t : F)) y' ∘ promoteOptionVar) ∘ Sum.map id φ.symm =
          Sum.elim (algebraMap F _ ∘ c) y := by
        funext x
        rcases x with j | i
        · simp [promoteOptionVar]
        · by_cases hi : i = l
          · subst hi; simp [φ, promoteOptionVar, y]
          · simp [φ, promoteOptionVar, y, hi, Equiv.optionSubtypeNe_symm_of_ne hi]
      have hElimComp : (Sum.elim c fun i => (n i : F)) ∘ ρ = Sum.elim (Sum.elim c fun _ => (t : F)) fun i => (n' i : F) := by
        funext x
        rcases x with (j | _) | ⟨j, hj⟩
        · simp [ρ, restoreDistinguishedVar]
        · simp [ρ, restoreDistinguishedVar, n]
        · simp [ρ, restoreDistinguishedVar, n, hj]
      refine ⟨y, n, P, fun k => ?_, fun i => ⟨?_, fun hiS => ?_⟩⟩
      · have := hy' k
        rwa [hY', aeval_rename, aeval_rename, hCompEq] at this
      · by_cases hi : i = l
        · simpa [n, hi] using ht
        · simpa [n, hi] using (h' ⟨i, hi⟩).1
      · by_cases hi : i = l
        · left; simp [y, n, hi]
        · have hmem : (⟨i, hi⟩ : {i // i ≠ l}) ∈ S'' := Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨hi, hiS⟩)
          rcases (h' ⟨i, hi⟩).2 hmem with h1 | ⟨hd, hb, h0, hr⟩
          · left; simpa [y, n, hi] using h1
          · right
            simp only [y, P, hi, ↓reduceDIte]
            rw [map_aeval_map_rename, hElimComp]
            refine ⟨Polynomial.natDegree_map_le.trans hd, fun k => ?_, h0, hr⟩
            rw [Polynomial.coeff_map]
            exact bounded_rename_of_injective22 hρ (hb k)
    · obtain ⟨y, n, P, hy, h⟩ := ih γ ι κ F M g Y c (S.erase l) hS' hM hY hSolution
      refine ⟨y, n, fun i => if i = l then Q.map (rename Sum.inl).toRingHom else P i, hy, fun i => ⟨(h i).1, ?_⟩⟩
      intro hi
      by_cases hIL : i = l
      · subst hIL
        have hMapEq : (Q.map (rename Sum.inl).toRingHom).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom =
            Q.map (aeval c).toRingHom := by
          rw [map_aeval_map_rename]; rfl
        right
        simp only [↓reduceIte, hMapEq]
        refine ⟨Polynomial.natDegree_map_le.trans hQDegLe, fun k => ?_, hQNeZero6, ?_⟩
        · rw [Polynomial.coeff_map]; exact bounded_rename_of_injective22 Sum.inl_injective (hQb k)
        · have := hIsRoot (y ∘ φ) fun k => by
            rw [hY', aeval_rename, hcomp]; exact hy k
          simpa [φ] using this
      · have := (h i).2 (Finset.mem_erase.mpr ⟨hIL, hi⟩)
        simpa only [CoordinateCertificate, hIL, ↓reduceIte] using this

end CoordinateCertificateInduction

theorem coordinate_certificates_of_step : CoordinateCertificateInduction := by
  intro hStepDistLe γ ι κ F _ _ _ _ _ M g Y c hM hY hSolution
  obtain ⟨y, n, P, hy, h⟩ := CoordinateCertificateInduction.normalize_with_positions hStepDistLe _ γ ι κ F M g Y c Finset.univ rfl hM hY hSolution
  exact ⟨y, n, P, hy, fun l => ⟨(h l).1, (h l).2 (Finset.mem_univ l)⟩⟩

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.HeightGrowth
