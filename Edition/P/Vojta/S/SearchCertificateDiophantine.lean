/- Reading edition
Introduces the parameter type for search keys and proves, under the quantitative and
trichotomy inputs, that existence of a search certificate is a uniformly Diophantine
predicate.
-/

import P.Vojta.D.DiophantineIntegralityCertificates
noncomputable section
namespace ArithmeticCore.Vojta.SlotIndexDiophantine
open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable
open scoped Classical

abbrev SearchKey : Type := (List SearchProcedure2 × ℕ × ℕ × ℕ) × SearchProcedure2

theorem search_certificate_diophantine (T : AuxiliaryInputs) (C : Vojta.DefinableClosedUnderNot) :
    IsDiophantineRel fun (a : List SearchProcedure2 × ℕ × ℕ × ℕ) (_ : ℕ → ℂ) => Vojta.searchCertificateExists a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hc : HasDefinableGraph fun (q : SearchKey × ℕ) w => prepend (w 1) (fun i => w (2 * i)) q.2 :=
    T.term.cons (φ := fun (_ : SearchKey) w => w 1) (ψ := fun (q : SearchKey × ℕ) w => w (2 * q.2))
      (T.term.var (Computable.const 1)) (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp)
  have hVal2 : HasDefinableGraph fun (b : SearchKey) w => b.2.val (prepend (w 1) fun i => w (2 * i)) :=
    T.term.val (c := fun b : SearchKey => b.2) Computable.snd hc
  have S1 : IsDecidableDiophantine fun (b : SearchKey) w => b.2.val (prepend (w 1) fun i => w (2 * i)) ≠ 0 :=
    decidable_ne T hVal2 (interp_tree_zero T)
  have hWitness : Primrec fun s : SearchKey × ℕ => if s.2 = 0 then 1 else 2 * (s.2 - 1) :=
    Primrec.ite (primrec_eq_zero.comp Primrec.snd) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
  have hNF : IsDiophantineRel fun (b : SearchKey) w => ∃ x, Vojta.Proj b.1.1 b.1.2.1 x ∧ Vojta.HasNonzeroEvenAndOddCoordinates b.1.2.1 x ∧
      Vojta.oddIntegralityCertificate b.1.2.1 x b.1.2.2.1 b.1.2.2.2 (fun i => prepend (w 1) (fun i => w (2 * i)) (i + 1))
        (prepend (w 1) (fun i => w (2 * i)) 0) :=
    diophantine_comp_reindex T (diophantine_proj_certificate T) (f := fun b : SearchKey => b.1) Computable.fst hWitness.to_comp fun b w => by simp
  have WeightedMaximum := C SearchKey _ hNF
  have hKPow : IsDiophantineRel fun (b : SearchKey) γ => ∃ τ, b.2.val (prepend τ γ) ≠ 0 :=
    diophantine_congr2 (diophantine_exists_interleave T S1.1) fun b γ => by
      simp only [mix_rows_one3, mix_rows_even4]
      exact exists_scalar_iff_exists_seq
  have E2 : IsDiophantineRel fun (b : SearchKey) γ => ¬∃ τ, b.2.val (prepend τ γ) ≠ 0 ∧ ¬∃ x, Vojta.Proj b.1.1 b.1.2.1 x ∧
      Vojta.HasNonzeroEvenAndOddCoordinates b.1.2.1 x ∧ Vojta.oddIntegralityCertificate b.1.2.1 x b.1.2.2.1 b.1.2.2.2 γ τ :=
    C SearchKey _ (diophantine_congr2 (diophantine_exists_interleave T (T.exElim.and S1.1 WeightedMaximum)) fun b γ => by
      simp only [mix_rows_one3, mix_rows_even4]
      exact exists_scalar_iff_exists_seq)
  have hCountAny := T.exElim.any (l := fun a : List SearchProcedure2 × ℕ × ℕ × ℕ => searchProceduresUpTo a.2.2.2) (T.exElim.and hKPow E2)
    (computable_permIndex.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hodd := diophantine_comp_reindex T hCountAny (f := fun a : List SearchProcedure2 × ℕ × ℕ × ℕ => a)
    (v := fun s : (List SearchProcedure2 × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1) Computable.id
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
    (S := fun a w => ∃ p ∈ searchProceduresUpTo a.2.2.2, (∃ τ, p.val (prepend τ fun i => w (2 * i + 1)) ≠ 0) ∧
      ¬∃ τ, p.val (prepend τ fun i => w (2 * i + 1)) ≠ 0 ∧ ¬∃ x, Vojta.Proj a.1 a.2.1 x ∧ Vojta.HasNonzeroEvenAndOddCoordinates a.2.1 x ∧
        Vojta.oddIntegralityCertificate a.2.1 x a.2.2.1 a.2.2.2 (fun i => w (2 * i + 1)) τ) fun _ _ => Iff.rfl
  refine diophantine_congr2 (diophantine_exists_interleave T hodd) fun a _ => ?_
  simp only [mix_rows_odd3]
  constructor
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, mem_permIndex_iff.2 hp, h1, ?_⟩
    rintro ⟨τ, hτ, hn⟩
    exact hn (h2 τ hτ)
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, mem_permIndex_iff.1 hp, h1, fun τ hτ => ?_⟩
    by_contra hn
    exact h2 ⟨τ, hτ, hn⟩

end ArithmeticCore.Vojta.SlotIndexDiophantine
