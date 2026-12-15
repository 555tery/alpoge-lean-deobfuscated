/- Reading edition
Unfolds an odd integrality certificate into a single clause with an existential nonzero
witness and shows projection, compression, and certificate relations are Diophantine or
decidable by assembling earlier combinators.
-/

import P.Vojta.D.DiophantineClosureCombinators
noncomputable section
namespace ArithmeticCore.Vojta.SlotIndexDiophantine
open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable
open scoped Classical

theorem diophantine_proj (T : AuxiliaryInputs) : IsDiophantineRel fun (a : List SearchProcedure2 × ℕ) x => Vojta.Proj a.1 a.2 x := by
  have hWitness : Primrec fun s : (List SearchProcedure2 × ℕ) × ℕ => if s.2 < 2 * s.1.2 then 2 * s.2 else 2 * s.2 + 1 :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
  have hR : IsDiophantineRel fun (a : List SearchProcedure2 × ℕ) w =>
      HasAuxiliarySolution a.1 fun i => w (if i < 2 * a.2 then 2 * i else 2 * i + 1) :=
    diophantine_comp_reindex T diophantine_searchVal (f := fun a : List SearchProcedure2 × ℕ => a.1) Computable.fst hWitness.to_comp fun _ _ => Iff.rfl
  refine diophantine_congr2 (diophantine_exists_interleave T hR) fun a x => ?_
  have e : ∀ y : ℕ → ℂ, (fun i => interleave6 x y (if i < 2 * a.2 then 2 * i else 2 * i + 1)) =
      fun i => if i < 2 * a.2 then x i else y i := fun y => by
    funext i
    split_ifs <;> simp
  show (∃ y, _) ↔ _
  exact exists_congr fun y => by rw [e y]

theorem decidable_weightClassCompression (T : AuxiliaryInputs) : IsDecidableDiophantine fun (r : ℕ) x => Vojta.HasNonzeroEvenAndOddCoordinates r x := by
  have h1 : IsDecidableDiophantine fun (p : ℕ × ℕ) x => x (2 * p.2) ≠ 0 :=
    decidable_ne T (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp) (interp_tree_zero T)
  have h2 : IsDecidableDiophantine fun (p : ℕ × ℕ) x => x (2 * p.2 + 1) ≠ 0 :=
    decidable_ne T (T.term.var (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp)
      (interp_tree_zero T)
  exact definable_predicate_congr (T.term.and (T.term.below h1 (n := fun r : ℕ => r) Computable.id).2
    (T.term.below h2 (n := fun r : ℕ => r) Computable.id).2) fun _ _ => Iff.rfl

def certificateClause (r n N l i e : ℕ) (x γ : ℕ → ℂ) (τ f : ℂ) : Prop :=
  x (2 * l + 1) = 0 ∨ Vojta.ApproximationCondition N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n)
    fun u => if u % 2 = 0 then γ (u / 2) else Vojta.truncateCoordinates r x u / x (2 * l + 1)

theorem negative_iff_exists_nonzero_witness (r : ℕ) (x : ℕ → ℂ) (n N : ℕ) (γ : ℕ → ℂ) (τ : ℂ) :
    Vojta.oddIntegralityCertificate r x n N γ τ ↔ ∃ f, f ≠ 0 ∧ ∀ l < r, ∀ i < r, ∀ e ≤ 1, certificateClause r n N l i e x γ τ f := Iff.rfl

abbrev ClauseIndex : Type := (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ

theorem decidable_certificateClause (T : AuxiliaryInputs) : IsDecidableDiophantine fun (p : ClauseIndex) w =>
    certificateClause p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2 (fun k => w (2 * (2 * k + 1)))
      (fun k => w (2 * (2 * (k + 1)))) (w (2 * 0)) (w 1) := by
  have pa : Primrec fun p : ClauseIndex => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pr : Primrec fun p : ClauseIndex => p.1.1.1.1 := Primrec.fst.comp pa
  have dominanceTransferBound : Primrec fun p : ClauseIndex => p.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp pa)
  have shiftedPoint : Primrec fun p : ClauseIndex => p.1.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp pa)
  have pl : Primrec fun p : ClauseIndex => p.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have pi : Primrec fun p : ClauseIndex => p.1.2 := Primrec.snd.comp Primrec.fst
  have normalize_permutation_endpoints : Primrec fun p : ClauseIndex => p.2 := Primrec.snd
  have evalTwo : ∀ {γ : Type} [Primcodable γ] {g : γ → ℕ}, Primrec g → Primrec fun c => 2 * (2 * g c + 1) :=
    fun hg => Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hg))
  have hxl : HasDefinableGraph fun (p : ClauseIndex) w => w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) :=
    T.term.var (evalTwo (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) pl))).to_comp
  have hxi : HasDefinableGraph fun (p : ClauseIndex) w => w (2 * (2 * (2 * p.1.2) + 1)) :=
    T.term.var (evalTwo (Primrec.nat_mul.comp (Primrec.const 2) pi)).to_comp
  have hτ : HasDefinableGraph fun (_ : ClauseIndex) w => w (2 * 0) := T.term.var (Computable.const (2 * 0))
  have hf : HasDefinableGraph fun (_ : ClauseIndex) w => w 1 := T.term.var (Computable.const 1)
  have hy : HasDefinableGraph fun (p : ClauseIndex) w => w 1 * w (2 * (2 * (2 * p.1.2) + 1)) ^ p.1.1.1.2.1 * w (2 * 0) ^ p.2 /
      w (2 * (2 * (2 * p.1.1.2 + 1) + 1)) ^ p.1.1.1.2.1 :=
    T.term.div (T.term.mul (T.term.mul hf (T.term.pow hxi dominanceTransferBound.to_comp)) (T.term.pow hτ normalize_permutation_endpoints.to_comp))
      (T.term.pow hxl dominanceTransferBound.to_comp)
  have hγ : HasDefinableGraph fun (q : ClauseIndex × ℕ) w => w (2 * (2 * (q.2 / 2 + 1))) :=
    T.term.var (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.succ.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2))))).to_comp
  have hEstimate : HasDefinableGraph fun (q : ClauseIndex × ℕ) w => Vojta.truncateCoordinates q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 :=
    T.term.comp (term_cutOut T) (f := fun q : ClauseIndex × ℕ => (q.1.1.1.1.1, q.2))
      (v := fun s : (ClauseIndex × ℕ) × ℕ => 2 * (2 * s.2 + 1))
      (Primrec.pair (pr.comp Primrec.fst) Primrec.snd).to_comp (evalTwo Primrec.snd).to_comp
  have hInterpTree : HasDefinableGraph fun (q : ClauseIndex × ℕ) w => w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.var (evalTwo (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (pl.comp Primrec.fst)))).to_comp
  have hz : HasDefinableGraph fun (q : ClauseIndex × ℕ) w => if q.2 % 2 = 0 then w (2 * (2 * (q.2 / 2 + 1))) else
      Vojta.truncateCoordinates q.1.1.1.1.1 (fun k => w (2 * (2 * k + 1))) q.2 / w (2 * (2 * (2 * q.1.1.1.2 + 1) + 1)) :=
    T.term.ite (b := fun q : ClauseIndex × ℕ => q.2 % 2 = 0)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).computablePred
      hγ (T.term.div hEstimate hInterpTree)
  have h0 := decidable_eq_zero2 T hxl
  have hc := decidable_growthParameters T (N := fun p : ClauseIndex => p.1.1.1.2.2) shiftedPoint.to_comp hy hz
  exact definable_predicate_congr (T.term.or h0 hc) fun p w => Iff.rfl

theorem diophantine_integralityCertificate (T : AuxiliaryInputs) : IsDiophantineRel fun (b : ℕ × ℕ × ℕ) u =>
    Vojta.oddIntegralityCertificate b.1 (fun i => u (2 * i + 1)) b.2.1 b.2.2 (fun i => u (2 * (i + 1))) (u 0) := by
  have h2 := definable_forall_le T (decidable_certificateClause T) (n := fun _ => 1) (Computable.const 1)
  have h1 := (T.term.below h2 (n := fun q : (ℕ × ℕ × ℕ) × ℕ => q.1.1)
    (Primrec.fst.comp Primrec.fst).to_comp).1
  have h0 := (T.term.below h1 (n := fun b : ℕ × ℕ × ℕ => b.1) Computable.fst).1
  have hf := decidable_ne T (T.term.var (f := fun _ : ℕ × ℕ × ℕ => 1) (Computable.const 1)) (interp_tree_zero T)
  refine diophantine_congr2 (diophantine_exists_interleave T (T.term.and hf h0).1) fun b u => ?_
  simp only [mix_rows_one3, mix_rows_even4, Nat.mul_zero, mixRows_zero, negative_iff_exists_nonzero_witness]
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ => f, hf, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y 0, hy, h⟩

theorem diophantine_proj_certificate (T : AuxiliaryInputs) : IsDiophantineRel fun (a : List SearchProcedure2 × ℕ × ℕ × ℕ) z => ∃ x, Vojta.Proj a.1 a.2.1 x ∧
    Vojta.HasNonzeroEvenAndOddCoordinates a.2.1 x ∧ Vojta.oddIntegralityCertificate a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0) := by
  have odd : Computable fun s : (List SearchProcedure2 × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1 :=
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
  have hP : IsDiophantineRel fun (a : List SearchProcedure2 × ℕ × ℕ × ℕ) w => Vojta.Proj a.1 a.2.1 fun i => w (2 * i + 1) :=
    diophantine_comp_reindex T (diophantine_proj T) (f := fun a : List SearchProcedure2 × ℕ × ℕ × ℕ => (a.1, a.2.1))
      (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)) odd fun _ _ => Iff.rfl
  have hL : IsDiophantineRel fun (a : List SearchProcedure2 × ℕ × ℕ × ℕ) w => Vojta.HasNonzeroEvenAndOddCoordinates a.2.1 fun i => w (2 * i + 1) :=
    diophantine_comp_reindex T (decidable_weightClassCompression T).1 (f := fun a : List SearchProcedure2 × ℕ × ℕ × ℕ => a.2.1)
      (Computable.fst.comp Computable.snd) odd fun _ _ => Iff.rfl
  have hN : IsDiophantineRel fun (a : List SearchProcedure2 × ℕ × ℕ × ℕ) w =>
      Vojta.oddIntegralityCertificate a.2.1 (fun i => w (2 * i + 1)) a.2.2.1 a.2.2.2 (fun i => w (2 * (i + 1))) (w 0) :=
    diophantine_comp_reindex T (diophantine_integralityCertificate T) (f := fun a : List SearchProcedure2 × ℕ × ℕ × ℕ => a.2)
      (v := fun s : (List SearchProcedure2 × ℕ × ℕ × ℕ) × ℕ => s.2) Computable.snd Computable.snd fun _ _ => Iff.rfl
  refine diophantine_congr2 (diophantine_exists_interleave T (T.exElim.and hP (T.exElim.and hL hN))) fun a z => ?_
  simp only [mix_rows_odd3, mix_rows_even4, mixRows_zero]

end ArithmeticCore.Vojta.SlotIndexDiophantine
