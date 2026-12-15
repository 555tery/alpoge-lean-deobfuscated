/- Reading edition
Proves that both the standard-certificate predicate and the polynomial-system predicate on
complex sequences are complement-closed computably definable, and packages both results
from the computable polynomial, relation, and function closure structures.
-/

import P.Arithmetic.D.DefinableCertificateEvaluations

noncomputable section

namespace ArithmeticCore.SearchHeights2

open V.SchemeSetting2

namespace CertificateDefinabilityStep

theorem bidefinable_poly_system_pred (cl : PolyFamilyClosure) (dl : DiophantineRelationClosure) (hTLeL : DefinableFunctionClosure) :
    IsDecidableDiophantine fun (a : (ℕ × List ℕ) × List SearchProcedure2) η => HasCoordinateRelations a.1.1 a.1.2 a.2 η := by
  have hTPow5 : Primrec fun p : ((ℕ × List ℕ) × List SearchProcedure2) × ℕ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmem : PrimrecPred fun p : ((ℕ × List ℕ) × List SearchProcedure2) × ℕ => p.2 ∈ p.1.1.2 :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.list_idxOf.comp Primrec.snd hTPow5) (Primrec.list_length.comp hTPow5)).of_eq
      fun _ => List.idxOf_lt_length_iff
  have hQ : Primrec fun p : ((ℕ × List ℕ) × List SearchProcedure2) × ℕ => p.1.2.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := definable_search_relation cl hTLeL hQ (hTLeL.var Computable.snd) (interp_representativeOrZero hTLeL hTPow5)
  exact definable_pred_congr (hTLeL.below (hTLeL.or (definable_pred_of_primrec_pred dl hmem) hs)
    (Primrec.fst.comp Primrec.fst).to_comp).1 fun _ _ => Iff.rfl

theorem bidefinable_certificate_standard (cl : PolyFamilyClosure) (dl : DiophantineRelationClosure) (hTLeL : DefinableFunctionClosure) :
    IsDecidableDiophantine fun (a : CertificateData) η => a.2.IsValidCertificate a.1.1 a.1.2 η := by
  have hlen : Primrec fun a : CertificateData => a.2.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have c1 : IsDecidableDiophantine fun (a : CertificateData) x => a.2.1.val (selectCoordinates a.1.2 x) ≠ 0 :=
    definable_pred_congr (hTLeL.not (hTLeL.eq (definable_cert_head_val hTLeL) (hTLeL.int (Computable.const 0)))) fun _ _ => by simp
  have c2 : IsDecidableDiophantine fun (a : CertificateData) x => a.2.coord2 a.1.1 a.1.2 x 0 = 1 :=
    definable_pred_congr (hTLeL.eq (definable_fun_comp_primrec hTLeL (definable_cert_coord hTLeL) (Primrec.id.pair (Primrec.const 0)))
      (hTLeL.int (Computable.const 1))) fun _ _ => by simp
  have finiteness_branch_of_auxiliary_results : IsDecidableDiophantine fun (a : CertificateData) (_ : ℕ → ℂ) => a.2.2.2.1.length = a.2.2.1.length :=
    definable_pred_of_primrec_pred dl (PrimrecRel.comp Primrec.eq
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) hlen)
  have slotLabels : IsDecidableDiophantine fun (a : CertificateData) x => ∀ j < a.2.2.1.length, a.2.coord2 a.1.1 a.1.2 x j ≠ 0 ∧
      IsSimpleRootRelation (a.2.2.2.1.getD j []) (a.2.coord2 a.1.1 a.1.2 x j) (selectCoordinates a.1.2 x) := by
    have r1 : IsDecidableDiophantine fun (p : CertificateData × ℕ) x => p.1.2.coord2 p.1.1.1 p.1.1.2 x p.2 ≠ 0 :=
      definable_pred_congr (hTLeL.not (hTLeL.eq (definable_cert_coord hTLeL) (hTLeL.int (Computable.const 0)))) fun _ _ => by simp
    have hQ : Primrec fun p : CertificateData × ℕ => p.1.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) Primrec.snd
    have r2 : IsDecidableDiophantine fun (p : CertificateData × ℕ) x =>
        IsSimpleRootRelation (p.1.2.2.2.1.getD p.2 []) (p.1.2.coord2 p.1.1.1 p.1.1.2 x p.2) (selectCoordinates p.1.1.2 x) :=
      definable_search_relation cl hTLeL hQ (definable_cert_coord hTLeL)
        (definable_fun_comp_primrec hTLeL (definable_cert_select_coords hTLeL) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    exact (hTLeL.below (hTLeL.and r1 r2) hlen.to_comp).1
  have widthFactor : IsDecidableDiophantine fun (a : CertificateData) x =>
      ∀ i < a.1.1, x i = 0 ∨ ∃ j < a.2.2.1.length, x i = a.2.coord2 a.1.1 a.1.2 x j := by
    have s : IsDecidableDiophantine fun (q : (CertificateData × ℕ) × ℕ) x => x q.1.2 = q.1.1.2.coord2 q.1.1.1.1 q.1.1.1.2 x q.2 :=
      hTLeL.eq (hTLeL.var (Primrec.snd.comp Primrec.fst).to_comp)
        (definable_fun_comp_primrec hTLeL (definable_cert_coord hTLeL) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    have z : IsDecidableDiophantine fun (p : CertificateData × ℕ) x => x p.2 = 0 :=
      definable_pred_congr (hTLeL.eq (hTLeL.var Computable.snd) (hTLeL.int (Computable.const 0))) fun _ _ => by simp
    exact (hTLeL.below (hTLeL.or z (hTLeL.below s (hlen.comp Primrec.fst).to_comp).2) primrec_cert_dim.to_comp).1
  have hPowerLower2 : IsDecidableDiophantine fun (a : CertificateData) x => ∀ l < a.1.2.length, IsSimpleRootRelation (a.2.2.2.2.2.2.1.getD l [])
      (selectCoordinates a.1.2 x l) (selectCoordinates (List.range a.1.2.length) fun i =>
        a.2.tripleForm a.1.1 a.1.2 x (i + 1) / a.2.tripleForm a.1.1 a.1.2 x 0) := by
    have hQ : Primrec fun p : CertificateData × ℕ => p.1.2.2.2.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))) Primrec.snd
    have hψ : HasDefinableGraph fun (q : (CertificateData × ℕ) × ℕ) x =>
        q.1.1.2.tripleForm q.1.1.1.1 q.1.1.1.2 x (q.2 + 1) / q.1.1.2.tripleForm q.1.1.1.1 q.1.1.1.2 x 0 :=
      hTLeL.div (definable_fun_comp_primrec hTLeL (definable_cert_triple_form hTLeL) ((Primrec.fst.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))
        (definable_fun_comp_primrec hTLeL (definable_cert_triple_form hTLeL) ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0)))
    have hpk := hTLeL.pick (T := fun p : CertificateData × ℕ => List.range p.1.1.2.length)
      (Primrec.list_range.comp (Primrec.list_length.comp (primrec_cert_indices.comp Primrec.fst))).to_comp hψ
    exact (hTLeL.below (definable_search_relation cl hTLeL hQ (definable_cert_select_coords hTLeL) hpk)
      (Primrec.list_length.comp primrec_cert_indices).to_comp).1
  have hExp : Primrec fun ν : (CertificateData × ℕ) × ℕ => ν.1.1.2.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
  have he : Primrec fun ν : (CertificateData × ℕ) × ℕ => (ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, []) :=
    (Primrec.list_getD (0, [])).comp ((Primrec.list_getD []).comp hExp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hL : HasDefinableGraph fun (ν : (CertificateData × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      (((ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, [])).1 : ℂ) + 1 :=
    interp_congr (interp_natCast hTLeL (Primrec.succ.comp (Primrec.fst.comp he))) fun _ _ => by simp
  have ha : Primrec fun z : (((CertificateData × ℕ) × ℕ) × (SearchProcedure2 × List (List ℕ))) × ℕ => z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec fun z : (((CertificateData × ℕ) × ℕ) × (SearchProcedure2 × List (List ℕ))) × ℕ => z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hVal2 := hTLeL.val (Primrec.fst.comp (Primrec.snd (α := (CertificateData × ℕ) × ℕ) (β := SearchProcedure2 × List (List ℕ)))).to_comp
    (hTLeL.div (definable_fun_comp_primrec hTLeL (definable_cert_coord hTLeL) (ha.pair Primrec.snd)) (definable_fun_comp_primrec hTLeL (definable_cert_coord hTLeL) (ha.pair hb)))
  have hrange : Primrec fun w : ((CertificateData × ℕ) × ℕ) × (SearchProcedure2 × List (List ℕ)) => List.range w.1.1.1.2.2.2.2.1 :=
    Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))
  have hProdBound := hTLeL.prod (definable_fun_comp_primrec hTLeL (definable_cert_list_eval cl hTLeL) (ha.pair (hb.pair ((Primrec.list_getD []).comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))) hrange.to_comp
  have hsum := hTLeL.sum (hTLeL.mul hVal2 hProdBound) (Primrec.snd.comp he).to_comp
  have hLowerBound6 := (hTLeL.below (hTLeL.below (hTLeL.eq (hTLeL.mul hL (definable_fun_comp_primrec hTLeL (definable_cert_triple_form hTLeL) Primrec.fst)) hsum)
    (hlen.comp Primrec.fst).to_comp).1 (Primrec.succ.comp (Primrec.list_length.comp primrec_cert_indices)).to_comp).1
  exact definable_pred_congr (hTLeL.and c1 (hTLeL.and c2 (hTLeL.and finiteness_branch_of_auxiliary_results (hTLeL.and slotLabels (hTLeL.and widthFactor (hTLeL.and hPowerLower2 hLowerBound6))))))
    fun _ _ => Iff.rfl

end CertificateDefinabilityStep

theorem bidefinable_certificate_package : CertificateDefinabilityStep := fun cl dl hTLeL =>
  ⟨CertificateDefinabilityStep.bidefinable_certificate_standard cl dl hTLeL, CertificateDefinabilityStep.bidefinable_poly_system_pred cl dl hTLeL⟩

end ArithmeticCore.SearchHeights2
