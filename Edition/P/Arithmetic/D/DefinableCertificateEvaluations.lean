/- Reading edition
Proves primitive recursiveness of the dimension and index projections on certificate data
and establishes computable definability of the coordinate selection, head polynomial
evaluation, and indexed evaluation functions associated with a certificate.
-/

import P.Arithmetic.D.DefinabilityOfSearchPredicates

noncomputable section

namespace ArithmeticCore.SearchHeights2.CertificateDefinabilityStep

open V.SchemeSetting2

abbrev CertificateData : Type := (ℕ × List ℕ) × Certificate

theorem primrec_cert_dim : Primrec fun a : CertificateData => a.1.1 := Primrec.fst.comp Primrec.fst

theorem primrec_cert_indices : Primrec fun a : CertificateData => a.1.2 := Primrec.snd.comp Primrec.fst

theorem definable_cert_select_coords (hTLeL : DefinableFunctionClosure) : HasDefinableGraph fun (p : CertificateData × ℕ) x => selectCoordinates p.1.1.2 x p.2 :=
  interp_representativeOrZero hTLeL primrec_cert_indices

theorem definable_cert_head_val (hTLeL : DefinableFunctionClosure) : HasDefinableGraph fun (a : CertificateData) x => a.2.1.val (selectCoordinates a.1.2 x) :=
  hTLeL.val (Primrec.fst.comp Primrec.snd).to_comp (definable_cert_select_coords hTLeL)

theorem definable_cert_coord (hTLeL : DefinableFunctionClosure) : HasDefinableGraph fun (p : CertificateData × ℕ) x => p.1.2.coord2 p.1.1.1 p.1.1.2 x p.2 := by
  have h1 : HasDefinableGraph fun (p : CertificateData × ℕ) (x : ℕ → ℂ) => 1 / p.1.2.1.val (selectCoordinates p.1.1.2 x) :=
    interp_congr (hTLeL.div (hTLeL.int (Computable.const 1)) (definable_fun_comp_primrec hTLeL (definable_cert_head_val hTLeL) Primrec.fst)) fun _ _ => by simp
  have h2 : HasDefinableGraph fun (p : (CertificateData × ℕ) × ℕ) x => selectCoordinates (List.range p.1.1.1.1) x p.2 :=
    interp_representativeOrZero hTLeL (Primrec.list_range.comp (primrec_cert_dim.comp Primrec.fst))
  have hc : Primrec fun p : CertificateData × ℕ => p.1.2.2.1.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  exact interp_congr (hTLeL.val hc.to_comp (hTLeL.cons h1 h2)) fun _ _ => rfl

theorem definable_cert_ratio (cl : PolyFamilyClosure) (hTLeL : DefinableFunctionClosure) : HasDefinableGraph fun (p : CertificateData × ℕ × ℕ) x => p.1.2.implicitDerivCoeff p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have hWitness : HasDefinableGraph fun (q : (CertificateData × ℕ × ℕ) × ℕ) x =>
      prepend (q.1.1.2.coord2 q.1.1.1.1 q.1.1.1.2 x q.1.2.2) (fun i => selectCoordinates q.1.1.1.2 x i) q.2 :=
    hTLeL.cons (definable_fun_comp_primrec hTLeL (definable_cert_coord hTLeL) (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
      (definable_fun_comp_primrec hTLeL (definable_cert_select_coords hTLeL) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have he : Primrec fun p : CertificateData × ℕ × ℕ => p.1.2.2.2.1.getD p.2.2 [] :=
    (Primrec.list_getD []).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  have d1 := cl.deriv.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp he.to_comp
  have d0 := cl.deriv.comp (Computable.const 0) he.to_comp
  exact interp_congr (hTLeL.sub (hTLeL.int (Computable.const 0)) (hTLeL.div (hTLeL.val d1 hWitness) (hTLeL.val d0 hWitness)))
    fun _ _ => by rw [Int.cast_zero]; rfl

theorem definable_cert_triple_form (hTLeL : DefinableFunctionClosure) : HasDefinableGraph fun (p : CertificateData × ℕ) x => p.1.2.tripleForm p.1.1.1 p.1.1.2 x p.2 := by
  have hj : HasDefinableGraph fun (q : (CertificateData × ℕ) × ℕ) x => q.1.1.2.coord2 q.1.1.1.1 q.1.1.1.2 x q.2 :=
    definable_fun_comp_primrec hTLeL (definable_cert_coord hTLeL) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hf : Primrec fun p : CertificateData × ℕ => p.1.2.2.2.2.2.1.getD p.2 ([], []) :=
    (Primrec.list_getD ([], [])).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))))
      Primrec.snd
  exact interp_congr (hTLeL.div (hTLeL.val (Primrec.fst.comp hf).to_comp hj) (hTLeL.val (Primrec.snd.comp hf).to_comp hj))
    fun _ _ => rfl

theorem definable_cert_list_eval (cl : PolyFamilyClosure) (hTLeL : DefinableFunctionClosure) : HasDefinableGraph fun (p : CertificateData × ℕ × List ℕ) x => p.1.2.columnMinor p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have hI : Primrec fun e : (CertificateData × ℕ × List ℕ) × ℕ × ℕ => e.1.2.2.getD e.2.1 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  have ha : Primrec fun e : (CertificateData × ℕ × List ℕ) × ℕ × ℕ => e.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun e : (CertificateData × ℕ × List ℕ) × ℕ × ℕ => e.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hl : Primrec fun e : (CertificateData × ℕ × List ℕ) × ℕ × ℕ => e.2.2 := Primrec.snd.comp Primrec.snd
  have hIdeal := definable_fun_comp_primrec hTLeL (definable_cert_ratio cl hTLeL) (ha.pair (hl.pair hI))
  have hBEstimate2 := definable_fun_comp_primrec hTLeL (definable_cert_ratio cl hTLeL) (ha.pair (hl.pair hb))
  have cI2 := definable_fun_comp_primrec hTLeL (definable_cert_coord hTLeL) (ha.pair hI)
  have modelInst := definable_fun_comp_primrec hTLeL (definable_cert_coord hTLeL) (ha.pair hb)
  have hEntryBound := hTLeL.div (hTLeL.sub (hTLeL.mul hIdeal modelInst) (hTLeL.mul cI2 hBEstimate2)) (hTLeL.pow modelInst (Computable.const 2))
  exact interp_congr (hTLeL.det (Primrec.list_length.comp (primrec_cert_indices.comp Primrec.fst)).to_comp hEntryBound) fun _ _ => rfl

end ArithmeticCore.SearchHeights2.CertificateDefinabilityStep
