/- Reading edition
Shows that under the selection hypothesis each linear form in the family is nonzero, using
an injective swap of indices.
-/

module
public import P.Roth.T.TruncatedCountingFrameInequality

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem general_position_forms_nonzero : GeneralPositionFormsNonzero := by
  intro K _ _ n q L hn hnq hL j
  have hs : Function.Injective fun i : Fin n =>
      Equiv.swap (Fin.castLE hnq ⟨0, hn⟩) j (Fin.castLE hnq i) :=
    (Equiv.injective _).comp (Fin.castLE_injective hnq)
  have h := (hL _ hs).ne_zero ⟨0, hn⟩
  simpa using h

end ArithmeticCore.Roth2.Subspace2
