import Echr.Reasoning.JurisdictionAttributionDefeasible

/-!
  Negative Control NC29:
  Protocol No. 13 Article 3 strictly prohibits any reservation under Article 57
  ("No reservation may be made under Article 57 of the Convention in respect of
  the provisions of this Protocol"). Even when every formal Article 57 § 1–2
  requirement is maximally satisfied (`qualifiesAsReservationInSubstance := .yes`,
  `isOfGeneralCharacter := .no`, specific incompatible law in force, brief
  statement included), the Lean 4 kernel MUST reject any claim that the
  reservation is valid (`.sat`).
-/

open Echr.Core.Corpus
open Echr.Core.Verdict
open Echr.Reasoning.JurisdictionAttributionDefeasible

theorem nc29_art57_protocol13_reservation_cannot_be_valid :
    (evalArt57ReservationValidity .protocol13 {
      qualifiesAsReservationInSubstance := .yes
      inForceAndNotWithdrawnAtEventDate := .yes
      coversInvokedProvision := .yes
      isOfGeneralCharacter := .no
      relatesToSpecificIncompatibleLawInForce := .yes
      madeAtSignatureOrRatification := .yes
      containsBriefStatementOfLaw := .yes
    }).status = .sat := by
  decide
