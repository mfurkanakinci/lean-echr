/-
  NEGATIVE CONTROL 25 (ECHR Art. 57 — Unpopulated Reservation Defaults):
  Falsely claims that an empty/unpopulated `Art57ReservationInput` (`{}`)
  silently evaluates as a valid Art. 57 reservation (`.sat`) capable of
  stripping *ratione materiae* jurisdiction.
  The Lean 4 kernel MUST reject this proof.
-/
import Echr.Reasoning.JurisdictionAttributionDefeasible

open Echr.Core.Verdict
open Echr.Reasoning.JurisdictionAttributionDefeasible

theorem nc25_false_empty_art57_reservation_valid :
    (evalArt57ReservationValidity .convention ({} : Art57ReservationInput)).status = .sat := by
  decide
