/-
  NEGATIVE CONTROL 31 (Echr.Core.Precedent + Authority — Institutional Departure Gate):
  A 7-judge Chamber (Art. 30 / Rule 72 § 2) cannot authorize departing from a Grand Chamber
  precedent (`DELFI_GC_2015`) via a `DepartureRecord`, even when registered in the case base.
  The Lean 4 kernel MUST reject this false claim.
  Positive counterpart: `Echr.Core.Precedent.authority_gates_precedent_departure` proves
  universally that `isAuthorizedDepartureIn` returns `false` for all such departures.
-/
import Echr.Core.Precedent

open Echr.Core.Precedent
open Echr.Core.Authority

theorem nc31_chamber_departure_overrides_grand_chamber_false :
    let delfi : PrecedentCase := {
      caseId := "DELFI_GC_2015", hudocItemId := "001-155105",
      caseName := "Delfi AS v. Estonia [GC]", article := "Art.10",
      decisionDate := ⟨2015, 6, 16⟩, formation := .grandChamber, holding := .state,
      margin := .moderate, ratioFactors := [], counterFactors := [],
      allCaseFacts := [], paragraphRefs := ["§§ 142-162"]
    }
    let chCase : PrecedentCase := {
      caseId := "CHAMBER_2022", hudocItemId := "001-999999",
      caseName := "Hypothetical Chamber (2022)", article := "Art.10",
      decisionDate := ⟨2022, 5, 1⟩, formation := .chamber, holding := .applicant,
      margin := .narrow, ratioFactors := [], counterFactors := [],
      allCaseFacts := [], paragraphRefs := ["§ 1"]
    }
    let badDep : DepartureRecord := {
      departureId := "BAD_CH_DEP",
      departingCaseId := "CHAMBER_2022",
      departedCaseId := "DELFI_GC_2015",
      departingFormation := .chamber,
      departingDocKind := .judgment,
      departureDate := ⟨2022, 5, 1⟩,
      sameApplication := .no,
      sameLegalIssue := .yes,
      explicitReasonedDeparture := true,
      paragraphRef := "hypothetical"
    }
    isAuthorizedDepartureIn [delfi, chCase] badDep delfi = true := by
  decide
