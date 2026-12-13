import Echr.Core.ReadingInvariance

/-!
# Negative Control NC38: Maximal Applicable Ratio Cannot Be Strictly Extended With a Distinguished Factor

Verifies that the Lean 4 kernel REJECTS any claim that adding a distinguished
case fact (`art10_sanction_severity = 2` against target `1`) back into
`maximalApplicableRatio` still satisfies `precedentAppliesAFortiori`.
-/

open Echr.Core.Precedent Echr.Core.ReadingInvariance

theorem nc38_maximal_applicable_ratio_cannot_add_distinguished_factor :
    let p : PrecedentCase := {
      caseId := "SYNTH_A10_MAX",
      hudocItemId := "001-000002",
      caseName := "Synthetic Maximal Ratio Precedent",
      article := "Art.10",
      decisionDate := ⟨2010, 1, 1⟩,
      formation := .grandChamber,
      docKind := .judgment,
      holding := .applicant,
      margin := .narrow,
      ratioFactors := [
        { dimId := "art10_speech_public_interest", val := .known 2 },
        { dimId := "art10_sanction_severity", val := .known 2 }
      ],
      counterFactors := [],
      allCaseFacts := [
        { dimId := "art10_speech_public_interest", val := .known 2 },
        { dimId := "art10_sanction_severity", val := .known 2 }
      ],
      paragraphRefs := ["§ 1"]
    }
    let q : TargetCase := {
      article := "Art.10",
      dims := [
        { dimId := "art10_speech_public_interest", val := .known 2 },
        { dimId := "art10_sanction_severity", val := .known 1 }
      ]
    }
    let maxR := maximalApplicableRatio defaultStrasbourgCaseBase.specs p q
    let extendedR : AdmissibleReading := {
      readingId := "over_extended",
      ratioFactors := { dimId := "art10_sanction_severity", val := .known 2 } :: maxR,
      counterFactors := []
    }
    precedentAppliesAFortiori defaultStrasbourgCaseBase.specs (applyReading p extendedR) q = true := by
  decide
