import Echr.Core.ReadingInvariance

/-!
# Negative Control NC37: Reading-Sensitive Precedent Cannot Be Claimed Invariant

Verifies that the Lean 4 kernel REJECTS any claim that a target case whose
binding status changes across two admissible readings of a precedent is
`.invariantApplicant`.
-/

open Echr.Core.Verdict Echr.Core.Precedent Echr.Core.ReadingInvariance

theorem nc37_reading_sensitive_cannot_claim_invariant_applicant :
    let p : PrecedentCase := {
      caseId := "SYNTH_A10",
      hudocItemId := "001-000001",
      caseName := "Synthetic Art. 10 Precedent",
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
    let narrowR : AdmissibleReading := {
      readingId := "narrow",
      ratioFactors := p.ratioFactors,
      counterFactors := []
    }
    let broadR : AdmissibleReading := {
      readingId := "broad",
      ratioFactors := [{ dimId := "art10_speech_public_interest", val := .known 2 }],
      counterFactors := []
    }
    let rs : CaseReadingSpace := {
      specs := defaultStrasbourgCaseBase.specs,
      entries := [{ baseCase := p, readings := [narrowR, broadR] }],
      departures := []
    }
    let q : TargetCase := {
      article := "Art.10",
      dims := [
        { dimId := "art10_speech_public_interest", val := .known 2 },
        { dimId := "art10_sanction_severity", val := .known 1 }
      ]
    }
    (evalReadingInvariantAt rs ⟨2020, 1, 1⟩ q Verdict.mkSat).invariantStatus = .invariantApplicant := by
  decide
