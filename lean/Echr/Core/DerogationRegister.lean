/-
  Echr/Core/DerogationRegister.lean
  Formally verified register of 28 canonical ECHR Article 15 derogation episodes
  across all 17 Council of Europe derogating States Parties (1957-2024), synced
  field-for-field to `data/art15_derogation_register.json` and `data/treaty_registry.json`.

  Design principles:
    - Zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms.
    - Separates three distinct mechanical checks on every official Art. 15 notice:
        1. Calendar & chronological validity (`SimpleDate.isValid`,
           `effectStartDate <= notificationDate <= withdrawalNotificationDate`,
           plus explicit `TerminationKind` distinguishing formal withdrawal,
           partial withdrawal, supersession, treaty denunciation, historical
           undated withdrawal, and active status).
        2. Treaty-binding interval membership (`stateBoundOnDate`, matching exact-day
           `bindingIntervals` in `data/treaty_registry.json`, including Greece's
           1970-06-13 to 1974-11-28 denunciation gap).
        3. Corpus resolution and 3-way derogability classification (`Corpus.DerogabilityClass`):
           mechanically flags any purported touch of an Art. 15 § 2 / P6 / P7 Art. 4 / P13
           `.nonDerogable` right AND separately flags touches of `.institutionalOrProcedural`
           clauses (capturing Ukraine's 2022 naming of Art. 4 § 3 and Art. 16 and their
           formal withdrawal in `JJ9614C Tr./005-325` on 4 April 2024).
    - Never fabricates unspecified articles: distinguishes `.explicitArticleList`
      from `.unspecifiedInNotification`.
-/

import Echr.Core.Date
import Echr.Core.Corpus

namespace Echr.Core.DerogationRegister

open Echr.Core.Date
open Echr.Core.Corpus

/-- Emergency category for a notified Art. 15 derogation episode. -/
inductive EmergencyCategory where
  | securityTerrorism
  | constitutionalCoup
  | armedConflict
  | internalUnrest
  | publicHealth
  | covid19Pandemic
  | naturalDisaster
  deriving DecidableEq, Repr

/-- Whether the State's notification specified exact Convention/Protocol articles. -/
inductive ArticleSpecMode where
  | explicitArticleList
  | unspecifiedInNotification
  deriving DecidableEq, Repr

/-- Legal manner in which an Art. 15 derogation episode ended (or remains active). -/
inductive TerminationKind where
  | formalWithdrawal
  | partialWithdrawal
  | supersededByLaterDerogation
  | treatyDenunciation
  | historicalWithdrawnDateNotInPinnedSource
  | stillActive
  deriving DecidableEq, Repr

/-- Reference to a Convention or Protocol article, optionally narrowed to a paragraph
    (e.g., Art. 4 § 3 or Art. 5 § 3). -/
structure ArticleRef where
  code      : String
  paragraph : Option Nat := none
  deriving DecidableEq, Repr

/-- Half-open or closed ECHR binding interval for a State Party
    (`endDate = none` means currently bound). Matches `data/treaty_registry.json`. -/
structure BindingInterval where
  startDate : SimpleDate
  endDate   : Option SimpleDate := none
  deriving DecidableEq, Repr

/-- State Party ECHR binding record for all 17 derogating States. -/
structure StateBindingRecord where
  iso3      : String
  intervals : List BindingInterval
  deriving DecidableEq, Repr

/-- Official Art. 15 derogation episode in the verified register.
    Separates `withdrawalEffectiveDate` (domestic termination / supersession effect)
    from `withdrawalNotificationDate` (communication/registration with the CoE SG). -/
structure DerogationEntry where
  entryId                    : String
  stateIso3                  : String
  category                   : EmergencyCategory
  effectStartDate            : SimpleDate
  notificationDate           : SimpleDate
  withdrawalEffectiveDate    : Option SimpleDate
  withdrawalNotificationDate : Option SimpleDate
  terminationKind            : TerminationKind
  stillActive                : Bool
  articleSpecMode            : ArticleSpecMode
  referencedArticles         : List ArticleRef
  deriving DecidableEq, Repr

/-- Exact-day ECHR binding intervals for all 17 derogating States Parties
    (parsed and verified against `data/treaty_registry.json` by `verify_derogation_register.py`). -/
def derogatingStateBindings : List StateBindingRecord := [
  ⟨"ALB", [⟨⟨1996, 10, 2⟩, none⟩]⟩,
  ⟨"ARM", [⟨⟨2002, 4, 26⟩, none⟩]⟩,
  ⟨"AZE", [⟨⟨2002, 4, 15⟩, none⟩]⟩,
  ⟨"EST", [⟨⟨1996, 4, 16⟩, none⟩]⟩,
  ⟨"FRA", [⟨⟨1974, 5, 3⟩, none⟩]⟩,
  ⟨"GEO", [⟨⟨1999, 5, 20⟩, none⟩]⟩,
  ⟨"GRC", [⟨⟨1953, 9, 3⟩, some ⟨1970, 6, 13⟩⟩, ⟨⟨1974, 11, 28⟩, none⟩]⟩,
  ⟨"IRL", [⟨⟨1953, 9, 3⟩, none⟩]⟩,
  ⟨"LVA", [⟨⟨1997, 6, 27⟩, none⟩]⟩,
  ⟨"MDA", [⟨⟨1997, 9, 12⟩, none⟩]⟩,
  ⟨"MKD", [⟨⟨1997, 4, 10⟩, none⟩]⟩,
  ⟨"ROU", [⟨⟨1994, 6, 20⟩, none⟩]⟩,
  ⟨"SMR", [⟨⟨1989, 3, 22⟩, none⟩]⟩,
  ⟨"SRB", [⟨⟨2004, 3, 3⟩, none⟩]⟩,
  ⟨"TUR", [⟨⟨1954, 5, 18⟩, none⟩]⟩,
  ⟨"UKR", [⟨⟨1997, 9, 11⟩, none⟩]⟩,
  ⟨"GBR", [⟨⟨1953, 9, 3⟩, none⟩]⟩
]

def lookupStateBinding (iso3 : String) : Option StateBindingRecord :=
  derogatingStateBindings.find? (fun s => s.iso3 == iso3)

def dateInInterval (d : SimpleDate) (iv : BindingInterval) : Bool :=
  d.isValid && iv.startDate.le d &&
  match iv.endDate with
  | none => true
  | some endD => d.le endD

def stateBoundOnDate (iso3 : String) (d : SimpleDate) : Bool :=
  match lookupStateBinding iso3 with
  | none => false
  | some rec => rec.intervals.any (dateInInterval d)

/-- Resolve an `ArticleRef` against `Echr.Core.Corpus` using 3-way derogability.
    Returns `none` if the article does not exist or the paragraph is out of bounds. -/
def classifyArticleRef (r : ArticleRef) : Option DerogabilityClass :=
  match r.paragraph with
  | none => articleDerogabilityClass r.code
  | some p => paragraphDerogabilityClass r.code p

def articleRefResolves (r : ArticleRef) : Bool :=
  (classifyArticleRef r).isSome

/-- Mechanical flag: true iff at least one referenced provision in the entry
    belongs to the Art. 15 § 2 / P6 / P7 Art. 4 / P13 non-derogable hard core. -/
def touchesNonDerogableCore (e : DerogationEntry) : Bool :=
  e.referencedArticles.any (fun r => classifyArticleRef r == some .nonDerogable)

/-- Mechanical flag: true iff at least one referenced provision in the entry
    is an institutional, procedural, or delimitation clause rather than a
    derogable substantive right (e.g., Art. 4 § 3 or Art. 16). -/
def touchesStructuralOrInstitutional (e : DerogationEntry) : Bool :=
  e.referencedArticles.any (fun r => classifyArticleRef r == some .institutionalOrProcedural)

/-- Check Gregorian date validity, chronological order, and `terminationKind` consistency. -/
def entryDatesValidAndOrdered (e : DerogationEntry) : Bool :=
  e.effectStartDate.isValid &&
  e.notificationDate.isValid &&
  e.effectStartDate.le e.notificationDate &&
  (e.stillActive == (e.terminationKind == .stillActive)) &&
  match e.withdrawalEffectiveDate, e.withdrawalNotificationDate with
  | none, none =>
    e.terminationKind == .stillActive ||
    e.terminationKind == .historicalWithdrawnDateNotInPinnedSource
  | some we, some wn =>
    let endOrderOk :=
      if e.terminationKind == .treatyDenunciation then
        -- Art. 58 § 1 requires 6 months' advance notice before denunciation takes effect
        wn.le we
      else
        we.le wn
    we.isValid && wn.isValid &&
    e.effectStartDate.le we &&
    e.notificationDate.le wn &&
    endOrderOk &&
    !e.stillActive &&
    e.terminationKind != .historicalWithdrawnDateNotInPinnedSource
  | _, _ => false

/-- Check that every relevant date on the entry falls inside the State Party's
    verified ECHR binding intervals. -/
def entryWithinBindingIntervals (e : DerogationEntry) : Bool :=
  stateBoundOnDate e.stateIso3 e.effectStartDate &&
  stateBoundOnDate e.stateIso3 e.notificationDate &&
  (match e.withdrawalEffectiveDate with
   | none => true
   | some we => stateBoundOnDate e.stateIso3 we) &&
  (match e.withdrawalNotificationDate with
   | none => true
   | some wn => stateBoundOnDate e.stateIso3 wn)

/-- Check that `articleSpecMode` matches the presence/absence of listed articles
    and every listed article/paragraph resolves in `Echr.Core.Corpus`. -/
def entryArticlesWellFormed (e : DerogationEntry) : Bool :=
  e.referencedArticles.all articleRefResolves &&
  match e.articleSpecMode with
  | .explicitArticleList => !e.referencedArticles.isEmpty
  | .unspecifiedInNotification => e.referencedArticles.isEmpty

/-- Curated official register of 28 canonical ECHR Art. 15 derogation episodes
    across all 17 Council of Europe derogating States Parties (1957-2024). -/
def officialDerogationRegister : List DerogationEntry := [
  ⟨"IRL-1957-LAWLESS", "IRL", .securityTerrorism, ⟨1957, 7, 8⟩, ⟨1957, 7, 20⟩, none, none,
    .historicalWithdrawnDateNotInPinnedSource, false, .unspecifiedInNotification, []⟩,
  ⟨"GRC-1967-COLONELS", "GRC", .constitutionalCoup, ⟨1967, 4, 21⟩, ⟨1967, 5, 3⟩, some ⟨1970, 6, 13⟩, some ⟨1969, 12, 17⟩,
    .treatyDenunciation, false, .unspecifiedInNotification, []⟩,
  ⟨"GBR-1988-BRANNIGAN", "GBR", .securityTerrorism, ⟨1988, 12, 22⟩, ⟨1988, 12, 23⟩, none, none,
    .historicalWithdrawnDateNotInPinnedSource, false, .explicitArticleList, [⟨"Art.5", some 3⟩]⟩,
  ⟨"TUR-1990-SOUTHEAST", "TUR", .securityTerrorism, ⟨1990, 5, 10⟩, ⟨1990, 8, 6⟩, none, none,
    .historicalWithdrawnDateNotInPinnedSource, false, .explicitArticleList,
    [⟨"Art.5", none⟩, ⟨"Art.6", none⟩, ⟨"Art.8", none⟩, ⟨"Art.10", none⟩, ⟨"Art.11", none⟩, ⟨"Art.13", none⟩]⟩,
  ⟨"GBR-2001-ATCSA", "GBR", .securityTerrorism, ⟨2001, 12, 18⟩, ⟨2001, 12, 18⟩, some ⟨2005, 3, 14⟩, some ⟨2005, 3, 14⟩,
    .formalWithdrawal, false, .explicitArticleList, [⟨"Art.5", none⟩]⟩,
  ⟨"GEO-2006-AVIAN-FLU", "GEO", .publicHealth, ⟨2006, 2, 26⟩, ⟨2006, 3, 3⟩, some ⟨2006, 3, 16⟩, some ⟨2006, 3, 16⟩,
    .formalWithdrawal, false, .explicitArticleList, [⟨"P1-Art.1", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"ARM-2008-EMERGENCY", "ARM", .internalUnrest, ⟨2008, 3, 1⟩, ⟨2008, 3, 4⟩, some ⟨2008, 3, 21⟩, some ⟨2008, 3, 21⟩,
    .formalWithdrawal, false, .unspecifiedInNotification, []⟩,
  ⟨"UKR-2015-EASTERN", "UKR", .armedConflict, ⟨2015, 5, 21⟩, ⟨2015, 6, 9⟩, some ⟨2019, 12, 3⟩, some ⟨2019, 12, 3⟩,
    .partialWithdrawal, false, .explicitArticleList,
    [⟨"Art.5", none⟩, ⟨"Art.6", none⟩, ⟨"Art.8", none⟩, ⟨"Art.13", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"UKR-2019-EASTERN-PARTIAL", "UKR", .armedConflict, ⟨2019, 12, 3⟩, ⟨2019, 12, 3⟩, some ⟨2022, 2, 24⟩, some ⟨2022, 3, 1⟩,
    .supersededByLaterDerogation, false, .explicitArticleList,
    [⟨"Art.5", none⟩, ⟨"Art.8", none⟩, ⟨"Art.13", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"FRA-2015-EMERGENCY", "FRA", .securityTerrorism, ⟨2015, 11, 14⟩, ⟨2015, 11, 24⟩, some ⟨2017, 11, 1⟩, some ⟨2017, 11, 1⟩,
    .formalWithdrawal, false, .unspecifiedInNotification, []⟩,
  ⟨"TUR-2016-COUP-ATTEMPT", "TUR", .constitutionalCoup, ⟨2016, 7, 21⟩, ⟨2016, 7, 21⟩, some ⟨2018, 7, 19⟩, some ⟨2018, 8, 9⟩,
    .formalWithdrawal, false, .unspecifiedInNotification, []⟩,
  ⟨"LVA-2020-COVID-W1", "LVA", .covid19Pandemic, ⟨2020, 3, 12⟩, ⟨2020, 3, 16⟩, some ⟨2020, 6, 10⟩, some ⟨2020, 6, 10⟩,
    .formalWithdrawal, false, .explicitArticleList,
    [⟨"Art.8", none⟩, ⟨"Art.11", none⟩, ⟨"P1-Art.2", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"ROU-2020-COVID", "ROU", .covid19Pandemic, ⟨2020, 3, 16⟩, ⟨2020, 3, 17⟩, some ⟨2020, 5, 14⟩, some ⟨2020, 5, 15⟩,
    .formalWithdrawal, false, .unspecifiedInNotification, []⟩,
  ⟨"ARM-2020-COVID", "ARM", .covid19Pandemic, ⟨2020, 3, 16⟩, ⟨2020, 3, 19⟩, some ⟨2020, 9, 11⟩, some ⟨2020, 9, 16⟩,
    .formalWithdrawal, false, .unspecifiedInNotification, []⟩,
  ⟨"MDA-2020-COVID-W1", "MDA", .covid19Pandemic, ⟨2020, 3, 17⟩, ⟨2020, 3, 19⟩, some ⟨2020, 5, 15⟩, some ⟨2020, 5, 20⟩,
    .formalWithdrawal, false, .explicitArticleList,
    [⟨"Art.11", none⟩, ⟨"P1-Art.2", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"EST-2020-COVID", "EST", .covid19Pandemic, ⟨2020, 3, 12⟩, ⟨2020, 3, 20⟩, some ⟨2020, 5, 18⟩, some ⟨2020, 5, 18⟩,
    .formalWithdrawal, false, .explicitArticleList,
    [⟨"Art.5", none⟩, ⟨"Art.6", none⟩, ⟨"Art.8", none⟩, ⟨"Art.11", none⟩,
     ⟨"P1-Art.1", none⟩, ⟨"P1-Art.2", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"GEO-2020-COVID", "GEO", .covid19Pandemic, ⟨2020, 3, 21⟩, ⟨2020, 3, 23⟩, some ⟨2022, 12, 31⟩, some ⟨2022, 12, 31⟩,
    .formalWithdrawal, false, .explicitArticleList,
    [⟨"Art.5", none⟩, ⟨"Art.6", none⟩, ⟨"Art.8", none⟩, ⟨"Art.11", none⟩,
     ⟨"P1-Art.1", none⟩, ⟨"P1-Art.2", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"ALB-2020-COVID", "ALB", .covid19Pandemic, ⟨2020, 3, 11⟩, ⟨2020, 3, 31⟩, some ⟨2020, 6, 23⟩, some ⟨2020, 6, 25⟩,
    .formalWithdrawal, false, .explicitArticleList,
    [⟨"Art.8", none⟩, ⟨"Art.11", none⟩, ⟨"P1-Art.1", none⟩, ⟨"P1-Art.2", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"MKD-2020-COVID", "MKD", .covid19Pandemic, ⟨2020, 3, 18⟩, ⟨2020, 4, 1⟩, some ⟨2020, 6, 24⟩, some ⟨2020, 6, 30⟩,
    .formalWithdrawal, false, .explicitArticleList,
    [⟨"Art.8", none⟩, ⟨"Art.11", none⟩, ⟨"P1-Art.2", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"SRB-2020-COVID", "SRB", .covid19Pandemic, ⟨2020, 3, 15⟩, ⟨2020, 4, 6⟩, some ⟨2020, 5, 6⟩, some ⟨2020, 10, 13⟩,
    .formalWithdrawal, false, .unspecifiedInNotification, []⟩,
  ⟨"SMR-2020-COVID", "SMR", .covid19Pandemic, ⟨2020, 4, 4⟩, ⟨2020, 4, 9⟩, some ⟨2020, 7, 1⟩, some ⟨2020, 7, 8⟩,
    .formalWithdrawal, false, .unspecifiedInNotification, []⟩,
  ⟨"AZE-2020-MARTIAL", "AZE", .armedConflict, ⟨2020, 9, 27⟩, ⟨2020, 9, 28⟩, some ⟨2020, 12, 12⟩, some ⟨2020, 12, 15⟩,
    .formalWithdrawal, false, .explicitArticleList,
    [⟨"Art.5", none⟩, ⟨"Art.6", none⟩, ⟨"Art.8", none⟩, ⟨"Art.10", none⟩, ⟨"Art.11", none⟩,
     ⟨"P1-Art.1", none⟩, ⟨"P1-Art.2", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"ARM-2020-MARTIAL", "ARM", .armedConflict, ⟨2020, 9, 27⟩, ⟨2020, 9, 29⟩, some ⟨2021, 4, 14⟩, some ⟨2021, 4, 14⟩,
    .formalWithdrawal, false, .explicitArticleList,
    [⟨"Art.5", none⟩, ⟨"Art.6", none⟩, ⟨"Art.8", none⟩, ⟨"Art.10", none⟩, ⟨"Art.11", none⟩,
     ⟨"P1-Art.1", none⟩, ⟨"P1-Art.2", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"LVA-2020-COVID-W2", "LVA", .covid19Pandemic, ⟨2020, 11, 9⟩, ⟨2020, 12, 30⟩, some ⟨2021, 4, 6⟩, some ⟨2021, 4, 6⟩,
    .formalWithdrawal, false, .explicitArticleList, [⟨"Art.11", none⟩]⟩,
  ⟨"MDA-2021-COVID-W2", "MDA", .covid19Pandemic, ⟨2021, 3, 31⟩, ⟨2021, 4, 2⟩, some ⟨2021, 4, 29⟩, some ⟨2021, 4, 30⟩,
    .formalWithdrawal, false, .explicitArticleList,
    [⟨"Art.11", none⟩, ⟨"P1-Art.2", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"TUR-2023-EARTHQUAKE", "TUR", .naturalDisaster, ⟨2023, 2, 8⟩, ⟨2023, 2, 10⟩, some ⟨2023, 5, 9⟩, some ⟨2023, 5, 12⟩,
    .formalWithdrawal, false, .explicitArticleList,
    [⟨"Art.4", some 2⟩, ⟨"Art.5", none⟩, ⟨"Art.6", some 1⟩, ⟨"Art.8", none⟩, ⟨"Art.10", none⟩,
     ⟨"Art.11", none⟩, ⟨"P1-Art.1", none⟩, ⟨"P1-Art.2", none⟩]⟩,
  ⟨"UKR-2022-MARTIAL-INIT", "UKR", .armedConflict, ⟨2022, 2, 24⟩, ⟨2022, 3, 1⟩, some ⟨2024, 4, 4⟩, some ⟨2024, 4, 5⟩,
    .partialWithdrawal, false, .explicitArticleList,
    [⟨"Art.4", some 3⟩, ⟨"Art.8", none⟩, ⟨"Art.9", none⟩, ⟨"Art.10", none⟩,
     ⟨"Art.11", none⟩, ⟨"Art.13", none⟩, ⟨"Art.14", none⟩, ⟨"Art.16", none⟩,
     ⟨"P1-Art.1", none⟩, ⟨"P1-Art.2", none⟩, ⟨"P1-Art.3", none⟩, ⟨"P4-Art.2", none⟩]⟩,
  ⟨"UKR-2024-PARTIAL-WITHDRAWAL", "UKR", .armedConflict, ⟨2024, 4, 4⟩, ⟨2024, 4, 5⟩, none, none,
    .stillActive, true, .explicitArticleList,
    [⟨"Art.8", none⟩, ⟨"Art.10", none⟩, ⟨"Art.11", none⟩,
     ⟨"P1-Art.1", none⟩, ⟨"P1-Art.2", none⟩, ⟨"P1-Art.3", none⟩, ⟨"P4-Art.2", none⟩]⟩
]

def lookupDerogation (entryId : String) : Option DerogationEntry :=
  officialDerogationRegister.find? (fun e => e.entryId == entryId)

def distinctDerogatingStates : List String :=
  (officialDerogationRegister.map (·.stateIso3)).eraseDups

/-! ### Universal Soundness Theorems -/

/-- Universal soundness: if any `ArticleRef` in an entry classifies as `.nonDerogable`
    under `Corpus.DerogabilityClass`, `touchesNonDerogableCore` is guaranteed `true`. -/
theorem nonDerogable_ref_always_flagged (e : DerogationEntry) (r : ArticleRef)
    (hMem : r ∈ e.referencedArticles)
    (hNonDer : classifyArticleRef r = some .nonDerogable) :
    touchesNonDerogableCore e = true := by
  unfold touchesNonDerogableCore
  rw [List.any_eq_true]
  exact ⟨r, hMem, by simp [hNonDer]⟩

/-- Universal soundness: if any `ArticleRef` in an entry classifies as
    `.institutionalOrProcedural`, `touchesStructuralOrInstitutional` is guaranteed `true`. -/
theorem structural_ref_always_flagged (e : DerogationEntry) (r : ArticleRef)
    (hMem : r ∈ e.referencedArticles)
    (hStruct : classifyArticleRef r = some .institutionalOrProcedural) :
    touchesStructuralOrInstitutional e = true := by
  unfold touchesStructuralOrInstitutional
  rw [List.any_eq_true]
  exact ⟨r, hMem, by simp [hStruct]⟩

/-- Universal converse: when `touchesNonDerogableCore e = false`, NO referenced
    provision in `e` can classify as `.nonDerogable`. -/
theorem no_nonDerogable_touch_implies_all_refs_not_nonDerogable (e : DerogationEntry)
    (hClean : touchesNonDerogableCore e = false) :
    ∀ r ∈ e.referencedArticles, classifyArticleRef r ≠ some .nonDerogable := by
  intro r hMem hEq
  have hTrue := nonDerogable_ref_always_flagged e r hMem hEq
  rw [hClean] at hTrue
  exact Bool.false_ne_true hTrue

/-- Helper lemma: strict date order `a < b` implies `¬(b ≤ a)`. -/
private theorem date_lt_implies_not_le (a b : SimpleDate) (h : a.lt b = true) :
    b.le a = false := by
  cases a with
  | mk y1 m1 d1 =>
    cases b with
    | mk y2 m2 d2 =>
      unfold SimpleDate.lt at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, SimpleDate.mk.injEq] at h
      rcases h with ⟨hle, hne⟩
      unfold SimpleDate.le at hle ⊢
      by_cases hy : y1 = y2
      · subst hy
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hle ⊢
        by_cases hm : m1 = m2
        · subst hm
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                     decide_eq_true_eq, decide_eq_false_iff_not] at hle ⊢
          have hd : d1 ≠ d2 := fun heq => hne ⟨rfl, rfl, heq⟩
          omega
        · have hm1 : (m1 != m2) = true := bne_iff_ne.mpr hm
          have hm2 : (m2 != m1) = true := bne_iff_ne.mpr (Ne.symm hm)
          simp only [hm1, ↓reduceIte, decide_eq_true_eq] at hle
          simp only [hm2, ↓reduceIte, decide_eq_false_iff_not]
          omega
      · have hy1 : (y1 != y2) = true := bne_iff_ne.mpr hy
        have hy2 : (y2 != y1) = true := bne_iff_ne.mpr (Ne.symm hy)
        simp only [hy1, ↓reduceIte, decide_eq_true_eq] at hle
        simp only [hy2, ↓reduceIte, decide_eq_false_iff_not]
        omega

/-- Universal temporal boundary theorem: for any date `d` strictly inside Greece's
    1970-1974 denunciation gap (`1970-06-13 < d < 1974-11-28`), `stateBoundOnDate "GRC" d = false`. -/
theorem greece_denunciation_gap_never_bound (d : SimpleDate)
    (hAfterDenunc : (⟨1970, 6, 13⟩ : SimpleDate).lt d = true)
    (hBeforeRejoin : d.lt ⟨1974, 11, 28⟩ = true) :
    stateBoundOnDate "GRC" d = false := by
  have hNotLeFirst : d.le ⟨1970, 6, 13⟩ = false := date_lt_implies_not_le _ _ hAfterDenunc
  have hNotGeSecond : (⟨1974, 11, 28⟩ : SimpleDate).le d = false := date_lt_implies_not_le _ _ hBeforeRejoin
  simp [stateBoundOnDate, lookupStateBinding, derogatingStateBindings,
        dateInInterval, hNotLeFirst, hNotGeSecond]

/-! ### Verified Register Integrity Theorems -/

theorem derogation_register_count_and_states :
    officialDerogationRegister.length = 28 ∧
    distinctDerogatingStates.length = 17 ∧
    derogatingStateBindings.length = 17 := by
  decide

theorem derogation_register_unique_ids :
    let ids := officialDerogationRegister.map (·.entryId)
    ids.eraseDups.length = ids.length := by
  decide

theorem derogation_register_all_dates_valid_and_ordered :
    officialDerogationRegister.all entryDatesValidAndOrdered = true := by
  decide

theorem derogation_register_all_within_echr_binding_intervals :
    officialDerogationRegister.all entryWithinBindingIntervals = true := by
  decide

theorem derogation_register_all_articles_resolve_in_corpus :
    officialDerogationRegister.all entryArticlesWellFormed = true := by
  decide

/-- Across all 28 official register entries (1957-2024), zero entries purport to
    derogate from an Art. 15 § 2 / P6 / P7 Art. 4 / P13 non-derogable hard-core right. -/
theorem derogation_register_zero_non_derogable_core_derogations :
    officialDerogationRegister.all (fun e => !touchesNonDerogableCore e) = true := by
  decide

/-- Empirical CoE finding verified by kernel:
    - Ukraine 2015 -> 2019 partial withdrawal (dropping Art. 6 while retaining
      Arts. 5, 8, 13, P4-Art. 2 until nationwide martial law in Feb 2022).
    - Ukraine March 2022 (`JJ9325C`) flags `touchesStructuralOrInstitutional = true`
      due to naming Art. 4 § 3 and Art. 16, cleared to `false` in April 2024 (`JJ9614C`).
    - Greece 1967 is typed strictly as `.treatyDenunciation` (not Art. 15 § 3 withdrawal). -/
theorem derogation_register_ukraine_2022_flagged_and_2024_cleared :
    (lookupDerogation "UKR-2015-EASTERN").map (·.terminationKind) = some .partialWithdrawal ∧
    (lookupDerogation "UKR-2019-EASTERN-PARTIAL").map (·.terminationKind) = some .supersededByLaterDerogation ∧
    (lookupDerogation "GRC-1967-COLONELS").map (·.terminationKind) = some .treatyDenunciation ∧
    (lookupDerogation "UKR-2022-MARTIAL-INIT").map touchesStructuralOrInstitutional = some true ∧
    (lookupDerogation "UKR-2022-MARTIAL-INIT").map touchesNonDerogableCore = some false ∧
    (lookupDerogation "UKR-2024-PARTIAL-WITHDRAWAL").map touchesStructuralOrInstitutional = some false ∧
    (lookupDerogation "UKR-2024-PARTIAL-WITHDRAWAL").map touchesNonDerogableCore = some false ∧
    (lookupDerogation "UKR-2024-PARTIAL-WITHDRAWAL").map (·.stillActive) = some true := by
  decide

/-- Türkiye's February 2023 earthquake derogation (notices of 10, 15 and 20 February 2023;
    State of Emergency ended 9 May 2023, notified 12 May 2023) is the register's only
    natural-disaster episode and its only notice naming Art. 4 § 2 (forced or compulsory
    labour). The kernel confirms that this paragraph-level reference is derogable, so the
    entry neither touches the Art. 15 § 2 hard core (which reaches only Art. 4 § 1) nor
    any institutional clause, and that it closed by formal withdrawal inside Türkiye's
    ECHR binding interval. -/
theorem derogation_register_turkiye_2023_art4_2_derogable_natural_disaster :
    (lookupDerogation "TUR-2023-EARTHQUAKE").map (·.category) = some .naturalDisaster ∧
    (officialDerogationRegister.filter (fun e => e.category == .naturalDisaster)).map (·.entryId)
      = ["TUR-2023-EARTHQUAKE"] ∧
    (lookupDerogation "TUR-2023-EARTHQUAKE").map
      (fun e => e.referencedArticles.contains ⟨"Art.4", some 2⟩) = some true ∧
    classifyArticleRef ⟨"Art.4", some 2⟩ = some .derogableRight ∧
    (lookupDerogation "TUR-2023-EARTHQUAKE").map touchesNonDerogableCore = some false ∧
    (lookupDerogation "TUR-2023-EARTHQUAKE").map touchesStructuralOrInstitutional = some false ∧
    (lookupDerogation "TUR-2023-EARTHQUAKE").map (·.terminationKind) = some .formalWithdrawal ∧
    (lookupDerogation "TUR-2023-EARTHQUAKE").map entryWithinBindingIntervals = some true := by
  decide

/-- Concrete witnesses confirming that hypothetical notices naming Art. 3 or
    Art. 4 § 1 are immediately caught by `touchesNonDerogableCore`, whereas
    Art. 4 § 2 (forced labour) is derogable and Art. 4 § 3 (delimitation) is
    flagged as institutional/procedural. -/
theorem derogation_register_art3_and_art4_paragraph_witnesses :
    let mkSample (refs : List ArticleRef) : DerogationEntry :=
      ⟨"SAMPLE", "GBR", .securityTerrorism, ⟨2020, 1, 1⟩, ⟨2020, 1, 2⟩, none, none,
        .stillActive, true, .explicitArticleList, refs⟩
    touchesNonDerogableCore (mkSample [⟨"Art.3", none⟩]) = true ∧
    touchesNonDerogableCore (mkSample [⟨"Art.4", some 1⟩]) = true ∧
    touchesNonDerogableCore (mkSample [⟨"Art.4", some 2⟩]) = false ∧
    touchesNonDerogableCore (mkSample [⟨"Art.4", some 3⟩]) = false ∧
    touchesStructuralOrInstitutional (mkSample [⟨"Art.4", some 3⟩]) = true ∧
    touchesNonDerogableCore (mkSample [⟨"P7-Art.4", none⟩]) = true ∧
    touchesNonDerogableCore (mkSample [⟨"P13-Art.1", none⟩]) = true := by
  decide

end Echr.Core.DerogationRegister
