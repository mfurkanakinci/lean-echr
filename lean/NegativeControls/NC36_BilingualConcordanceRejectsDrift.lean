import Echr.Core.Concordance

/-!
NEGATIVE CONTROL 36 (Art. 9 § 2 / VCLT Art. 33 EN-FR Concordance): Authentic French Art. 9 § 2 cannot be claimed to include national security (securite nationale) as a legitimate aim.
The Lean 4 kernel MUST reject this deliberately false theorem.
-/

open Echr.Core.Concordance

theorem nc36_art9_french_cannot_smuggle_national_security :
    aimAllowedFr .art9 .nationalSecurity = true := by
  decide
