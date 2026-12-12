# Security and Scientific Integrity Policy

## Scope

`lean-echr` is a static, open-source academic formal-verification repository written in Lean 4 and Python. It contains no authentication endpoints, runtime web services, or user data storage.

Security and integrity reports relevant to this repository include:

- **Proof soundness defects**: Any theorem relying on non-standard axioms, hidden `sorry` / `admit`, `native_decide` trust-base leaks, or vacuous hypotheses.
- **Treaty and doctrinal accuracy defects**: Any mismatch between a formalized Lean 4 rule and the authoritative text of the European Convention on Human Rights, its Protocols, the ECtHR Rules of Court (official Council of Europe editions), or settled Grand Chamber case-law, including missed transitional clauses, date edge cases, or inverted reading parameters.
- **Tooling / CI vulnerabilities**: Command injection, unsafe file handling, or workflow-permission issues in `tools/*.py` or `.github/workflows/ci.yml`.
- **Verification-artifact drift**: Any divergence between compiled Lean 4 modules and `results/*.json`.

## Reporting

Please open a GitHub issue on [mfurkanakinci/lean-echr](https://github.com/mfurkanakinci/lean-echr/issues) with:

1. The affected Lean module, theorem name, or script path.
2. The exact Convention/Protocol/Rule citation (article, paragraph, and relevant Grand Chamber judgment if applicable) or counterexample input.
3. A minimal reproduction command (e.g., `lake env lean ...` or `python3 tools/audit_axioms.py --check`).

For sensitive tooling or workflow security concerns, use GitHub's Private Vulnerability Reporting feature on the repository.

## Legal Disclaimer

This repository is an independent academic research project. It is neither an official Council of Europe / European Court of Human Rights source nor legal advice. All formalizations explicitly record their official text provenance, factual open-texture boundaries, and doctrinal reading coordinates.
