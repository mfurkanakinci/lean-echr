# Frozen Track 1B Pre-Registration Iteration Snapshots

This directory preserves the superseded Track 1B blind HUDOC extraction scripts (`pilot50`, `pilot100`, and `scale` through `scale_v3_3`) solely for historical auditability alongside their frozen `results/*_preregistration.json` manifests.

- **Active canonical scale script:** `tools/track1b_scale_v3_4.py` (producing `results/scale_v3_4_eval.json`, audited in CI by `tools/eval_reading_invariance.py --check`, `tools/eval_coverage_and_votes.py --check`, `tools/integrate_ecthr_judgments.py --check`, and `tools/verify_claim_bundles.py --check`).
- These archived scripts are not part of the active toolchain or CI gate.
