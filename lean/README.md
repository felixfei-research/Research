# Coulomb counterexample

[HFFullCounterexample.lean](Research/HFFullCounterexample.lean) proves `exists_full_coulomb_counterexample`. [StatementAudit.lean](StatementAudit.lean) displays the continuum hypotheses and conclusion.

With Elan, Git and Python 3 installed, run

```sh
lake exe cache get
python3 verify.py
```

The [original archive](https://github.com/felixfei-research/hartree-fock-kinetic-energy/tree/v1.0.1/lean) includes all 127 modules and the logs cited in §6.1. This edition retains the modules used by the theorem and its statement checks.
