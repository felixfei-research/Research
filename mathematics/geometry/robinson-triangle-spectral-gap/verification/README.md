# Verifying the Robinson triangle spectral gap

[Manuscript and citation](../README.md)

The scripts construct all nine level-ten witnesses locally from the substitution rules. No binary download is needed. The reference run used Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. Use a fresh writable copy of this directory. The computation writes several hundred megabytes and replaces earlier outputs in that directory.

Run the following commands on Linux with assertions enabled.

```sh
sha256sum -c SHA256SUMS
python -m pip install numpy==2.3.5 scipy==1.17.0
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python robinson_corona_k.py 2
python robinson_ims_exact.py
python robinson_propose_factors.py 10 0 1 2 3 4 5 6 7 8
python robinson_verify_factors.py 0 1 2 3 4 5 6 7 8
```

The first two scripts enumerate the coronas and bound the localization error. The third uses a numerical factorization to propose integer factors and permutations. The fourth reconstructs each local operator and verifies the proposed witnesses with integer arithmetic. Do not use optimized Python mode or set PYTHONOPTIMIZE.

[Reference results](reference.json) report the nine residual numerators in the paper, each over 2^56. Check all nine PASS fields and the strict bound 100000 times the numerator less than the denominator. Different sparse orderings can produce other valid witnesses.
