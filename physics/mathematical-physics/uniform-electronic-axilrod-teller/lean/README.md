# Lean certificate: the Axilrod–Teller–Muto triangle factor

Companion to “Statement and notation” in Felix Dongting Fei’s uniform electronic Axilrod–Teller manuscript.

The certificate derives the trace of the three actual real 3×3 dipole-numerator matrices and simplifies it for closed edge vectors. For nonzero edge lengths it normalizes the dipoles and obtains the signed triangle expression with interior cosines represented by the negative adjacent directed-edge dot products divided by their lengths. The identity includes nonzero collinear edge triples. It verifies the finite tensor identity, not the spectral derivation or the uniform electronic asymptotic.

With Elan, run from this directory:

```sh
lake exe cache get
lake build AxilrodTellerTriangle
lake env lean Verify.lean
```
