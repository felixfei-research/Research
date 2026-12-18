# Lean certificate: binary collision speeds

Companion to Part III §4 of Felix Dongting Fei’s granular homogeneous-cooling relative-entropy manuscript.

The certificate starts from the actual hard-sphere impact update for the pair (u,0) and a unit impact normal. It derives both normalized postcollision speeds, their squared-sum energy loss, and the strict increase in the sum of speeds on non-grazing, non-head-on impacts. It also verifies the normalization bounds from the unit normal and the restitution parameter. The certificate does not concern the angular integral, the Boltzmann equation, or the entropy theorem.

With Elan, run from this directory:

```sh
lake exe cache get
lake build GranularCollision
lake env lean Verify.lean
```
