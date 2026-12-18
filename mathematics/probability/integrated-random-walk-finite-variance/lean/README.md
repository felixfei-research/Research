# Finite survival bootstrap

Companion to “Bootstrap survival bound and harmonic normalization” in the integrated random walk finite variance manuscript (proof.md blob 51aa631290004f17034b41bbece98995d72a5e7a).

The code bounds the actual finite dyadic product sum used in (7) by its geometric budget and proves the finite-horizon absorption leading to (9), from supplied defect, exceptional-endpoint, and small-time inputs. It takes the maximum of the normalized survival sequence over the actual finite horizon; no uniform bound for that sequence is assumed. The shell sum in (5), the probabilistic estimates giving the inputs, harmonicity, and the persistence theorem are not formalized.

Replay with `bash verify.sh`.
