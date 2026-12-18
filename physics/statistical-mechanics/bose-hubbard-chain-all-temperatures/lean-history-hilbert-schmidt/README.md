# Hilbert–Schmidt bond-history transfer for the Bose–Hubbard chain

Lean formalization of the single-site Hilbert–Schmidt bound and cutoff convergence in [“Transfer on bond histories,” §3 of the manuscript](https://github.com/felixfei-research/Research/blob/750419e4dda5cb46c406c175716e663957a95d81/physics/statistical-mechanics/bose-hubbard-chain-all-temperatures/proof.md#transfer-on-bond-histories). The hypotheses are inverse temperature β > 0, repulsion U > 0, hopping J ≥ 0, and arbitrary real chemical potential μ.

A history has an ordered tuple of event times in (0,1), with counting measure over its plus/minus marks. The history measure is the countable sum of these restricted Lebesgue measures, including the empty history. The cutoff kernel is the trace of the actual ordered strictly time-separated occupation word, with onsite factors and the physical √(βJ) ladder factors, and can be set to zero on time ties. The proof decomposes the product history measure into chronological chambers, reindexes time and marks, bounds mixed cutoff products by the heat trace of the paired (not ordinary hopping) doubled Hamiltonian, and bounds that trace uniformly. The mixed-cutoff comparison is an inequality, not a statement that the exact finite mixed heat-trace identity was checked. The real uncut kernel is the almost-everywhere finite monotone occupation-cutoff limit, is in L² of the product history measure, and is approached in squared L² norm.

The named endpoints are `BoseTransfer.mixed_cutoff_hs_bound`, `BoseTransfer.physical_transfer_hilbert_schmidt`, `BoseTransfer.real_kernel_memLp`, and `BoseTransfer.cutoff_l2_squared_tends_zero`. The L² kernel statement is the Hilbert–Schmidt kernel bound. It does not formalize integral-operator spectral theory, winding separation, block-insertion kernels, thermodynamic limits, clustering, or analytic pressure.

## Prepared replay

With Lean 4.24.0 and the exact prebuilt dependency commits listed in `lake-manifest.json`:

```sh
BOSE_PACKAGES_DIR=/path/to/prepared/.lake/packages bash verify-history-hilbert-schmidt.sh
```

Set `BOSE_LEAN` to the exact Lean executable if needed. The script checks the compiler hash, the nine Git pins and tracked checkout cleanliness, and the payload checksums, then compiles the listed modules in an isolated scratch directory and checks the exact four axiom reports. It neither bootstraps nor downloads the cache. Cli is source-checked but not imported. The author compiled all listed sources and ran the separate audit with the pinned compiler and prepared dependencies.
