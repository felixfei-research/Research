# Finite-basis calculations

The [basis table](data/main_basis_table.csv) compares full configuration interaction with restricted Hartree–Fock for $[\mathrm{HeH}_3]^{3+}$. The [continuum theorem](../lean/) concerns a separate large-charge limit.

Use Python 3.12 in a virtual environment. On macOS, use a PySCF build with Libxc.

```sh
python3 -m pip install -r requirements.txt
python3 code/audit_data.py
python3 code/verify_symbolic.py
python3 code/make_figures.py
python3 code/molecules/packed_twoelectron.py --R 1.8 --b 2.7 --basis cc-pvtz --output reruns/cc-pVTZ.json
```

For the other rows use `cc-pvqz`, `He5Z_HQZ`, `cc-pv5z` or `aug-cc-pvqz`. The [density analysis](code/response_decomposition.py) uses `--basis cc-pvqz`. See the [limits of the quadrature](data/density/DIAGNOSTIC_STATUS.md).
