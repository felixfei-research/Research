# Finite-basis calculations

The [basis table](data/main_basis_table.csv) compares full configuration interaction and restricted Hartree–Fock for $[\mathrm{HeH}_3]^{3+}$. The [continuum proof](../lean/) treats the large-charge limit.

Use a Python 3.12 virtual environment and a PySCF build with Libxc.

```sh
python3 -m pip install -r requirements.txt
python3 code/audit_data.py
python3 code/verify_symbolic.py
python3 code/make_figures.py
python3 code/molecules/packed_twoelectron.py --R 1.8 --b 2.7 --basis cc-pvtz --output reruns/cc-pVTZ.json
```

Other bases are `cc-pvqz`, `He5Z_HQZ`, `cc-pv5z` and `aug-cc-pvqz`. For the [density calculation](code/response_decomposition.py), use `--basis cc-pvqz` and observe the [quadrature limits](data/density/DIAGNOSTIC_STATUS.md).
