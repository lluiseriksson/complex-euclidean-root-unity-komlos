# Uniform Dimension-Free Root-of-Unity Komlós Bounds and Sharp All-Block-Dimension Euclidean Discrepancy

**AIRR.SCIENCE Record:** `ARR-2026-60WTENCYA59E2A0T` (`v1`)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Certified Main Results

| Problem / Quantity | Prior Best / Baseline | Certified Exact-Q Bound | 50-dps / Notes |
| --- | --- | --- | --- |
| Cube roots `Udisc_{3r}(C)` (`r >= 1`) | No finite bound | `<= 254/5 = 50.8` (`51.87` 1-line) | 3D BnB `4,690` nodes (`alpha <= 0.355`) |
| All roots `sup_{q>=2} Udisc_q(C)` (incl. odd) | No finite bound | `<= 146` (`145.49`) | 4D BnB `3,962` nodes (`alpha <= 0.410`) |
| All-`k` Euclidean `K_{l_inf(l_2^k)}` | `6.839*sqrt(k)` (splitting) | `<= 6*j_{k/2-1,1}/sqrt(k)` (analytic) | `<= 2.855*sqrt(k)` (`2.40x` sharper) |
| Quaternionic `K_{l_inf(l_2^4)}` | `2*C_24 ≈ 13.678` | `<= 221/20 = 11.05` | `<= 10.95` (Plancherel `J_1^2`) |
| 3D Euclidean `K_{l_inf(l_2^3)}` | `sqrt(3)*C_24 ≈ 11.845` | `<= 207/20 = 10.35` | `<= 10.285` (3D Beta `p=2`) |
| Complex `cdisc(C) <= K_{l_inf(l_2^2)}` | `130.11` (GK 2026) / `9.6716` (split) | `<= 239/25 = 9.56` | `<= 9.52` (beats coordinate splitting) |
| Even roots `Udisc_{2r}(C)` | `9.6716` (split via `C_24`) | `<= 239/25 = 9.56` | `<= 9.52` |

## Independent Verification Pipeline

1. **AST-audited zero-float exact-Q certifier** (`0` floats, `0` banned imports, SHA-256 `310e24c99fae1151`):
   ```bash
   python3 scripts/verify_zero_float.py
   ```
2. **Independent 50-digit `mpmath` cross-verifier**:
   ```bash
   python3 scripts/verify_mpmath_iv.py
   ```
3. **Adversarial `pytest` suite** (8/8 tests):
   ```bash
   pytest -v tests/test_complex_komlos.py
   ```
4. **Standalone `Init`-only Lean 4.36.0 formalization** (12 constructive theorems, `0 sorryAx`, `0 Classical.choice`, `0 Lean.ofReduceBool`):
   ```bash
   lean -DwarningAsError=true lean/ComplexKomlosCert.lean
   ```
