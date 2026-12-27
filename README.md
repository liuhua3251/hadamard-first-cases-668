# Existence of Hadamard Matrices for All Orders `4 * k ≤ 664`

A Lean `v4.36.0` / Mathlib `v4.36.0` formalization proving
`Hadamard.HadamardConjecture.variants.first_cases : 668 ≤ hadamardConstant` — establishing that
a real Hadamard matrix exists for every order `4 * k` with `0 ≤ k ≤ 166` (`0, 4, 8, …, 664`),
prepared for the [Palomar Registry](https://palomar-registry.org/).

## Architecture

Rather than storing dense `664 × 664` literal matrices, the library works over `ℤ`
(`M * Mᵀ = n • 1`) inside `namespace Hadamard.Internal` and lifts to `ℝ` via determinant-squared
identities (`|M.det| = n ^ ((n : ℝ) / 2)`):

- `Challenge.lean` / `Solution.lean` — trusted statement surface (`Hadamard.IsHadamard`,
  `Hadamard.hadamardConstant`, `Hadamard.HadamardConjecture.variants.first_cases`) and final proof.
- `HadamardFirstCases668/Core.lean` — `IsIntHadamardGen`, `IsIntHadamard`, reindexing along finite
  equivalences, `Mᵀ * M = n • 1` symmetry, `toRealHadamard`, base orders `0, 1, 2, 4`, and
  Kronecker product closure (`exists_intHadamard_mul`).
- `HadamardFirstCases668/Paley.lean` — Jacobsthal shift autocorrelation over finite fields of odd
  characteristic (`GaloisField p r`), Paley Type I (`p ^ r + 1` for `p ^ r ≡ 3 mod 4`), and Paley
  Type II (`2 * (p ^ r + 1)` for `p ^ r ≡ 1 mod 4`).
- `HadamardFirstCases668/Miyamoto.lean` — primitive-root-free, unnormalized-`K` block proof of
  Miyamoto's 1991 theorem (`H(p ^ r - 1) → H(4 * p ^ r)` for odd prime powers `p ^ r ≡ 1 mod 4`).
- `HadamardFirstCases668/GoethalsSeidel.lean` — Goethals–Seidel `4 × 4` circulant/back-circulant
  array over `ZMod m` and pure primitive-recursive `List Bool` autocorrelation verifier
  `checkGSBool` (discharged in the kernel via `by decide`, zero `native_decide`).
- `HadamardFirstCases668/Sequences.lean` — kernel-verified Goethals–Seidel quadruples for all 16
  remaining primitive odd lengths `m ∈ {23, 39, 43, 47, 59, 65, 67, 93, 103, 107, 119, 127, 133,
  151, 153, 163}` (including Kharaghani–Tayfeh-Rezaie order `428 = 4 * 107`).
- `HadamardFirstCases668/Coverage.lean` — topologically ordered existence theorems for all 167
  orders `4 * k ≤ 664` and depth-6 binary decision trees proving
  `exists_realHadamard_four_mul_of_le_166`.

## Coverage Breakdown (`167 / 167` orders, `0 ≤ k ≤ 166`)

| Construction | Orders Covered |
|---|---:|
| Base order `0` (`k = 0`) | 1 |
| Base / Kronecker products (`4 = 2 × 2` and `2 × (2k)`) | 52 |
| Paley Type I (`p ^ r + 1`, `p ^ r ≡ 3 mod 4`) | 66 |
| Paley Type II (`2 * (p ^ r + 1)`, `p ^ r ≡ 1 mod 4`) | 24 |
| Miyamoto `H(4q)` (`q = p ^ r ≡ 1 mod 4` from `H(q - 1)`) | 8 |
| Explicit Goethals–Seidel quadruples (`4 * m`) | 16 |
| **Total** | **167** |

## Verification

```bash
python3 scripts/check-lean-sources.py
palomar-kit check --full
```
