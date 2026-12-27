module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import HadamardFirstCases668

@[expose] public section

namespace Hadamard

def IsHadamard {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
    (∀ (i j : Fin n), M i j ∈ ({1, -1} : Finset ℝ)) ∧
    |M.det| = n ^ ((n : ℝ) / 2)

noncomputable def hadamardConstant : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ¬ ∃ M, IsHadamard (n := 4 * k) M), (4 * k : ℕ∞)

theorem HadamardConjecture.variants.first_cases : 668 ≤ hadamardConstant := by
  refine le_iInf fun k => le_iInf fun hk => ?_
  by_cases hle : k ≤ 166
  · rcases Internal.exists_realHadamard_four_mul_of_le_166 hle with ⟨M, hM1, hM2⟩
    exact False.elim (hk ⟨M, hM1, hM2⟩)
  · have hge : 668 ≤ 4 * k := by omega
    have hcast : ((668 : ℕ) : ℕ∞) ≤ ((4 * k : ℕ) : ℕ∞) := by
      exact_mod_cast hge
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast

end Hadamard
