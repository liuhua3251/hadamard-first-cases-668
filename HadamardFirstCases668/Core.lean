module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Core Integer Hadamard Definitions, Reindexing, Kronecker Product, and Real Bridge

This module develops the integer Hadamard framework (`IsIntHadamardGen` on arbitrary finite index
types and `IsIntHadamard` on `Fin n`), proves left-to-right orthogonality symmetry
(`Mᵀ * M = n • 1` from `M * Mᵀ = n • 1`), lifts integer Hadamard matrices to real Hadamard
matrices attaining `|det M| = n ^ (n / 2)`, and establishes base orders (`0, 1, 2, 4`) and
Kronecker product closure (`m, n → m * n`).
-/

namespace Hadamard.Internal

open scoped Matrix

/-- An integer matrix over a finite index type `α` is Hadamard if all entries lie in `{1, -1}`
and `M * Mᵀ = |α| • 1`. -/
def IsIntHadamardGen {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℤ) : Prop :=
  (∀ i j : α, M i j = 1 ∨ M i j = -1) ∧
    M * Mᵀ = (Fintype.card α : ℤ) • (1 : Matrix α α ℤ)

/-- An `n × n` integer matrix indexed by `Fin n` is Hadamard if all entries lie in `{1, -1}`
and `M * Mᵀ = n • 1`. -/
def IsIntHadamard {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j : Fin n, M i j = 1 ∨ M i j = -1) ∧
    M * Mᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- Equivalence between `IsIntHadamard` and `IsIntHadamardGen` on `Fin n`. -/
theorem isIntHadamard_iff_gen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    IsIntHadamard M ↔ IsIntHadamardGen M := by
  simp only [IsIntHadamard, IsIntHadamardGen, Fintype.card_fin]

/-- Transport `IsIntHadamardGen` along an equivalence `e : β ≃ α`. -/
theorem IsIntHadamardGen.submatrix_equiv {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {M : Matrix α α ℤ} (hM : IsIntHadamardGen M) (e : β ≃ α) :
    IsIntHadamardGen (Matrix.submatrix M e e) := by
  refine ⟨fun i j => hM.1 (e i) (e j), ?_⟩
  ext i j
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr e.symm
  have hmul : (Matrix.submatrix M e e * (Matrix.submatrix M e e)ᵀ) i j =
      (M * Mᵀ) (e i) (e j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    exact e.sum_comp (fun k => M (e i) k * M (e j) k)
  rw [hmul, hM.2]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hcard]
  by_cases hij : i = j
  · subst hij
    simp
  · have he : e i ≠ e j := fun h => hij (e.injective h)
    simp [hij, he]

/-- Convert a generalized integer Hadamard matrix of cardinality `n` into an `IsIntHadamard`
witness on `Fin n`. -/
theorem exists_intHadamard_of_gen {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    {M : Matrix α α ℤ} (hM : IsIntHadamardGen M) (hn : Fintype.card α = n) :
    ∃ N : Matrix (Fin n) (Fin n) ℤ, IsIntHadamard N := by
  let e : Fin n ≃ α := (Fintype.equivFinOfCardEq hn).symm
  exact ⟨Matrix.submatrix M e e, (isIntHadamard_iff_gen _).mpr (hM.submatrix_equiv e)⟩

/-- Transport integer Hadamard existence along an equality of orders `m = n`. -/
theorem exists_intHadamard_of_eq {m n : ℕ} (h : m = n)
    (hm : ∃ M : Matrix (Fin m) (Fin m) ℤ, IsIntHadamard M) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, IsIntHadamard M :=
  h ▸ hm

/-- Row orthogonality `M * Mᵀ = |α| • 1` implies column orthogonality `Mᵀ * M = |α| • 1`. -/
theorem IsIntHadamardGen.transpose_mul_self {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℤ} (hM : IsIntHadamardGen M) :
    Mᵀ * M = (Fintype.card α : ℤ) • (1 : Matrix α α ℤ) := by
  by_cases h0 : Fintype.card α = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    ext i
    exact isEmptyElim i
  · have hn : (Fintype.card α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    let A : Matrix α α ℚ := M.map Int.cast
    have hA : A * ((Fintype.card α : ℚ)⁻¹ • Aᵀ) = 1 := by
      ext i j
      have hent := congr_fun (congr_fun hM.2 i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, A, Matrix.map_apply] at hent ⊢
      have hpull : (∑ k : α, (M i k : ℚ) * ((Fintype.card α : ℚ)⁻¹ * (M j k : ℚ))) =
          (Fintype.card α : ℚ)⁻¹ * (((∑ k : α, M i k * M j k : ℤ) : ℚ)) := by
        simp only [Int.cast_sum, Int.cast_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hpull, hent]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, Int.cast_natCast]
        exact inv_mul_cancel₀ hn
      · simp only [hij, ↓reduceIte, mul_zero, Int.cast_zero]
    have hA' : ((Fintype.card α : ℚ)⁻¹ • Aᵀ) * A = 1 :=
      mul_eq_one_comm.mp hA
    ext i j
    have hq := congr_fun (congr_fun hA' i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, A, Matrix.map_apply] at hq
    have hpull2 : (∑ k : α, ((Fintype.card α : ℚ)⁻¹ * (M k i : ℚ)) * (M k j : ℚ)) =
        (Fintype.card α : ℚ)⁻¹ * (((∑ k : α, M k i * M k j : ℤ) : ℚ)) := by
      simp only [Int.cast_sum, Int.cast_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hpull2] at hq
    have hcast : (((Mᵀ * M) i j : ℤ) : ℚ) =
        ((((Fintype.card α : ℤ) • (1 : Matrix α α ℤ)) i j : ℤ) : ℚ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      have hmul : (((∑ k : α, M k i * M k j : ℤ) : ℚ)) =
          (Fintype.card α : ℚ) * (if i = j then (1 : ℚ) else 0) := by
        calc
          (((∑ k : α, M k i * M k j : ℤ) : ℚ))
            = (Fintype.card α : ℚ) * ((Fintype.card α : ℚ)⁻¹ *
                (((∑ k : α, M k i * M k j : ℤ) : ℚ))) := by
              rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
          _ = (Fintype.card α : ℚ) * (if i = j then (1 : ℚ) else 0) := by
              rw [hq]
      rw [hmul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one, Int.cast_natCast]
      · simp only [hij, ↓reduceIte, mul_zero, Int.cast_zero]
    exact Int.cast_injective hcast

/-- Column orthogonality `Mᵀ * M = n • 1` for `IsIntHadamard`. -/
theorem IsIntHadamard.transpose_mul_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsIntHadamard M) :
    Mᵀ * M = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  simpa only [Fintype.card_fin] using
    ((isIntHadamard_iff_gen M).mp hM).transpose_mul_self

/-- Cast an `n × n` integer Hadamard matrix to a real Hadamard matrix satisfying
`|MR.det| = (n : ℝ) ^ ((n : ℝ) / 2)`. -/
theorem IsIntHadamard.toRealHadamard {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsIntHadamard M) :
    ∃ MR : Matrix (Fin n) (Fin n) ℝ,
      (∀ (i j : Fin n), MR i j ∈ ({1, -1} : Finset ℝ)) ∧
      |MR.det| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  let MR : Matrix (Fin n) (Fin n) ℝ := M.map Int.cast
  refine ⟨MR, ?_, ?_⟩
  · intro i j
    simp only [Finset.mem_insert, Finset.mem_singleton, MR, Matrix.map_apply]
    rcases hM.1 i j with h1 | h1
    · left
      simp [h1]
    · right
      simp [h1]
  · have hMR : MR * MRᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      have hent := congr_fun (congr_fun hM.2 i) j
      have hentR := congrArg (Int.cast : ℤ → ℝ) hent
      simpa [MR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply] using hentR
    have hdet_sq : MR.det ^ 2 = (n : ℝ) ^ n :=
      calc
        MR.det ^ 2 = MR.det * MR.det := sq MR.det
        _ = MR.det * MRᵀ.det := by rw [Matrix.det_transpose]
        _ = (MR * MRᵀ).det := (Matrix.det_mul MR MRᵀ).symm
        _ = ((n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by rw [hMR]
        _ = (n : ℝ) ^ n := by
          rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    have hrhs_sq : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n :=
      calc
        ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2
          = ((n : ℝ) ^ ((n : ℝ) / 2)) ^ ((2 : ℕ) : ℝ) :=
            (Real.rpow_natCast ((n : ℝ) ^ ((n : ℝ) / 2)) 2).symm
        _ = (n : ℝ) ^ (((n : ℝ) / 2) * ((2 : ℕ) : ℝ)) :=
            (Real.rpow_mul (Nat.cast_nonneg n) ((n : ℝ) / 2) ((2 : ℕ) : ℝ)).symm
        _ = (n : ℝ) ^ (n : ℝ) := by
            congr 1
            norm_num
        _ = (n : ℝ) ^ n := Real.rpow_natCast (n : ℝ) n
    have hsq : |MR.det| ^ 2 = ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by
      rw [sq_abs, hdet_sq, hrhs_sq]
    have ha : 0 ≤ |MR.det| := abs_nonneg MR.det
    have hb : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) :=
      Real.rpow_nonneg (Nat.cast_nonneg n) ((n : ℝ) / 2)
    have hdiff : (|MR.det| - (n : ℝ) ^ ((n : ℝ) / 2)) *
        (|MR.det| + (n : ℝ) ^ ((n : ℝ) / 2)) = 0 :=
      calc
        (|MR.det| - (n : ℝ) ^ ((n : ℝ) / 2)) * (|MR.det| + (n : ℝ) ^ ((n : ℝ) / 2))
          = |MR.det| ^ 2 - ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hsq
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · linarith

/-- Empty integer Hadamard matrix of order `0`. -/
theorem exists_intHadamard_zero :
    ∃ M : Matrix (Fin 0) (Fin 0) ℤ, IsIntHadamard M := by
  refine ⟨Matrix.of fun i _ => Fin.elim0 i, ⟨fun i _ => Fin.elim0 i, ?_⟩⟩
  ext i
  exact Fin.elim0 i

/-- Integer Hadamard matrix `[1]` of order `1`. -/
theorem exists_intHadamard_one :
    ∃ M : Matrix (Fin 1) (Fin 1) ℤ, IsIntHadamard M := by
  have hgen : IsIntHadamardGen (1 : Matrix Unit Unit ℤ) := by
    refine ⟨fun i j => ?_, ?_⟩
    · left
      have hij : i = j := Subsingleton.elim i j
      subst hij
      rfl
    · rw [Matrix.transpose_one, Matrix.mul_one, Fintype.card_unit, Nat.cast_one, one_smul]
  exact exists_intHadamard_of_gen hgen Fintype.card_unit

/-- Sylvester integer Hadamard matrix `[[1, 1], [1, -1]]` of order `2`. -/
theorem exists_intHadamard_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, IsIntHadamard M := by
  let U1 : Matrix Unit Unit ℤ := 1
  let H2 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := Matrix.fromBlocks U1 U1 U1 (-U1)
  have h1 : ∀ u v : Unit, U1 u v = 1 := fun u v => by
    have huv : u = v := Subsingleton.elim u v
    subst huv
    rfl
  have hgen : IsIntHadamardGen H2 := by
    refine ⟨fun i j => ?_, ?_⟩
    · rcases i with u | u <;> rcases j with v | v
      · left; exact h1 u v
      · left; exact h1 u v
      · left; exact h1 u v
      · right; change -(U1 u v) = -1; rw [h1 u v]
    · dsimp only [H2, U1]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg,
        Matrix.transpose_one, Matrix.fromBlocks_multiply, Fintype.card_sum,
        Fintype.card_unit, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
      · ext u v; have huv := Subsingleton.elim u v; subst huv; simp
      · ext u v; have huv := Subsingleton.elim u v; subst huv; simp
      · ext u v; have huv := Subsingleton.elim u v; subst huv; simp
      · ext u v; have huv := Subsingleton.elim u v; subst huv; simp
  have hcard : Fintype.card (Unit ⊕ Unit) = 2 := by
    rw [Fintype.card_sum, Fintype.card_unit]
  exact exists_intHadamard_of_gen hgen hcard

/-- Kronecker product closure: integer Hadamard matrices of orders `m` and `n` yield an integer
Hadamard matrix of order `m * n`. -/
theorem exists_intHadamard_mul {m n : ℕ}
    (hm : ∃ A : Matrix (Fin m) (Fin m) ℤ, IsIntHadamard A)
    (hn : ∃ B : Matrix (Fin n) (Fin n) ℤ, IsIntHadamard B) :
    ∃ M : Matrix (Fin (m * n)) (Fin (m * n)) ℤ, IsIntHadamard M := by
  rcases hm with ⟨A, hA⟩
  rcases hA with ⟨hA1, hA2⟩
  rcases hn with ⟨B, hB⟩
  rcases hB with ⟨hB1, hB2⟩
  let K : Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ :=
    Matrix.of fun p q => A p.1 q.1 * B p.2 q.2
  have hgen : IsIntHadamardGen K := by
    refine ⟨fun p q => ?_, ?_⟩
    · dsimp only [K, Matrix.of_apply]
      rcases hA1 p.1 q.1 with ha | ha
      · rcases hB1 p.2 q.2 with hb | hb
        · left; rw [ha, hb, mul_one]
        · right; rw [ha, hb, one_mul]
      · rcases hB1 p.2 q.2 with hb | hb
        · right; rw [ha, hb, mul_one]
        · left; rw [ha, hb]; ring
    · ext p q
      have hsum : (K * Kᵀ) p q = (A * Aᵀ) p.1 q.1 * (B * Bᵀ) p.2 q.2 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, K, Matrix.of_apply,
          Fintype.sum_prod_type]
        calc
          (∑ r1 : Fin m, ∑ r2 : Fin n, A p.1 r1 * B p.2 r2 * (A q.1 r1 * B q.2 r2))
            = ∑ r1 : Fin m, ∑ r2 : Fin n, (A p.1 r1 * A q.1 r1) * (B p.2 r2 * B q.2 r2) :=
              Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => by ring
          _ = ∑ r1 : Fin m, ((A p.1 r1 * A q.1 r1) * (∑ r2 : Fin n, B p.2 r2 * B q.2 r2)) :=
              Finset.sum_congr rfl fun r1 _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ r1 : Fin m, A p.1 r1 * A q.1 r1) * (∑ r2 : Fin n, B p.2 r2 * B q.2 r2) :=
              (Finset.sum_mul _ _ _).symm
      rw [hsum, hA2, hB2]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_mul]
      by_cases h1 : p.1 = q.1
      · by_cases h2 : p.2 = q.2
        · have hpq : p = q := Prod.ext h1 h2
          simp [hpq]
        · have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
          simp [h1, h2, hpq]
      · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
        simp [h1, hpq]
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact exists_intHadamard_of_gen hgen hcard

/-- Integer Hadamard matrix of order `4 = 2 * 2`. -/
theorem exists_intHadamard_four :
    ∃ M : Matrix (Fin 4) (Fin 4) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 2 = 4)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_two)

end Hadamard.Internal
