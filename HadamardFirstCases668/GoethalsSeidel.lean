module

public import HadamardFirstCases668.Core
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Goethals–Seidel Circulant Array and Fast Kernel Autocorrelation Verifier

This module formalizes the Goethals–Seidel `4 × 4` block array over `ZMod m`: given four `±1`
sequences of length `m > 0` whose periodic autocorrelations sum to zero at every nonzero shift
`1 ≤ s < m`, the Goethals–Seidel construction produces an integer Hadamard matrix of order `4 * m`.

To enable fast kernel reduction via `decide` (with zero `native_decide`), the periodic
autocorrelation check `checkGSBool` is implemented by pure structural recursion on `List Bool` and
`ℕ` (counting `Bool` matches against pre-doubled tails `(a ++ a).tail`), avoiding `Finset`, `ℤ`,
and `Nat.mod` during `decide` evaluation.
-/

namespace Hadamard.Internal

open scoped Matrix

/-- Circulant matrix over a finite additive commutative group `G`: `(circ f)_{i, j} = f (j - i)`. -/
def circ {G : Type*} [AddCommGroup G] (f : G → ℤ) : Matrix G G ℤ :=
  Matrix.of fun i j => f (j - i)

/-- Back-circulant involution matrix over `G`: `(revMat G)_{i, j} = [i + j = 0]`. -/
def revMat (G : Type*) [AddCommGroup G] [DecidableEq G] : Matrix G G ℤ :=
  Matrix.of fun i j => if i + j = 0 then 1 else 0

private theorem circ_transpose {G : Type*} [AddCommGroup G] (f : G → ℤ) :
    (circ f)ᵀ = circ (fun x => f (-x)) := by
  ext i j
  dsimp only [circ, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  abel

private theorem circ_mul_revMat_apply {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℤ) (i k : G) :
    (circ f * revMat G) i k = f (-(i + k)) := by
  rw [Matrix.mul_apply]
  dsimp only [circ, revMat, Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem (-k) (Finset.mem_univ (-k)) (fun j _ hjk => by
    have hne : j + k ≠ 0 := fun h0 => hjk (by
      calc
        j = (j + k) - k := by abel
        _ = 0 - k := by rw [h0]
        _ = -k := by abel)
    rw [ite_eq_right hne, mul_zero])]
  have hk0 : -k + k = 0 := by abel
  rw [ite_eq_left hk0, mul_one]
  congr 1
  abel

private theorem circ_mul_revMat_transpose {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℤ) :
    (circ f * revMat G)ᵀ = circ f * revMat G := by
  ext i k
  rw [Matrix.transpose_apply, circ_mul_revMat_apply, circ_mul_revMat_apply, add_comm k i]

private theorem revMat_mul_circ_transpose {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℤ) :
    revMat G * (circ f)ᵀ = circ f * revMat G := by
  ext i k
  rw [circ_mul_revMat_apply, Matrix.mul_apply]
  dsimp only [circ, revMat, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem (-i) (Finset.mem_univ (-i)) (fun j _ hji => by
    have hne : i + j ≠ 0 := fun h0 => hji (by
      calc
        j = (i + j) - i := by abel
        _ = 0 - i := by rw [h0]
        _ = -i := by abel)
    rw [ite_eq_right hne, zero_mul])]
  have hi0 : i + (-i) = 0 := by abel
  rw [ite_eq_left hi0, one_mul]
  congr 1
  abel

private theorem revMat_mul_circ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f : G → ℤ) :
    revMat G * circ f = (circ f)ᵀ * revMat G := by
  have h := revMat_mul_circ_transpose (G := G) (fun x => f (-x))
  rw [← circ_transpose, Matrix.transpose_transpose] at h
  exact h

private theorem revMat_mul_self (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    revMat G * revMat G = 1 := by
  ext i k
  rw [Matrix.mul_apply]
  dsimp only [revMat, Matrix.of_apply]
  rw [Finset.sum_eq_single_of_mem (-i) (Finset.mem_univ (-i)) (fun j _ hji => by
    have hne : i + j ≠ 0 := fun h0 => hji (by
      calc
        j = (i + j) - i := by abel
        _ = 0 - i := by rw [h0]
        _ = -i := by abel)
    rw [ite_eq_right hne, zero_mul])]
  have hi0 : i + (-i) = 0 := by abel
  rw [ite_eq_left hi0, one_mul]
  by_cases hik : i = k
  · subst hik
    have h0 : -i + i = 0 := by abel
    rw [ite_eq_left h0, Matrix.one_apply_eq]
  · have hne : -i + k ≠ 0 := fun h0 => hik (by
      calc
        i = k - (-i + k) := by abel
        _ = k - 0 := by rw [h0]
        _ = k := by abel)
    rw [ite_eq_right hne, Matrix.one_apply_ne hik]

private theorem circ_comm {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℤ) :
    circ f * circ g = circ g * circ f := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  dsimp only [circ, Matrix.of_apply]
  let e : G ≃ G :=
    { toFun := fun j => i + k - j
      invFun := fun j => i + k - j
      left_inv := fun j => by change i + k - (i + k - j) = j; abel
      right_inv := fun j => by change i + k - (i + k - j) = j; abel }
  rw [← e.sum_comp (fun j => f (j - i) * g (k - j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  change f (i + k - j - i) * g (k - (i + k - j)) = g (j - i) * f (k - j)
  have h1 : i + k - j - i = k - j := by abel
  have h2 : k - (i + k - j) = j - i := by abel
  rw [h1, h2, mul_comm]

private theorem circ_rev_mul_transpose {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f g : G → ℤ) :
    (circ f * revMat G) * (circ g)ᵀ = (circ f * circ g) * revMat G := by
  rw [Matrix.mul_assoc, revMat_mul_circ_transpose, ← Matrix.mul_assoc]

private theorem circ_mul_rev_transpose {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f g : G → ℤ) :
    circ f * (circ g * revMat G)ᵀ = (circ f * circ g) * revMat G := by
  rw [circ_mul_revMat_transpose, ← Matrix.mul_assoc]

private theorem circ_rev_mul_rev_transpose {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f g : G → ℤ) :
    (circ f * revMat G) * (circ g * revMat G)ᵀ = circ f * (circ g)ᵀ := by
  rw [circ_mul_revMat_transpose]
  calc
    (circ f * revMat G) * (circ g * revMat G)
      = circ f * ((revMat G * circ g) * revMat G) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (revMat G)]
    _ = circ f * (((circ g)ᵀ * revMat G) * revMat G) := by rw [revMat_mul_circ]
    _ = circ f * ((circ g)ᵀ * (revMat G * revMat G)) := by rw [Matrix.mul_assoc (circ g)ᵀ]
    _ = circ f * (circ g)ᵀ := by rw [revMat_mul_self, Matrix.mul_one]

/-- The `4 × 4` block Goethals–Seidel matrix over a finite abelian group `G`. -/
def gsMatrix {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (fA fB fC fD : G → ℤ) :
    Matrix ((G ⊕ G) ⊕ (G ⊕ G)) ((G ⊕ G) ⊕ (G ⊕ G)) ℤ :=
  let A := circ fA
  let B := circ fB
  let C := circ fC
  let D := circ fD
  let R := revMat G
  let Q11 := Matrix.fromBlocks A (B * R) (-(B * R)) A
  let Q12 := Matrix.fromBlocks (C * R) (D * R) (Dᵀ * R) (-(Cᵀ * R))
  let Q21 := Matrix.fromBlocks (-(C * R)) (-(Dᵀ * R)) (-(D * R)) (Cᵀ * R)
  let Q22 := Matrix.fromBlocks A (Bᵀ * R) (-(Bᵀ * R)) A
  Matrix.fromBlocks Q11 Q12 Q21 Q22

/-- Goethals–Seidel theorem over any finite abelian group `G`: four `±1` functions `fA, fB, fC, fD`
satisfying `A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * |G|) • 1` yield an integer Hadamard matrix on
`(G ⊕ G) ⊕ (G ⊕ G)`. -/
theorem isIntHadamardGen_gsMatrix {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {fA fB fC fD : G → ℤ}
    (hA : ∀ x : G, fA x = 1 ∨ fA x = -1)
    (hB : ∀ x : G, fB x = 1 ∨ fB x = -1)
    (hC : ∀ x : G, fC x = 1 ∨ fC x = -1)
    (hD : ∀ x : G, fD x = 1 ∨ fD x = -1)
    (horth : circ fA * (circ fA)ᵀ + circ fB * (circ fB)ᵀ +
        circ fC * (circ fC)ᵀ + circ fD * (circ fD)ᵀ =
      (4 * (Fintype.card G : ℤ)) • (1 : Matrix G G ℤ)) :
    IsIntHadamardGen (gsMatrix fA fB fC fD) := by
  let fB' : G → ℤ := fun x => fB (-x)
  let fC' : G → ℤ := fun x => fC (-x)
  let fD' : G → ℤ := fun x => fD (-x)
  have neg_pm : ∀ {z : ℤ}, (z = 1 ∨ z = -1) → (-z = 1 ∨ -z = -1) := by
    intro z hz
    rcases hz with h | h
    · right; rw [h]
    · left; rw [h]; ring
  refine ⟨fun u v => ?_, ?_⟩
  · rcases u with (i | i) | (i | i) <;> rcases v with (j | j) | (j | j)
    · exact hA (j - i)
    · change (circ fB * revMat G) i j = 1 ∨ (circ fB * revMat G) i j = -1
      rw [circ_mul_revMat_apply]; exact hB (-(i + j))
    · change (circ fC * revMat G) i j = 1 ∨ (circ fC * revMat G) i j = -1
      rw [circ_mul_revMat_apply]; exact hC (-(i + j))
    · change (circ fD * revMat G) i j = 1 ∨ (circ fD * revMat G) i j = -1
      rw [circ_mul_revMat_apply]; exact hD (-(i + j))
    · change -((circ fB * revMat G) i j) = 1 ∨ -((circ fB * revMat G) i j) = -1
      rw [circ_mul_revMat_apply]; exact neg_pm (hB (-(i + j)))
    · exact hA (j - i)
    · change ((circ fD)ᵀ * revMat G) i j = 1 ∨ ((circ fD)ᵀ * revMat G) i j = -1
      rw [circ_transpose fD, circ_mul_revMat_apply]; exact hD (-(-(i + j)))
    · change -(((circ fC)ᵀ * revMat G) i j) = 1 ∨ -(((circ fC)ᵀ * revMat G) i j) = -1
      rw [circ_transpose fC, circ_mul_revMat_apply]; exact neg_pm (hC (-(-(i + j))))
    · change -((circ fC * revMat G) i j) = 1 ∨ -((circ fC * revMat G) i j) = -1
      rw [circ_mul_revMat_apply]; exact neg_pm (hC (-(i + j)))
    · change -(((circ fD)ᵀ * revMat G) i j) = 1 ∨ -(((circ fD)ᵀ * revMat G) i j) = -1
      rw [circ_transpose fD, circ_mul_revMat_apply]; exact neg_pm (hD (-(-(i + j))))
    · exact hA (j - i)
    · change ((circ fB)ᵀ * revMat G) i j = 1 ∨ ((circ fB)ᵀ * revMat G) i j = -1
      rw [circ_transpose fB, circ_mul_revMat_apply]; exact hB (-(-(i + j)))
    · change -((circ fD * revMat G) i j) = 1 ∨ -((circ fD * revMat G) i j) = -1
      rw [circ_mul_revMat_apply]; exact neg_pm (hD (-(i + j)))
    · change ((circ fC)ᵀ * revMat G) i j = 1 ∨ ((circ fC)ᵀ * revMat G) i j = -1
      rw [circ_transpose fC, circ_mul_revMat_apply]; exact hC (-(-(i + j)))
    · change -(((circ fB)ᵀ * revMat G) i j) = 1 ∨ -(((circ fB)ᵀ * revMat G) i j) = -1
      rw [circ_transpose fB, circ_mul_revMat_apply]; exact neg_pm (hB (-(-(i + j))))
    · exact hA (j - i)
  · let A := circ fA
    let B := circ fB
    let C := circ fC
    let D := circ fD
    let R := revMat G
    let Q11 := Matrix.fromBlocks A (B * R) (-(B * R)) A
    let Q12 := Matrix.fromBlocks (C * R) (D * R) (Dᵀ * R) (-(Cᵀ * R))
    let Q21 := Matrix.fromBlocks (-(C * R)) (-(Dᵀ * R)) (-(D * R)) (Cᵀ * R)
    let Q22 := Matrix.fromBlocks A (Bᵀ * R) (-(Bᵀ * R)) A
    have hBT : Bᵀ = circ fB' := circ_transpose fB
    have hCT : Cᵀ = circ fC' := circ_transpose fC
    have hDT : Dᵀ = circ fD' := circ_transpose fD
    have hB'T : (circ fB')ᵀ = B := by rw [← hBT, Matrix.transpose_transpose]
    have hC'T : (circ fC')ᵀ = C := by rw [← hCT, Matrix.transpose_transpose]
    have hD'T : (circ fD')ᵀ = D := by rw [← hDT, Matrix.transpose_transpose]
    have hB'sq : circ fB' * (circ fB')ᵀ = B * Bᵀ := by rw [hB'T, circ_comm fB' fB, ← hBT]
    have hC'sq : circ fC' * (circ fC')ᵀ = C * Cᵀ := by rw [hC'T, circ_comm fC' fC, ← hCT]
    have hD'sq : circ fD' * (circ fD')ᵀ = D * Dᵀ := by rw [hD'T, circ_comm fD' fD, ← hDT]
    have hcard : (Fintype.card ((G ⊕ G) ⊕ (G ⊕ G)) : ℤ) = 4 * (Fintype.card G : ℤ) := by
      rw [Fintype.card_sum, Fintype.card_sum]
      omega
    have hQ11 : Q11 * Q11ᵀ + Q12 * Q12ᵀ =
        (4 * (Fintype.card G : ℤ)) • (1 : Matrix (G ⊕ G) (G ⊕ G) ℤ) := by
      dsimp only [Q11, Q12]
      rw [hCT, hDT, Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
      have ho12 : (A * (-(B * R))ᵀ + (B * R) * Aᵀ) +
          ((C * R) * (circ fD' * R)ᵀ + (D * R) * (-(circ fC' * R))ᵀ) = 0 := by
        rw [Matrix.transpose_neg, Matrix.mul_neg, Matrix.transpose_neg, Matrix.mul_neg,
          circ_mul_rev_transpose, circ_rev_mul_transpose, circ_rev_mul_rev_transpose,
          circ_rev_mul_rev_transpose, hD'T, hC'T, circ_comm fB fA, circ_comm fD fC]
        abel
      have ho21 : ((-(B * R)) * Aᵀ + A * (B * R)ᵀ) +
          ((circ fD' * R) * (C * R)ᵀ + (-(circ fC' * R)) * (D * R)ᵀ) = 0 := by
        rw [Matrix.neg_mul, Matrix.neg_mul,
          circ_rev_mul_transpose, circ_mul_rev_transpose,
          circ_rev_mul_rev_transpose, circ_rev_mul_rev_transpose,
          hCT, hDT, circ_comm fB fA, circ_comm fD' fC']
        abel
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ho12, ho21, ?_⟩
      · rw [circ_rev_mul_rev_transpose, circ_rev_mul_rev_transpose,
          circ_rev_mul_rev_transpose, ← add_assoc, horth]
      · rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          circ_rev_mul_rev_transpose, circ_rev_mul_rev_transpose,
          circ_rev_mul_rev_transpose, hD'sq, hC'sq]
        have hperm : (B * Bᵀ + A * Aᵀ) + (D * Dᵀ + C * Cᵀ) =
            A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ := by abel
        rw [hperm, horth]
    have hQ12 : Q11 * Q21ᵀ + Q12 * Q22ᵀ = 0 := by
      dsimp only [Q11, Q12, Q21, Q22]
      rw [hBT, hCT, hDT, Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        ← Matrix.fromBlocks_zero]
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.transpose_neg, Matrix.mul_neg, Matrix.transpose_neg, Matrix.mul_neg,
          circ_mul_rev_transpose, circ_rev_mul_rev_transpose, circ_rev_mul_transpose,
          circ_rev_mul_rev_transpose, hD'T, hB'T, circ_comm fC fA, circ_comm fD fB]
        abel
      · rw [Matrix.transpose_neg, Matrix.mul_neg, Matrix.transpose_neg, Matrix.mul_neg,
          circ_mul_rev_transpose, circ_rev_mul_rev_transpose, circ_rev_mul_rev_transpose,
          circ_rev_mul_transpose, hC'T, hB'T, circ_comm fD fA, circ_comm fC fB]
        abel
      · rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul,
          circ_rev_mul_rev_transpose, circ_mul_rev_transpose, circ_rev_mul_transpose,
          circ_rev_mul_rev_transpose, hB'T, hCT, circ_comm fD' fA, circ_comm fC' fB]
        abel
      · rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul,
          circ_rev_mul_rev_transpose, circ_mul_rev_transpose, circ_rev_mul_rev_transpose,
          circ_rev_mul_transpose, hB'T, hDT, circ_comm fC' fA, circ_comm fD' fB]
        abel
    have hQ21 : Q21 * Q11ᵀ + Q22 * Q12ᵀ = 0 := by
      have ht := congr_arg Matrix.transpose hQ12
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht
      exact ht
    have hQ22 : Q21 * Q21ᵀ + Q22 * Q22ᵀ =
        (4 * (Fintype.card G : ℤ)) • (1 : Matrix (G ⊕ G) (G ⊕ G) ℤ) := by
      dsimp only [Q21, Q22]
      rw [hBT, hCT, hDT, Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
      have ho34 : ((-(C * R)) * (-(D * R))ᵀ + (-(circ fD' * R)) * (circ fC' * R)ᵀ) +
          (A * (-(circ fB' * R))ᵀ + (circ fB' * R) * Aᵀ) = 0 := by
        rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg,
          circ_rev_mul_rev_transpose, circ_rev_mul_rev_transpose,
          circ_mul_rev_transpose, circ_rev_mul_transpose, hC'T, hDT,
          circ_comm fD' fC, circ_comm fB' fA]
        abel
      have ho43 : ((-(D * R)) * (-(C * R))ᵀ + (circ fC' * R) * (-(circ fD' * R))ᵀ) +
          ((-(circ fB' * R)) * Aᵀ + A * (circ fB' * R)ᵀ) = 0 := by
        rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul,
          circ_rev_mul_rev_transpose, circ_rev_mul_rev_transpose,
          circ_rev_mul_transpose, circ_mul_rev_transpose,
          hCT, hD'T, circ_comm fC' fD, circ_comm fB' fA]
        abel
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ho34, ho43, ?_⟩
      · rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          circ_rev_mul_rev_transpose, circ_rev_mul_rev_transpose,
          circ_rev_mul_rev_transpose, hD'sq, hB'sq]
        have hperm : (C * Cᵀ + D * Dᵀ) + (A * Aᵀ + B * Bᵀ) =
            A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ := by abel
        rw [hperm, horth]
      · rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          circ_rev_mul_rev_transpose, circ_rev_mul_rev_transpose,
          circ_rev_mul_rev_transpose, hC'sq, hB'sq]
        have hperm : (D * Dᵀ + C * Cᵀ) + (B * Bᵀ + A * Aᵀ) =
            A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ := by abel
        rw [hperm, horth]
    change Matrix.fromBlocks Q11 Q12 Q21 Q22 * (Matrix.fromBlocks Q11 Q12 Q21 Q22)ᵀ =
      (Fintype.card ((G ⊕ G) ⊕ (G ⊕ G)) : ℤ) •
        (1 : Matrix ((G ⊕ G) ⊕ (G ⊕ G)) ((G ⊕ G) ⊕ (G ⊕ G)) ℤ)
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hQ11, hQ12, hQ21, hQ22, hcard]
    have h1 : (1 : Matrix ((G ⊕ G) ⊕ (G ⊕ G)) ((G ⊕ G) ⊕ (G ⊕ G)) ℤ) =
        Matrix.fromBlocks 1 0 0 1 := Matrix.fromBlocks_one.symm
    rw [h1, Matrix.fromBlocks_smul, smul_zero]

/-!
## Fast `List Bool` Autocorrelation Checker for Kernel `decide`
-/

/-- Convert a boolean (`true` for `+1`, `false` for `-1`) to its `±1` integer sign. -/
def boolSign (b : Bool) : ℤ :=
  if b then 1 else -1

private theorem boolSign_pm (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b
  · right; rfl
  · left; rfl

private theorem boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> rfl

private theorem boolSign_mul (b1 b2 : Bool) :
    boolSign b1 * boolSign b2 = 2 * ((if b1 == b2 then 1 else 0 : ℕ) : ℤ) - 1 := by
  cases b1 <;> cases b2 <;> rfl

/-- Total element lookup on `List Bool` defaulting to `false`. -/
def listAt : List Bool → ℕ → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listAt xs k

/-- Count indices where corresponding booleans of `xs` and `ys` agree. -/
def countMatches : List Bool → List Bool → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => (if x == y then 1 else 0) + countMatches xs ys

/-- Recursively check `k` consecutive cyclic shifts by peeling one tail element at each step. -/
def checkShiftsAux (target : ℕ) (a b c d : List Bool) :
    ℕ → List Bool → List Bool → List Bool → List Bool → Bool
  | 0, _, _, _, _ => true
  | k + 1, aa, bb, cc, dd =>
    ((countMatches a aa + countMatches b bb +
      countMatches c cc + countMatches d dd) == target) &&
    checkShiftsAux target a b c d k aa.tail bb.tail cc.tail dd.tail

/-- Fast kernel-decidable predicate verifying that four `Bool` lists of length `m > 0` form a
valid Goethals–Seidel quadruple (`PAF_a(s) + PAF_b(s) + PAF_c(s) + PAF_d(s) = 0` for all
`1 ≤ s < m`). -/
def checkGSBool (m : ℕ) (a b c d : List Bool) : Bool :=
  decide (0 < m) &&
    ((a.length == m) &&
      ((b.length == m) &&
        ((c.length == m) &&
          ((d.length == m) &&
            checkShiftsAux (2 * m) a b c d (m - 1)
              (a ++ a).tail (b ++ b).tail (c ++ c).tail (d ++ d).tail))))

private theorem tail_eq_drop_one (l : List Bool) : l.tail = l.drop 1 := by
  cases l <;> rfl

private theorem tail_drop : ∀ (s : ℕ) (l : List Bool), (l.drop s).tail = l.drop (s + 1)
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | s + 1, _ :: xs => tail_drop s xs

private theorem checkShiftsAux_spec (target : ℕ) (a aa0 b bb0 c cc0 d dd0 : List Bool) :
    ∀ (k s : ℕ),
      checkShiftsAux target a b c d k
        (aa0.drop s) (bb0.drop s) (cc0.drop s) (dd0.drop s) = true →
      ∀ t : ℕ, t < k →
        countMatches a (aa0.drop (s + t)) + countMatches b (bb0.drop (s + t)) +
          countMatches c (cc0.drop (s + t)) + countMatches d (dd0.drop (s + t)) = target
  | 0, _, _, _, ht => by omega
  | k + 1, s, h, t, ht => by
    dsimp only [checkShiftsAux] at h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h0, hrec⟩
    rw [tail_drop, tail_drop, tail_drop, tail_drop] at hrec
    by_cases ht0 : t = 0
    · subst ht0
      rw [Nat.add_zero]
      exact h0
    · have hlt : t - 1 < k := by omega
      have hih := checkShiftsAux_spec target a aa0 b bb0 c cc0 d dd0 k (s + 1) hrec (t - 1) hlt
      have hadd : s + 1 + (t - 1) = s + t := by omega
      rw [hadd] at hih
      exact hih

private theorem countMatches_eq_sum_range :
    ∀ (xs ys : List Bool), xs.length ≤ ys.length →
      countMatches xs ys =
        ∑ k ∈ Finset.range xs.length,
          if listAt xs k == listAt ys k then 1 else 0
  | [], _, _ => rfl
  | _ :: xs, [], h => by
    dsimp only [List.length] at h
    omega
  | _ :: xs, _ :: ys, h => by
    dsimp only [List.length] at h
    have hle : xs.length ≤ ys.length := by omega
    dsimp only [countMatches, List.length]
    rw [Finset.sum_range_succ', countMatches_eq_sum_range xs ys hle]
    dsimp only [listAt]
    exact Nat.add_comm _ _

private theorem listAt_drop :
    ∀ (s : ℕ) (l : List Bool) (k : ℕ), listAt (l.drop s) k = listAt l (s + k)
  | 0, l, k => by
    rw [List.drop_zero, Nat.zero_add]
  | _ + 1, [], _ => rfl
  | s + 1, _ :: xs, k => by
    rw [Nat.succ_add]
    dsimp only [List.drop, listAt]
    exact listAt_drop s xs k

private theorem listAt_append :
    ∀ (xs ys : List Bool) (k : ℕ),
      listAt (xs ++ ys) k =
        if k < xs.length then listAt xs k else listAt ys (k - xs.length)
  | [], ys, k => by
    dsimp only [List.nil_append, List.length]
    rw [ite_eq_right (Nat.not_lt_zero k), Nat.sub_zero]
  | _ :: xs, _, 0 => by
    dsimp only [List.cons_append, listAt, List.length]
    rw [ite_eq_left (Nat.zero_lt_succ xs.length)]
  | _ :: xs, ys, k + 1 => by
    dsimp only [List.cons_append, listAt, List.length]
    rw [listAt_append xs ys k]
    by_cases hk : k < xs.length
    · rw [ite_eq_left hk, ite_eq_left (Nat.succ_lt_succ hk)]
    · have hk' : ¬ k + 1 < xs.length + 1 := by omega
      rw [ite_eq_right hk, ite_eq_right hk', Nat.succ_sub_succ_eq_sub]

private theorem listAt_double_drop {m : ℕ} {a : List Bool} (ha : a.length = m)
    {r k : ℕ} (hr : r < m) (hk : k < m) :
    listAt ((a ++ a).drop r) k = listAt a ((k + r) % m) := by
  rw [listAt_drop, listAt_append, ha]
  by_cases hlt : r + k < m
  · rw [ite_eq_left hlt]
    have hmod : (k + r) % m = r + k := by
      rw [Nat.add_comm k r, Nat.mod_eq_of_lt hlt]
    rw [hmod]
  · rw [ite_eq_right hlt]
    have hrem : k + r - m < m := by omega
    have hmod : (k + r) % m = r + k - m := by
      have hsplit : k + r = (k + r - m) + m := by omega
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt hrem]
      congr 1
      omega
    rw [hmod]

/-- Map a `List Bool` of length `m` to a `±1`-valued function on `ZMod m`. -/
def seqSign {m : ℕ} (a : List Bool) (x : ZMod m) : ℤ :=
  boolSign (listAt a x.val)

private theorem circ_seqSign_mul_transpose_apply {m : ℕ} [NeZero m]
    {a : List Bool} (ha : a.length = m) (x y : ZMod m) :
    (circ (seqSign (m := m) a) * (circ (seqSign (m := m) a))ᵀ) x y =
      if x = y then (m : ℤ)
      else 2 * ((countMatches a ((a ++ a).drop (y - x).val) : ℕ) : ℤ) - (m : ℤ) := by
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left (rfl : x = x), Matrix.mul_apply]
    dsimp only [circ, Matrix.transpose_apply, Matrix.of_apply]
    have h1 : (∑ z : ZMod m, seqSign a (z - x) * seqSign a (z - x)) =
        ∑ _ : ZMod m, (1 : ℤ) :=
      Finset.sum_congr rfl fun z _ => boolSign_sq (listAt a (z - x).val)
    rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card m, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hxy, Matrix.mul_apply]
    dsimp only [circ, Matrix.transpose_apply, Matrix.of_apply]
    let δ : ZMod m := y - x
    let r : ℕ := δ.val
    have hr_lt : r < m := ZMod.val_lt δ
    let e1 : ZMod m ≃ ZMod m :=
      { toFun := fun u => u + y
        invFun := fun z => z - y
        left_inv := fun u => add_sub_cancel_right u y
        right_inv := fun z => sub_add_cancel z y }
    rw [← e1.sum_comp (fun z => seqSign a (z - x) * seqSign a (z - y))]
    have hs1 : (∑ u : ZMod m, seqSign a (e1 u - x) * seqSign a (e1 u - y)) =
        ∑ u : ZMod m, seqSign a u * seqSign a (u + δ) :=
      Finset.sum_congr rfl fun u _ => by
        change seqSign a (u + y - x) * seqSign a (u + y - y) =
          seqSign a u * seqSign a (u + (y - x))
        have hux : u + y - x = u + (y - x) := by abel
        rw [hux, add_sub_cancel_right, mul_comm]
    rw [hs1]
    let e2 : Fin m ≃ ZMod m :=
      { toFun := fun k => (k.val : ZMod m)
        invFun := fun u => ⟨u.val, ZMod.val_lt u⟩
        left_inv := fun k => Fin.ext (by
          dsimp only
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])
        right_inv := fun u => ZMod.natCast_zmod_val u }
    rw [← e2.sum_comp (fun u => seqSign a u * seqSign a (u + δ))]
    have hs2 : (∑ k : Fin m, seqSign a (e2 k) * seqSign a (e2 k + δ)) =
        ∑ k : Fin m, boolSign (listAt a k.val) *
          boolSign (listAt a ((k.val + r) % m)) :=
      Finset.sum_congr rfl fun k _ => by
        change boolSign (listAt a ((k.val : ZMod m)).val) *
            boolSign (listAt a ((k.val : ZMod m) + δ).val) =
          boolSign (listAt a k.val) * boolSign (listAt a ((k.val + δ.val) % m))
        have hv1 : ((k.val : ZMod m)).val = k.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
        have hv2 : ((k.val : ZMod m) + δ).val = (k.val + δ.val) % m :=
          calc
            ((k.val : ZMod m) + δ).val
              = ((k.val : ZMod m) + (δ.val : ZMod m)).val := by
                rw [ZMod.natCast_zmod_val δ]
            _ = (((k.val + δ.val : ℕ) : ZMod m)).val := by rw [Nat.cast_add]
            _ = (k.val + δ.val) % m := by rw [ZMod.val_natCast]
        rw [hv1, hv2]
    rw [hs2, Fin.sum_univ_eq_sum_range
      (fun k => boolSign (listAt a k) * boolSign (listAt a ((k + r) % m)))]
    have hlen_le : a.length ≤ ((a ++ a).drop r).length := by
      rw [List.length_drop, List.length_append, ha]
      omega
    have hcm := countMatches_eq_sum_range a ((a ++ a).drop r) hlen_le
    rw [ha] at hcm
    have hs3 : (∑ k ∈ Finset.range m,
        boolSign (listAt a k) * boolSign (listAt a ((k + r) % m))) =
        (∑ k ∈ Finset.range m,
          (2 : ℤ) * ((if listAt a k == listAt ((a ++ a).drop r) k then 1 else 0 : ℕ) : ℤ)) -
        (∑ _ ∈ Finset.range m, (1 : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      rw [← listAt_double_drop ha hr_lt hk_lt, boolSign_mul]
    rw [hs3, ← Finset.mul_sum, ← Nat.cast_sum, ← hcm, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]

/-- Main bridge theorem for explicit sequences: if `checkGSBool m a b c d = true` (discharged in
Lean via `by decide`), then there exists an integer Hadamard matrix of order `4 * m`. -/
theorem exists_intHadamard_of_checkGSBool {m : ℕ} {a b c d : List Bool}
    (h : checkGSBool m a b c d = true) :
    ∃ M : Matrix (Fin (4 * m)) (Fin (4 * m)) ℤ, IsIntHadamard M := by
  dsimp only [checkGSBool] at h
  simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  rcases h with ⟨hm, ⟨ha, ⟨hb, ⟨hc, ⟨hd, hshifts⟩⟩⟩⟩⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [tail_eq_drop_one, tail_eq_drop_one, tail_eq_drop_one, tail_eq_drop_one] at hshifts
  have hall := checkShiftsAux_spec (2 * m)
    a (a ++ a) b (b ++ b) c (c ++ c) d (d ++ d) (m - 1) 1 hshifts
  have horth : circ (seqSign (m := m) a) * (circ (seqSign (m := m) a))ᵀ +
      circ (seqSign (m := m) b) * (circ (seqSign (m := m) b))ᵀ +
      circ (seqSign (m := m) c) * (circ (seqSign (m := m) c))ᵀ +
      circ (seqSign (m := m) d) * (circ (seqSign (m := m) d))ᵀ =
      (4 * (Fintype.card (ZMod m) : ℤ)) • (1 : Matrix (ZMod m) (ZMod m) ℤ) := by
    ext x y
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
      circ_seqSign_mul_transpose_apply ha x y,
      circ_seqSign_mul_transpose_apply hb x y,
      circ_seqSign_mul_transpose_apply hc x y,
      circ_seqSign_mul_transpose_apply hd x y,
      Matrix.smul_apply, smul_eq_mul, ZMod.card m]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left (rfl : x = x), ite_eq_left (rfl : x = x),
        ite_eq_left (rfl : x = x), ite_eq_left (rfl : x = x), Matrix.one_apply_eq]
      ring
    · rw [ite_eq_right hxy, ite_eq_right hxy, ite_eq_right hxy, ite_eq_right hxy,
        Matrix.one_apply_ne hxy]
      let r : ℕ := (y - x).val
      have hr_lt : r < m := ZMod.val_lt (y - x)
      have hr_ne : r ≠ 0 := fun hr0 => by
        have h0 : y - x = 0 := by
          rw [← ZMod.natCast_zmod_val (y - x)]
          change ((r : ℕ) : ZMod m) = 0
          rw [hr0, Nat.cast_zero]
        exact hxy (sub_eq_zero.mp h0).symm
      have hlt : r - 1 < m - 1 := by omega
      have hmatch := hall (r - 1) hlt
      have hadd : 1 + (r - 1) = r := by omega
      rw [hadd] at hmatch
      have hsum_int :
          ((countMatches a ((a ++ a).drop r) : ℤ) +
           (countMatches b ((b ++ b).drop r) : ℤ) +
           (countMatches c ((c ++ c).drop r) : ℤ) +
           (countMatches d ((d ++ d).drop r) : ℤ)) = 2 * (m : ℤ) := by
        have hcast : (((countMatches a ((a ++ a).drop r) +
            countMatches b ((b ++ b).drop r) +
            countMatches c ((c ++ c).drop r) +
            countMatches d ((d ++ d).drop r) : ℕ) : ℤ)) = ((2 * m : ℕ) : ℤ) :=
          congr_arg Nat.cast hmatch
        omega
      change (2 * (countMatches a ((a ++ a).drop r) : ℤ) - (m : ℤ)) +
          (2 * (countMatches b ((b ++ b).drop r) : ℤ) - (m : ℤ)) +
          (2 * (countMatches c ((c ++ c).drop r) : ℤ) - (m : ℤ)) +
          (2 * (countMatches d ((d ++ d).drop r) : ℤ) - (m : ℤ)) =
        4 * (m : ℤ) * 0
      omega
  have hgen : IsIntHadamardGen
      (gsMatrix (seqSign (m := m) a) (seqSign (m := m) b)
        (seqSign (m := m) c) (seqSign (m := m) d)) :=
    isIntHadamardGen_gsMatrix
      (fun x => boolSign_pm (listAt a x.val))
      (fun x => boolSign_pm (listAt b x.val))
      (fun x => boolSign_pm (listAt c x.val))
      (fun x => boolSign_pm (listAt d x.val)) horth
  have hcard : Fintype.card ((ZMod m ⊕ ZMod m) ⊕ (ZMod m ⊕ ZMod m)) = 4 * m := by
    rw [Fintype.card_sum, Fintype.card_sum, ZMod.card m]
    omega
  exact exists_intHadamard_of_gen hgen hcard

end Hadamard.Internal
