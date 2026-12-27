module

public import HadamardFirstCases668.Paley

@[expose] public section

/-!
# Miyamoto's `H(4q)` Hadamard Construction for Prime Powers `q ≡ 1 (mod 4)`

This module formalizes Masahiko Miyamoto's 1991 theorem (`exists_intHadamard_miyamoto`): for any
odd prime power `q = p ^ r ≡ 1 (mod 4)`, the existence of an integer Hadamard matrix `K` of order
`q - 1` implies the existence of an integer Hadamard matrix of order `4 * q`.

The construction partitions `F = GaloisField p r` directly into `{0}`, the quadratic residues
`SType = {x : F // quadraticChar F x = 1}`, and the quadratic nonresidues
`NType = {x : F // quadraticChar F x = -1}` (with `P = SType ⊕ NType` of cardinality `q - 1`),
requires neither primitive roots nor normalization of `K`, and expresses the entire `4q × 4q`
array via pure `Matrix.fromBlocks` algebra over `B4 ⊕ (W ⊕ W)`.
-/

namespace Hadamard.Internal

open scoped Matrix

section Helpers

private abbrev B2 := Unit ⊕ Unit
private abbrev B4 := B2 ⊕ B2

/-- Duplicate a matrix horizontally across `β ⊕ β`: `[X, X]`. -/
private def rowDup {α β : Type*} (X : Matrix α β ℤ) : Matrix α (β ⊕ β) ℤ :=
  Matrix.of fun i j => Sum.elim (X i) (X i) j

/-- Duplicate a matrix vertically across `β ⊕ β`: `[Y; Y]`. -/
private def colDup {α β : Type*} (Y : Matrix β α ℤ) : Matrix (β ⊕ β) α ℤ :=
  Matrix.of fun i j => Sum.elim (fun b => Y b j) (fun b => Y b j) i

private theorem rowDup_transpose {α β : Type*} (X : Matrix α β ℤ) :
    (rowDup X)ᵀ = colDup Xᵀ := by
  ext i j
  rcases i with b | b <;> rfl

private theorem colDup_transpose {α β : Type*} (Y : Matrix β α ℤ) :
    (colDup Y)ᵀ = rowDup Yᵀ := by
  ext i j
  rcases j with b | b <;> rfl

private theorem rowDup_mul_colDup {α β γ : Type*} [Fintype β]
    (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
    rowDup X * colDup Y = (2 : ℤ) • (X * Y) := by
  ext i k
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, rowDup, colDup, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem colDup_mul_rowDup {α β γ : Type*} [Fintype α]
    (Y : Matrix β α ℤ) (X : Matrix α γ ℤ) :
    colDup Y * rowDup X = Matrix.fromBlocks (Y * X) (Y * X) (Y * X) (Y * X) := by
  ext i k
  rcases i with b1 | b1 <;> rcases k with b2 | b2 <;>
    simp [Matrix.mul_apply, colDup, rowDup]

private theorem mul_rowDup {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℤ) (X : Matrix β γ ℤ) :
    A * rowDup X = rowDup (A * X) := by
  ext i k
  rcases k with c | c <;> simp [Matrix.mul_apply, rowDup]

private theorem rowDup_mul_core {α β : Type*} [Fintype β]
    (X : Matrix α β ℤ) (U V : Matrix β β ℤ) :
    rowDup X * (Matrix.fromBlocks (U + V) (U - V) (U - V) (U + V))ᵀ =
      rowDup ((2 : ℤ) • (X * Uᵀ)) := by
  ext i k
  rcases k with b | b
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      rowDup, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      rowDup, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring

/-- The `4 × 4` skew-type border matrix `S4` on `B4 = (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)`:
`[[1, 1, 1, 1], [-1, 1, 1, -1], [-1, -1, 1, 1], [-1, 1, -1, 1]]`. -/
private def miyaS4 : Matrix B4 B4 ℤ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks 1 1 (-1) 1)
    (Matrix.fromBlocks 1 1 1 (-1))
    (Matrix.fromBlocks (-1) (-1) (-1) 1)
    (Matrix.fromBlocks 1 1 (-1) 1)

/-- The `4 × 4` border coupling matrix `B4 = S4 - 2 • 1`:
`[[-1, 1, 1, 1], [-1, -1, 1, -1], [-1, -1, -1, 1], [-1, 1, -1, -1]]`. -/
private def miyaB4 : Matrix B4 B4 ℤ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (-1) 1 (-1) (-1))
    (Matrix.fromBlocks 1 1 1 (-1))
    (Matrix.fromBlocks (-1) (-1) (-1) 1)
    (Matrix.fromBlocks (-1) 1 (-1) (-1))

private theorem unit_mat_one_apply (u v : Unit) : (1 : Matrix Unit Unit ℤ) u v = 1 := by
  have huv : u = v := Subsingleton.elim u v
  subst huv
  rfl

private theorem miyaS4_pm (i j : B4) : miyaS4 i j = 1 ∨ miyaS4 i j = -1 := by
  rcases i with (u | u) | (u | u) <;> rcases j with (v | v) | (v | v)
  all_goals
    simp only [miyaS4, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply]
    rw [unit_mat_one_apply u v]
    decide

private theorem miyaB4_pm (i j : B4) : miyaB4 i j = 1 ∨ miyaB4 i j = -1 := by
  rcases i with (u | u) | (u | u) <;> rcases j with (v | v) | (v | v)
  all_goals
    simp only [miyaB4, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply]
    rw [unit_mat_one_apply u v]
    decide

private theorem miyaS4_mul_transpose :
    miyaS4 * miyaS4ᵀ = (4 : ℤ) • (1 : Matrix B4 B4 ℤ) := by
  dsimp only [miyaS4]
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_one,
    Matrix.mul_neg, neg_neg]
  ext i j
  rcases i with (u | u) | (u | u) <;> rcases j with (v | v) | (v | v)
  all_goals
    cases u
    cases v
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    decide

private theorem miyaB4_mul_transpose :
    miyaB4 * miyaB4ᵀ = (4 : ℤ) • (1 : Matrix B4 B4 ℤ) := by
  dsimp only [miyaB4]
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.mul_one,
    Matrix.mul_neg, neg_neg]
  ext i j
  rcases i with (u | u) | (u | u) <;> rcases j with (v | v) | (v | v)
  all_goals
    cases u
    cases v
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    decide

private theorem miyaS4_mul_miyaB4_transpose_add :
    miyaS4 * miyaB4ᵀ + (2 : ℤ) • miyaB4 = 0 := by
  dsimp only [miyaS4, miyaB4]
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.fromBlocks_smul,
    Matrix.mul_one, Matrix.mul_neg, neg_neg]
  ext i j
  rcases i with (u | u) | (u | u) <;> rcases j with (v | v) | (v | v)
  all_goals
    cases u
    cases v
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
    decide

end Helpers

/-- Miyamoto (1991) theorem: if `p ^ r ≡ 1 (mod 4)` is an odd prime power and there exists an
integer Hadamard matrix of order `p ^ r - 1`, then there exists an integer Hadamard matrix of
order `4 * p ^ r`. -/
theorem exists_intHadamard_miyamoto (p r : ℕ) (hp : Nat.Prime p) (hr : r ≠ 0)
    (hp2 : p ≠ 2) (hq : p ^ r % 4 = 1)
    (hK : ∃ K0 : Matrix (Fin (p ^ r - 1)) (Fin (p ^ r - 1)) ℤ, IsIntHadamard K0) :
    ∃ M : Matrix (Fin (4 * p ^ r)) (Fin (4 * p ^ r)) ℤ, IsIntHadamard M := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let F := GaloisField p r
  let : Fintype F := Fintype.ofFinite F
  let : DecidableEq F := Classical.decEq F
  let q : ℕ := p ^ r
  have hcardF : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r hr
  have hchar : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    exact hp2
  have hmod : Fintype.card F % 4 = 1 := by
    rw [hcardF]
    exact hq
  -- Partition `F` into `{0}`, quadratic residues `SType`, and nonresidues `NType`.
  let SType := {x : F // quadraticChar F x = 1}
  let NType := {x : F // quadraticChar F x = -1}
  have hcard_sum : Fintype.card SType + Fintype.card NType + 1 = q := by
    have hfin : (Finset.univ : Finset F) =
        (Finset.univ.filter fun x : F => quadraticChar F x = 1) ∪
        (Finset.univ.filter fun x : F => quadraticChar F x = -1) ∪ {0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton, true_and, true_iff]
      by_cases hx : x = 0
      · right; exact hx
      · left; exact quadraticChar_dichotomy hx
    have hdisj1 : Disjoint
        (Finset.univ.filter fun x : F => quadraticChar F x = 1)
        (Finset.univ.filter fun x : F => quadraticChar F x = -1) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      linarith
    have hdisj2 : Disjoint
        ((Finset.univ.filter fun x : F => quadraticChar F x = 1) ∪
         (Finset.univ.filter fun x : F => quadraticChar F x = -1)) ({0} : Finset F) := by
      rw [Finset.disjoint_singleton_right]
      simp
    have hcard := congrArg Finset.card hfin
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_singleton, Finset.card_univ, hcardF] at hcard
    dsimp only [SType, NType]
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact hcard.symm
  have hsum_split : ∀ f : F → ℤ,
      ∑ x : F, f x = f 0 + (∑ x : SType, f x.1) + (∑ x : NType, f x.1) := by
    intro f
    have h1 : ∑ x : F, f x = f 0 + ∑ x ∈ Finset.univ.erase (0 : F), f x := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    rw [h1, add_assoc]
    congr 1
    have hpart : Finset.univ.erase (0 : F) =
        (Finset.univ.filter fun x : F => quadraticChar F x = 1) ∪
        (Finset.univ.filter fun x : F => quadraticChar F x = -1) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      constructor
      · intro hx; exact quadraticChar_dichotomy hx
      · rintro (h | h) hx
        · simp [hx] at h
        · simp [hx] at h
    have hdisj : Disjoint
        (Finset.univ.filter fun x : F => quadraticChar F x = 1)
        (Finset.univ.filter fun x : F => quadraticChar F x = -1) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      linarith
    have hsumS : (∑ x ∈ Finset.univ.filter (fun x : F => quadraticChar F x = 1), f x) =
        ∑ x : SType, f x.1 := by
      dsimp only [SType]
      apply Finset.sum_subtype
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsumN : (∑ x ∈ Finset.univ.filter (fun x : F => quadraticChar F x = -1), f x) =
        ∑ x : NType, f x.1 := by
      dsimp only [NType]
      apply Finset.sum_subtype
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpart, Finset.sum_union hdisj, hsumS, hsumN]
  have hcard_eq : Fintype.card SType = Fintype.card NType := by
    have h0 := quadraticChar_sum_zero hchar
    rw [hsum_split (fun x => quadraticChar F x), quadraticChar_zero, zero_add] at h0
    have hS : ∑ x : SType, quadraticChar F x.1 = (Fintype.card SType : ℤ) := by
      have h1 : (∑ x : SType, quadraticChar F x.1) = ∑ _ : SType, (1 : ℤ) :=
        Finset.sum_congr rfl fun x _ => x.2
      rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hN : ∑ x : NType, quadraticChar F x.1 = -(Fintype.card NType : ℤ) := by
      have h1 : (∑ x : NType, quadraticChar F x.1) = ∑ _ : NType, (-1 : ℤ) :=
        Finset.sum_congr rfl fun x _ => x.2
      rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg_one]
    rw [hS, hN] at h0
    omega
  -- Jacobsthal restriction blocks `C1`, `C2`, `C4` directly on `SType` and `NType`.
  let Q : Matrix F F ℤ := jacobsthal
  have hQ_symm : ∀ x y : F, Q y x = Q x y := fun x y => by
    have ht := congr_fun (congr_fun (jacobsthal_transpose_mod_one hmod) x) y
    simpa [Matrix.transpose_apply] using ht
  have hQ_zero : ∀ x : F, Q x 0 = quadraticChar F x := fun x => by
    dsimp only [Q, jacobsthal, Matrix.of_apply]
    rw [zero_sub]
    have hneg : -x = (-1 : F) * x := by ring
    rw [hneg, map_mul, quadraticChar_neg_one_of_mod_one hmod, one_mul]
  let C1 : Matrix SType SType ℤ := Matrix.of fun i j => -Q i.1 j.1
  let C2 : Matrix SType NType ℤ := Matrix.of fun i j => -Q i.1 j.1
  let C4 : Matrix NType NType ℤ := Matrix.of fun i j => Q i.1 j.1
  have hC1_t : C1ᵀ = C1 := by
    ext i j; simp [Matrix.transpose_apply, C1, hQ_symm]
  have hC4_t : C4ᵀ = C4 := by
    ext i j; simp [Matrix.transpose_apply, C4, hQ_symm]
  have hC1_diag : ∀ i : SType, C1 i i = 0 := fun i => by
    simp [C1, Q, jacobsthal_diag]
  have hC4_diag : ∀ i : NType, C4 i i = 0 := fun i => by
    simp [C4, Q, jacobsthal_diag]
  have hC1_off : ∀ {i j : SType}, i ≠ j → C1 i j = 1 ∨ C1 i j = -1 := by
    intro i j hij
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    rcases jacobsthal_off_diag hne with h | h
    · right; dsimp only [C1, Matrix.of_apply, Q]; rw [h]
    · left; dsimp only [C1, Matrix.of_apply, Q]; rw [h]; norm_num
  have hC4_off : ∀ {i j : NType}, i ≠ j → C4 i j = 1 ∨ C4 i j = -1 := by
    intro i j hij
    exact jacobsthal_off_diag (fun h => hij (Subtype.ext h))
  have hC2_pm : ∀ (i : SType) (j : NType), C2 i j = 1 ∨ C2 i j = -1 := by
    intro i j
    have hne : i.1 ≠ j.1 := by
      intro h
      have h1 := i.2
      have h2 := j.2
      rw [h] at h1
      linarith
    rcases jacobsthal_off_diag hne with h | h
    · right; dsimp only [C2, Matrix.of_apply, Q]; rw [h]
    · left; dsimp only [C2, Matrix.of_apply, Q]; rw [h]; norm_num
  have hC1_C2_row : ∀ i : SType,
      (∑ j : SType, C1 i j = 1) ∧ (∑ j : NType, C2 i j = 0) := by
    intro i
    have hrow := jacobsthal_row_sum hchar i.1
    rw [hsum_split (fun y => Q i.1 y), hQ_zero, i.2] at hrow
    have hne0 : (0 : F) ≠ i.1 := by
      intro h
      have hi := i.2
      rw [← h, quadraticChar_zero] at hi
      norm_num at hi
    have hmul := jacobsthal_mul_transpose_apply hchar 0 i.1
    simp only [hne0, ↓reduceIte, zero_sub, Matrix.mul_apply, Matrix.transpose_apply] at hmul
    rw [hsum_split (fun y => Q 0 y * Q i.1 y)] at hmul
    simp only [Q, jacobsthal, Matrix.of_apply, sub_zero, quadraticChar_zero,
      zero_mul, zero_add] at hmul
    have hS1 : ∑ j : SType, quadraticChar F j.1 * quadraticChar F (j.1 - i.1) =
        ∑ j : SType, Q i.1 j.1 :=
      Finset.sum_congr rfl fun j _ => by simp [j.2, Q, jacobsthal]
    have hN1 : ∑ j : NType, quadraticChar F j.1 * quadraticChar F (j.1 - i.1) =
        -(∑ j : NType, Q i.1 j.1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp [j.2, Q, jacobsthal]
    rw [hS1, hN1] at hmul
    simp only [C1, C2, Matrix.of_apply, Finset.sum_neg_distrib]
    constructor <;> linarith
  have hC2t_C4_row : ∀ i : NType,
      (∑ j : SType, C2 j i = 0) ∧ (∑ j : NType, C4 i j = 1) := by
    intro i
    have hrow := jacobsthal_row_sum hchar i.1
    rw [hsum_split (fun y => Q i.1 y), hQ_zero, i.2] at hrow
    have hne0 : (0 : F) ≠ i.1 := by
      intro h
      have hi := i.2
      rw [← h, quadraticChar_zero] at hi
      norm_num at hi
    have hmul := jacobsthal_mul_transpose_apply hchar 0 i.1
    simp only [hne0, ↓reduceIte, zero_sub, Matrix.mul_apply, Matrix.transpose_apply] at hmul
    rw [hsum_split (fun y => Q 0 y * Q i.1 y)] at hmul
    simp only [Q, jacobsthal, Matrix.of_apply, sub_zero, quadraticChar_zero,
      zero_mul, zero_add] at hmul
    have hS1 : ∑ j : SType, quadraticChar F j.1 * quadraticChar F (j.1 - i.1) =
        ∑ j : SType, Q i.1 j.1 :=
      Finset.sum_congr rfl fun j _ => by simp [j.2, Q, jacobsthal]
    have hN1 : ∑ j : NType, quadraticChar F j.1 * quadraticChar F (j.1 - i.1) =
        -(∑ j : NType, Q i.1 j.1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp [j.2, Q, jacobsthal]
    rw [hS1, hN1] at hmul
    have hC2eq : ∑ j : SType, C2 j i = -(∑ j : SType, Q i.1 j.1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp [C2, hQ_symm]
    rw [hC2eq]
    simp only [C4, Matrix.of_apply]
    constructor <;> linarith
  have hC12_sq : C1 * C1ᵀ + C2 * C2ᵀ + (2 : ℤ) • onesMat SType SType =
      (q : ℤ) • (1 : Matrix SType SType ℤ) := by
    ext i j
    have hmul := jacobsthal_mul_transpose_apply hchar i.1 j.1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcardF] at hmul
    rw [hsum_split (fun z => Q i.1 z * Q j.1 z), hQ_zero, hQ_zero, i.2, j.2, one_mul] at hmul
    have hij_iff : i.1 = j.1 ↔ i = j := ⟨Subtype.ext, fun h => by rw [h]⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, onesMat, C1, C2,
      Matrix.of_apply, neg_mul_neg, hij_iff] at hmul ⊢
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one] at hmul ⊢; linarith
    · simp only [hij, ↓reduceIte, mul_zero] at hmul ⊢; linarith
  have hC24_sq : C2ᵀ * C2 + C4 * C4ᵀ + (2 : ℤ) • onesMat NType NType =
      (q : ℤ) • (1 : Matrix NType NType ℤ) := by
    ext i j
    have hmul := jacobsthal_mul_transpose_apply hchar i.1 j.1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcardF] at hmul
    rw [hsum_split (fun z => Q i.1 z * Q j.1 z), hQ_zero, hQ_zero, i.2, j.2,
      neg_mul_neg, one_mul] at hmul
    have hij_iff : i.1 = j.1 ↔ i = j := ⟨Subtype.ext, fun h => by rw [h]⟩
    have hC2t : ∑ k : SType, C2 k i * C2 k j = ∑ k : SType, Q i.1 k.1 * Q j.1 k.1 :=
      Finset.sum_congr rfl fun k _ => by simp [C2, hQ_symm]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, onesMat, C4,
      Matrix.of_apply, hij_iff] at hmul ⊢
    rw [hC2t]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one] at hmul ⊢; linarith
    · simp only [hij, ↓reduceIte, mul_zero] at hmul ⊢; linarith
  have hC124 : C1 * C2 = C2 * C4 := by
    ext i j
    have hne : i.1 ≠ j.1 := by
      intro h; have h1 := i.2; have h2 := j.2; rw [h] at h1; linarith
    have hmul := jacobsthal_mul_transpose_apply hchar i.1 j.1
    simp only [hne, ↓reduceIte, zero_sub, Matrix.mul_apply, Matrix.transpose_apply] at hmul
    rw [hsum_split (fun z => Q i.1 z * Q j.1 z), hQ_zero, hQ_zero, i.2, j.2, one_mul] at hmul
    have hLHS : (C1 * C2) i j = ∑ k : SType, Q i.1 k.1 * Q j.1 k.1 := by
      simp only [Matrix.mul_apply, C1, C2, Matrix.of_apply, neg_mul_neg]
      exact Finset.sum_congr rfl fun k _ => congrArg (fun t => Q i.1 k.1 * t) (hQ_symm j.1 k.1)
    have hRHS : (C2 * C4) i j = -(∑ k : NType, Q i.1 k.1 * Q j.1 k.1) := by
      simp only [Matrix.mul_apply, C2, C4, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib]
      exact congrArg Neg.neg
        (Finset.sum_congr rfl fun k _ => congrArg (fun t => Q i.1 k.1 * t) (hQ_symm j.1 k.1))
    rw [hLHS, hRHS]
    linarith
  -- Assemble `U` and `V` on `W = P ⊕ P`, where `P = SType ⊕ NType` has cardinality `q - 1`.
  let P := SType ⊕ NType
  let : DecidableEq P := inferInstance
  let W := P ⊕ P
  let : DecidableEq W := inferInstance
  let : DecidableEq (W ⊕ W) := inferInstance
  let : DecidableEq (B4 ⊕ (W ⊕ W)) := inferInstance
  have hcardP : Fintype.card P = q - 1 := by
    dsimp only [P]
    rw [Fintype.card_sum]
    omega
  rcases hK with ⟨K0, hK0⟩
  let eP : P ≃ Fin (q - 1) := Fintype.equivFinOfCardEq hcardP
  let K : Matrix P P ℤ := Matrix.submatrix K0 eP eP
  have hK_gen : IsIntHadamardGen K :=
    ((isIntHadamard_iff_gen K0).mp hK0).submatrix_equiv eP
  have hK_mul : K * Kᵀ = ((q : ℤ) - 1) • (1 : Matrix P P ℤ) := by
    have h := hK_gen.2
    rw [hcardP] at h
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    rwa [hq1] at h
  have hK_tmul : Kᵀ * K = ((q : ℤ) - 1) • (1 : Matrix P P ℤ) := by
    have h := hK_gen.transpose_mul_self
    rw [hcardP] at h
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    rwa [hq1] at h
  let U0 : Matrix P P ℤ := Matrix.fromBlocks C1 C2 (-C2ᵀ) C4
  let U : Matrix W W ℤ := Matrix.fromBlocks U0 0 0 U0
  let V : Matrix W W ℤ := Matrix.fromBlocks 1 K (-Kᵀ) 1
  let L0 : Matrix B2 P ℤ :=
    Matrix.fromBlocks (onesMat Unit SType) 0 0 (onesMat Unit NType)
  let L : Matrix B4 W ℤ := Matrix.fromBlocks L0 0 0 L0
  have hL0_t_L0 : L0ᵀ * L0 =
      Matrix.fromBlocks (onesMat SType SType) 0 0 (onesMat NType NType) := by
    dsimp only [L0]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j; simp [Matrix.mul_apply, onesMat]
    · simp
    · simp
    · ext i j; simp [Matrix.mul_apply, onesMat]
  have hL0_L0t : (2 : ℤ) • (L0 * L0ᵀ) = ((q : ℤ) - 1) • (1 : Matrix B2 B2 ℤ) := by
    dsimp only [L0]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_smul, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    have h2S : 2 * (Fintype.card SType : ℤ) = (q : ℤ) - 1 := by omega
    have h2N : 2 * (Fintype.card NType : ℤ) = (q : ℤ) - 1 := by omega
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext u v
      have huv := Subsingleton.elim u v; subst huv
      simp [Matrix.mul_apply, onesMat, h2S]
    · simp
    · simp
    · ext u v
      have huv := Subsingleton.elim u v; subst huv
      simp [Matrix.mul_apply, onesMat, h2N]
  have hL_Lt : (2 : ℤ) • (L * Lᵀ) = ((q : ℤ) - 1) • (1 : Matrix B4 B4 ℤ) := by
    dsimp only [L]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_smul, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    simp [hL0_L0t]
  have hL0_U0t : L0 * U0ᵀ = L0 := by
    dsimp only [L0, U0]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_transpose,
      hC1_t, hC4_t, Matrix.fromBlocks_multiply]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext u i
      simp only [Matrix.add_apply, Matrix.zero_mul, Matrix.zero_apply, add_zero,
        Matrix.mul_apply, onesMat, Matrix.of_apply, one_mul]
      rw [show (∑ k : SType, C1 k i) = ∑ k : SType, C1 i k from
        Finset.sum_congr rfl fun k _ => congr_fun (congr_fun hC1_t i) k]
      exact (hC1_C2_row i).1
    · ext u j
      simp only [Matrix.add_apply, Matrix.zero_mul, Matrix.zero_apply, add_zero,
        Matrix.mul_apply, Matrix.neg_apply, onesMat, Matrix.of_apply, one_mul,
        Finset.sum_neg_distrib, neg_eq_zero]
      exact (hC2t_C4_row j).1
    · ext u i
      simp only [Matrix.add_apply, Matrix.zero_mul, Matrix.zero_apply, zero_add,
        Matrix.mul_apply, Matrix.transpose_apply, onesMat, Matrix.of_apply, one_mul]
      exact (hC1_C2_row i).2
    · ext u j
      simp only [Matrix.add_apply, Matrix.zero_mul, Matrix.zero_apply, zero_add,
        Matrix.mul_apply, onesMat, Matrix.of_apply, one_mul]
      rw [show (∑ k : NType, C4 k j) = ∑ k : NType, C4 j k from
        Finset.sum_congr rfl fun k _ => congr_fun (congr_fun hC4_t j) k]
      exact (hC2t_C4_row j).2
  have hL_Ut : L * Uᵀ = L := by
    dsimp only [L, U]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
    simp [hL0_U0t]
  have hU0_sq : U0 * U0ᵀ + (2 : ℤ) • (L0ᵀ * L0) = (q : ℤ) • (1 : Matrix P P ℤ) := by
    dsimp only [U0]
    rw [hL0_t_L0, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
      Matrix.transpose_transpose, hC1_t, hC4_t, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_smul, smul_zero, smul_zero, Matrix.fromBlocks_add,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]
    have ho12 : C1 * (-C2) + C2 * C4 = 0 := by
      rw [Matrix.mul_neg, hC124, neg_add_cancel]
    have ho21 : (-C2ᵀ) * C1 + C4 * C2ᵀ = 0 := by
      have ht := congrArg Matrix.transpose ho12
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg,
        Matrix.transpose_mul, hC1_t, hC4_t, Matrix.transpose_zero] at ht
      exact ht
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [show C1 * C1 = C1 * C1ᵀ from congrArg (C1 * ·) hC1_t.symm]
      exact hC12_sq
    · rw [ho12, add_zero]
    · rw [ho21, add_zero]
    · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        show C4 * C4 = C4 * C4ᵀ from congrArg (C4 * ·) hC4_t.symm]
      exact hC24_sq
  have hU_sq : U * Uᵀ + (2 : ℤ) • (Lᵀ * L) = (q : ℤ) • (1 : Matrix W W ℤ) := by
    have hUU : U * Uᵀ = Matrix.fromBlocks (U0 * U0ᵀ) 0 0 (U0 * U0ᵀ) := by
      dsimp only [U]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.zero_mul, add_zero]
      · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
      · rw [Matrix.zero_mul, Matrix.mul_zero, add_zero]
      · rw [Matrix.zero_mul, zero_add]
    have hLL : Lᵀ * L = Matrix.fromBlocks (L0ᵀ * L0) 0 0 (L0ᵀ * L0) := by
      dsimp only [L]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.zero_mul, add_zero]
      · rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]
      · rw [Matrix.zero_mul, Matrix.mul_zero, add_zero]
      · rw [Matrix.zero_mul, zero_add]
    have hrhs : (q : ℤ) • (1 : Matrix W W ℤ) =
        Matrix.fromBlocks ((q : ℤ) • (1 : Matrix P P ℤ)) 0 0 ((q : ℤ) • (1 : Matrix P P ℤ)) := by
      dsimp only [W]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    rw [hUU, hLL, Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_add, add_zero, hrhs, hU0_sq]
  have hV_sq : V * Vᵀ = (q : ℤ) • (1 : Matrix W W ℤ) := by
    have hrhs : (q : ℤ) • (1 : Matrix W W ℤ) =
        Matrix.fromBlocks ((q : ℤ) • (1 : Matrix P P ℤ)) 0 0 ((q : ℤ) • (1 : Matrix P P ℤ)) := by
      dsimp only [W]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    dsimp only [V]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg,
      Matrix.transpose_transpose, Matrix.fromBlocks_multiply, hrhs]
    have h1q : (1 : Matrix P P ℤ) + ((q : ℤ) - 1) • (1 : Matrix P P ℤ) =
        (q : ℤ) • (1 : Matrix P P ℤ) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_one, hK_mul, h1q]
    · rw [Matrix.one_mul, Matrix.mul_one, neg_add_cancel]
    · rw [Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, neg_add_cancel]
    · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_one, hK_tmul, add_comm, h1q]
  -- Entrywise `±1` property for `U + V` and `U - V`.
  have neg_pm : ∀ {z : ℤ}, (z = 1 ∨ z = -1) → (-z = 1 ∨ -z = -1) := by
    intro z hz
    rcases hz with h | h
    · right; rw [h]
    · left; rw [h]; ring
  have hUV_pm : ∀ (s : ℤ), (s = 1 ∨ s = -1) →
      ∀ x y : W, (U + s • V) x y = 1 ∨ (U + s • V) x y = -1 := by
    intro s hs x y
    have hmul_pm : ∀ {z : ℤ}, (z = 1 ∨ z = -1) → s * z = 1 ∨ s * z = -1 := by
      intro z hz
      rcases hs with hs1 | hs1
      · rcases hz with hz1 | hz1
        · left; rw [hs1, hz1, mul_one]
        · right; rw [hs1, hz1, one_mul]
      · rcases hz with hz1 | hz1
        · right; rw [hs1, hz1, mul_one]
        · left; rw [hs1, hz1]; ring
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rcases x with (i | i) | (i | i) <;> rcases y with (j | j) | (j | j)
    · change C1 i j + s * (1 : Matrix P P ℤ) (Sum.inl i) (Sum.inl j) = 1 ∨
        C1 i j + s * (1 : Matrix P P ℤ) (Sum.inl i) (Sum.inl j) = -1
      by_cases hij : i = j
      · subst hij; rw [hC1_diag, Matrix.one_apply_eq, zero_add, mul_one]; exact hs
      · have hne : (Sum.inl i : P) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
        rw [Matrix.one_apply_ne hne, mul_zero, add_zero]; exact hC1_off hij
    · change C2 i j + s * (1 : Matrix P P ℤ) (Sum.inl i) (Sum.inr j) = 1 ∨
        C2 i j + s * (1 : Matrix P P ℤ) (Sum.inl i) (Sum.inr j) = -1
      rw [Matrix.one_apply_ne Sum.inl_ne_inr, mul_zero, add_zero]
      exact hC2_pm i j
    · change 0 + s * K (Sum.inl i) (Sum.inl j) = 1 ∨
        0 + s * K (Sum.inl i) (Sum.inl j) = -1
      rw [zero_add]; exact hmul_pm (hK_gen.1 _ _)
    · change 0 + s * K (Sum.inl i) (Sum.inr j) = 1 ∨
        0 + s * K (Sum.inl i) (Sum.inr j) = -1
      rw [zero_add]; exact hmul_pm (hK_gen.1 _ _)
    · change -(C2 j i) + s * (1 : Matrix P P ℤ) (Sum.inr i) (Sum.inl j) = 1 ∨
        -(C2 j i) + s * (1 : Matrix P P ℤ) (Sum.inr i) (Sum.inl j) = -1
      rw [Matrix.one_apply_ne Sum.inr_ne_inl, mul_zero, add_zero]
      exact neg_pm (hC2_pm j i)
    · change C4 i j + s * (1 : Matrix P P ℤ) (Sum.inr i) (Sum.inr j) = 1 ∨
        C4 i j + s * (1 : Matrix P P ℤ) (Sum.inr i) (Sum.inr j) = -1
      by_cases hij : i = j
      · subst hij; rw [hC4_diag, Matrix.one_apply_eq, zero_add, mul_one]; exact hs
      · have hne : (Sum.inr i : P) ≠ Sum.inr j := fun h => hij (Sum.inr.inj h)
        rw [Matrix.one_apply_ne hne, mul_zero, add_zero]; exact hC4_off hij
    · change 0 + s * K (Sum.inr i) (Sum.inl j) = 1 ∨
        0 + s * K (Sum.inr i) (Sum.inl j) = -1
      rw [zero_add]; exact hmul_pm (hK_gen.1 _ _)
    · change 0 + s * K (Sum.inr i) (Sum.inr j) = 1 ∨
        0 + s * K (Sum.inr i) (Sum.inr j) = -1
      rw [zero_add]; exact hmul_pm (hK_gen.1 _ _)
    · change 0 + s * (-(K (Sum.inl j) (Sum.inl i))) = 1 ∨
        0 + s * (-(K (Sum.inl j) (Sum.inl i))) = -1
      rw [zero_add]; exact hmul_pm (neg_pm (hK_gen.1 _ _))
    · change 0 + s * (-(K (Sum.inr j) (Sum.inl i))) = 1 ∨
        0 + s * (-(K (Sum.inr j) (Sum.inl i))) = -1
      rw [zero_add]; exact hmul_pm (neg_pm (hK_gen.1 _ _))
    · change C1 i j + s * (1 : Matrix P P ℤ) (Sum.inl i) (Sum.inl j) = 1 ∨
        C1 i j + s * (1 : Matrix P P ℤ) (Sum.inl i) (Sum.inl j) = -1
      by_cases hij : i = j
      · subst hij; rw [hC1_diag, Matrix.one_apply_eq, zero_add, mul_one]; exact hs
      · have hne : (Sum.inl i : P) ≠ Sum.inl j := fun h => hij (Sum.inl.inj h)
        rw [Matrix.one_apply_ne hne, mul_zero, add_zero]; exact hC1_off hij
    · change C2 i j + s * (1 : Matrix P P ℤ) (Sum.inl i) (Sum.inr j) = 1 ∨
        C2 i j + s * (1 : Matrix P P ℤ) (Sum.inl i) (Sum.inr j) = -1
      rw [Matrix.one_apply_ne Sum.inl_ne_inr, mul_zero, add_zero]
      exact hC2_pm i j
    · change 0 + s * (-(K (Sum.inl j) (Sum.inr i))) = 1 ∨
        0 + s * (-(K (Sum.inl j) (Sum.inr i))) = -1
      rw [zero_add]; exact hmul_pm (neg_pm (hK_gen.1 _ _))
    · change 0 + s * (-(K (Sum.inr j) (Sum.inr i))) = 1 ∨
        0 + s * (-(K (Sum.inr j) (Sum.inr i))) = -1
      rw [zero_add]; exact hmul_pm (neg_pm (hK_gen.1 _ _))
    · change -(C2 j i) + s * (1 : Matrix P P ℤ) (Sum.inr i) (Sum.inl j) = 1 ∨
        -(C2 j i) + s * (1 : Matrix P P ℤ) (Sum.inr i) (Sum.inl j) = -1
      rw [Matrix.one_apply_ne Sum.inr_ne_inl, mul_zero, add_zero]
      exact neg_pm (hC2_pm j i)
    · change C4 i j + s * (1 : Matrix P P ℤ) (Sum.inr i) (Sum.inr j) = 1 ∨
        C4 i j + s * (1 : Matrix P P ℤ) (Sum.inr i) (Sum.inr j) = -1
      by_cases hij : i = j
      · subst hij; rw [hC4_diag, Matrix.one_apply_eq, zero_add, mul_one]; exact hs
      · have hne : (Sum.inr i : P) ≠ Sum.inr j := fun h => hij (Sum.inr.inj h)
        rw [Matrix.one_apply_ne hne, mul_zero, add_zero]; exact hC4_off hij
  -- Assemble the full `4q × 4q` matrix `H` on `B4 ⊕ (W ⊕ W)`.
  let E : Matrix B4 W ℤ := miyaB4 * L
  let E' : Matrix W B4 ℤ := Lᵀ * miyaB4
  let Core : Matrix (W ⊕ W) (W ⊕ W) ℤ := Matrix.fromBlocks (U + V) (U - V) (U - V) (U + V)
  let H : Matrix (B4 ⊕ (W ⊕ W)) (B4 ⊕ (W ⊕ W)) ℤ :=
    Matrix.fromBlocks miyaS4 (rowDup E) (colDup E') Core
  let projW : W → B4 := fun w =>
    match w with
    | Sum.inl (Sum.inl _) => Sum.inl (Sum.inl ())
    | Sum.inl (Sum.inr _) => Sum.inl (Sum.inr ())
    | Sum.inr (Sum.inl _) => Sum.inr (Sum.inl ())
    | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr ())
  have hL_apply : ∀ (b : B4) (w : W), L b w = if b = projW w then 1 else 0 := by
    intro b w
    rcases b with (u | u) | (u | u) <;> rcases w with (x | x) | (x | x) <;> cases u <;> rfl
  have hE_pm : ∀ (i : B4) (w : W), E i w = 1 ∨ E i w = -1 := by
    intro i w
    have hEval : E i w = miyaB4 i (projW w) := by
      change (miyaB4 * L) i w = miyaB4 i (projW w)
      have hsum : (∑ j : B4, miyaB4 i j * L j w) =
          ∑ j : B4, if j = projW w then miyaB4 i j else 0 :=
        Finset.sum_congr rfl fun j _ => by
          rw [hL_apply j w]
          by_cases hj : j = projW w
          · simp only [hj, ↓reduceIte, mul_one]
          · simp only [hj, ↓reduceIte, mul_zero]
      rw [Matrix.mul_apply, hsum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hEval]
    exact miyaB4_pm i (projW w)
  have hE'_pm : ∀ (w : W) (j : B4), E' w j = 1 ∨ E' w j = -1 := by
    intro w j
    have hEval : E' w j = miyaB4 (projW w) j := by
      change (Lᵀ * miyaB4) w j = miyaB4 (projW w) j
      have hsum : (∑ b : B4, (Lᵀ) w b * miyaB4 b j) =
          ∑ b : B4, if b = projW w then miyaB4 b j else 0 :=
        Finset.sum_congr rfl fun b _ => by
          rw [Matrix.transpose_apply, hL_apply b w]
          by_cases hb : b = projW w
          · simp only [hb, ↓reduceIte, one_mul]
          · simp only [hb, ↓reduceIte, zero_mul]
      rw [Matrix.mul_apply, hsum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hEval]
    exact miyaB4_pm (projW w) j
  have hcardTot : Fintype.card (B4 ⊕ (W ⊕ W)) = 4 * q := by
    have hB4 : Fintype.card B4 = 4 := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
    have hW : Fintype.card W = 2 * (q - 1) := by
      dsimp only [W]
      rw [Fintype.card_sum, hcardP]
      omega
    rw [Fintype.card_sum, hB4, Fintype.card_sum, hW]
    omega
  have hUV_add_pm : ∀ x y : W, (U + V) x y = 1 ∨ (U + V) x y = -1 := by
    have h1 : U + (1 : ℤ) • V = U + V := by rw [one_smul]
    exact h1 ▸ hUV_pm 1 (Or.inl rfl)
  have hUV_sub_pm : ∀ x y : W, (U - V) x y = 1 ∨ (U - V) x y = -1 := by
    have h1 : U + (-1 : ℤ) • V = U - V := by rw [neg_one_smul, sub_eq_add_neg]
    exact h1 ▸ hUV_pm (-1) (Or.inr rfl)
  have hgen : IsIntHadamardGen H := by
    refine ⟨fun a b => ?_, ?_⟩
    · rcases a with i | (w1 | w1) <;> rcases b with j | (w2 | w2)
      · exact miyaS4_pm i j
      · exact hE_pm i w2
      · exact hE_pm i w2
      · exact hE'_pm w1 j
      · exact hUV_add_pm w1 w2
      · exact hUV_sub_pm w1 w2
      · exact hE'_pm w1 j
      · exact hUV_sub_pm w1 w2
      · exact hUV_add_pm w1 w2
    · have hcardZ : (Fintype.card (B4 ⊕ (W ⊕ W)) : ℤ) = 4 * (q : ℤ) := by
        rw [hcardTot, Nat.cast_mul, Nat.cast_ofNat]
      have h11 : miyaS4 * miyaS4ᵀ + rowDup E * (rowDup E)ᵀ =
          (4 * (q : ℤ)) • (1 : Matrix B4 B4 ℤ) := by
        rw [rowDup_transpose, rowDup_mul_colDup]
        have hEEt : (2 : ℤ) • (E * Eᵀ) = (4 * ((q : ℤ) - 1)) • (1 : Matrix B4 B4 ℤ) := by
          dsimp only [E]
          rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc miyaB4 L Lᵀ,
            ← smul_mul_assoc, ← mul_smul_comm, hL_Lt, mul_smul_comm, Matrix.mul_one,
            smul_mul_assoc, miyaB4_mul_transpose, smul_smul]
          congr 1
          ring
        rw [miyaS4_mul_transpose, hEEt, ← add_smul]
        congr 1
        ring
      have h12 : miyaS4 * (colDup E')ᵀ + rowDup E * Coreᵀ = 0 := by
        dsimp only [Core]
        rw [colDup_transpose, mul_rowDup, rowDup_mul_core]
        have hE't : E'ᵀ = miyaB4ᵀ * L := by
          dsimp only [E']
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        have hEUt : E * Uᵀ = miyaB4 * L := by
          dsimp only [E]
          rw [Matrix.mul_assoc, hL_Ut]
        rw [hE't, hEUt]
        have hsmul_miya : (2 : ℤ) • (miyaB4 * L) = ((2 : ℤ) • miyaB4) * L := by
          ext i w
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => (mul_assoc 2 _ _).symm
        have hsum0 : miyaS4 * (miyaB4ᵀ * L) + (2 : ℤ) • (miyaB4 * L) = 0 := by
          rw [← Matrix.mul_assoc, hsmul_miya, ← Matrix.add_mul,
            miyaS4_mul_miyaB4_transpose_add, Matrix.zero_mul]
        rw [show rowDup (miyaS4 * (miyaB4ᵀ * L)) + rowDup ((2 : ℤ) • (miyaB4 * L)) =
              rowDup (miyaS4 * (miyaB4ᵀ * L) + (2 : ℤ) • (miyaB4 * L)) by
              ext i k; rcases k with w | w <;> rfl,
            hsum0]
        ext i k; rcases k with w | w <;> rfl
      have h21 : colDup E' * miyaS4ᵀ + Core * (rowDup E)ᵀ = 0 := by
        have ht := congrArg Matrix.transpose h12
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at ht
        exact ht
      have h22 : colDup E' * (colDup E')ᵀ + Core * Coreᵀ =
          (4 * (q : ℤ)) • (1 : Matrix (W ⊕ W) (W ⊕ W) ℤ) := by
        rw [colDup_transpose, colDup_mul_rowDup]
        have hE'E't : E' * E'ᵀ = (4 : ℤ) • (Lᵀ * L) := by
          dsimp only [E']
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
            Matrix.mul_assoc Lᵀ miyaB4 miyaB4ᵀ, miyaB4_mul_transpose]
          have h1 : Lᵀ * ((4 : ℤ) • (1 : Matrix B4 B4 ℤ)) = (4 : ℤ) • Lᵀ := by
            ext w b
            have hsum : (∑ k : B4, (Lᵀ) w k * (((4 : ℤ) • (1 : Matrix B4 B4 ℤ)) k b)) =
                ∑ k : B4, if k = b then 4 * (Lᵀ) w k else 0 :=
              Finset.sum_congr rfl fun k _ => by
                simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
                by_cases hkb : k = b
                · simp only [hkb, ↓reduceIte, mul_one]; ring
                · simp only [hkb, ↓reduceIte, mul_zero]
            rw [Matrix.mul_apply, hsum, Finset.sum_ite_eq', Matrix.smul_apply, smul_eq_mul]
            simp only [Finset.mem_univ, ↓reduceIte]
          rw [h1]
          ext w1 w2
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => mul_assoc 4 _ _
        rw [hE'E't]
        have hCore_t : Coreᵀ =
            Matrix.fromBlocks (Uᵀ + Vᵀ) (Uᵀ - Vᵀ) (Uᵀ - Vᵀ) (Uᵀ + Vᵀ) := by
          dsimp only [Core]
          rw [Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_sub]
        have hrhs22 : (4 * (q : ℤ)) • (1 : Matrix (W ⊕ W) (W ⊕ W) ℤ) =
            Matrix.fromBlocks ((4 * (q : ℤ)) • (1 : Matrix W W ℤ)) 0 0
              ((4 * (q : ℤ)) • (1 : Matrix W W ℤ)) := by
          rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
        rw [hCore_t]
        dsimp only [Core]
        rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, hrhs22]
        have hexp_diag : (4 : ℤ) • (Lᵀ * L) +
            ((U + V) * (Uᵀ + Vᵀ) + (U - V) * (Uᵀ - Vᵀ)) =
            (4 * (q : ℤ)) • (1 : Matrix W W ℤ) := by
          have halg : (4 : ℤ) • (Lᵀ * L) +
              ((U + V) * (Uᵀ + Vᵀ) + (U - V) * (Uᵀ - Vᵀ)) =
              (2 : ℤ) • (U * Uᵀ + (2 : ℤ) • (Lᵀ * L)) + (2 : ℤ) • (V * Vᵀ) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
              Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
            ext x y
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [halg, hU_sq, hV_sq, smul_smul, ← add_smul]
          congr 1
          ring
        have hexp_off : (4 : ℤ) • (Lᵀ * L) +
            ((U + V) * (Uᵀ - Vᵀ) + (U - V) * (Uᵀ + Vᵀ)) = 0 := by
          have halg : (4 : ℤ) • (Lᵀ * L) +
              ((U + V) * (Uᵀ - Vᵀ) + (U - V) * (Uᵀ + Vᵀ)) =
              (2 : ℤ) • (U * Uᵀ + (2 : ℤ) • (Lᵀ * L)) - (2 : ℤ) • (V * Vᵀ) := by
            rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
              Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
            ext x y
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [halg, hU_sq, hV_sq, sub_self]
        have hexp_off2 : (4 : ℤ) • (Lᵀ * L) +
            ((U - V) * (Uᵀ + Vᵀ) + (U + V) * (Uᵀ - Vᵀ)) = 0 := by
          rw [add_comm ((U - V) * (Uᵀ + Vᵀ)) ((U + V) * (Uᵀ - Vᵀ))]
          exact hexp_off
        have hexp_diag2 : (4 : ℤ) • (Lᵀ * L) +
            ((U - V) * (Uᵀ - Vᵀ) + (U + V) * (Uᵀ + Vᵀ)) =
            (4 * (q : ℤ)) • (1 : Matrix W W ℤ) := by
          rw [add_comm ((U - V) * (Uᵀ - Vᵀ)) ((U + V) * (Uᵀ + Vᵀ))]
          exact hexp_diag
        exact Matrix.fromBlocks_inj.mpr ⟨hexp_diag, hexp_off, hexp_off2, hexp_diag2⟩
      have hrhsH : (4 * (q : ℤ)) • (1 : Matrix (B4 ⊕ (W ⊕ W)) (B4 ⊕ (W ⊕ W)) ℤ) =
          Matrix.fromBlocks ((4 * (q : ℤ)) • (1 : Matrix B4 B4 ℤ)) 0 0
            ((4 * (q : ℤ)) • (1 : Matrix (W ⊕ W) (W ⊕ W) ℤ)) := by
        rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]
      dsimp only [H]
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, hcardZ, hrhsH]
      exact Matrix.fromBlocks_inj.mpr ⟨h11, h12, h21, h22⟩
  exact exists_intHadamard_of_gen hgen hcardTot

end Hadamard.Internal
