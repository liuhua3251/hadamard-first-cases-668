module

public import HadamardFirstCases668.Core
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

@[expose] public section

/-!
# Jacobsthal Matrices and Paley Type I & Type II Constructions over Finite Fields

This module formalizes the Jacobsthal matrix `Q_{x, y} = quadraticChar F (y - x)` over an arbitrary
finite field `F` of odd characteristic (instantiated at `GaloisField p r` for prime powers
`q = p ^ r`) and establishes:
- **Paley Type I**: integer Hadamard matrix of order `p ^ r + 1` whenever `p ^ r % 4 = 3`.
- **Paley Type II**: integer Hadamard matrix of order `2 * (p ^ r + 1)` whenever `p ^ r % 4 = 1`.
-/

namespace Hadamard.Internal

open scoped Matrix

section Jacobsthal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Jacobsthal matrix `Q x y = χ(y - x)` over a finite field `F`. -/
def jacobsthal : Matrix F F ℤ :=
  Matrix.of fun x y => quadraticChar F (y - x)

/-- All-ones matrix `J : Matrix α β ℤ`. -/
def onesMat (α β : Type*) : Matrix α β ℤ :=
  Matrix.of fun _ _ => 1

theorem jacobsthal_diag (x : F) : jacobsthal x x = 0 := by
  simp [jacobsthal]

theorem jacobsthal_off_diag {x y : F} (h : x ≠ y) :
    jacobsthal x y = 1 ∨ jacobsthal x y = -1 :=
  quadraticChar_dichotomy (sub_ne_zero.mpr h.symm)

theorem jacobsthal_row_sum (hF : ringChar F ≠ 2) (x : F) :
    ∑ y : F, jacobsthal x y = 0 := by
  dsimp only [jacobsthal, Matrix.of_apply]
  let e : F ≃ F :=
    { toFun := fun y => y - x
      invFun := fun z => z + x
      left_inv := fun y => by ring
      right_inv := fun z => by ring }
  have hcomp : (∑ y : F, quadraticChar F (y - x)) = ∑ z : F, quadraticChar F z :=
    e.sum_comp (fun z => quadraticChar F z)
  rw [hcomp]
  exact quadraticChar_sum_zero hF

theorem jacobsthal_col_sum (hF : ringChar F ≠ 2) (y : F) :
    ∑ x : F, jacobsthal x y = 0 := by
  dsimp only [jacobsthal, Matrix.of_apply]
  let e : F ≃ F :=
    { toFun := fun x => y - x
      invFun := fun z => y - z
      left_inv := fun x => by ring
      right_inv := fun z => by ring }
  have hcomp : (∑ x : F, quadraticChar F (y - x)) = ∑ z : F, quadraticChar F z :=
    e.sum_comp (fun z => quadraticChar F z)
  rw [hcomp]
  exact quadraticChar_sum_zero hF

theorem quadraticChar_neg_one_of_mod_one (hq : Fintype.card F % 4 = 1) :
    quadraticChar F (-1) = 1 := by
  have _hcard : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hsq : IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff]
    omega
  exact (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq

theorem quadraticChar_neg_one_of_mod_three (hq : Fintype.card F % 4 = 3) :
    quadraticChar F (-1) = -1 := by
  have _hcard : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hnsq : ¬ IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff]
    omega
  exact quadraticChar_neg_one_iff_not_isSquare.mpr hnsq

theorem jacobsthal_transpose_mod_one (hq : Fintype.card F % 4 = 1) :
    (jacobsthal (F := F))ᵀ = jacobsthal := by
  ext x y
  dsimp only [Matrix.transpose_apply, jacobsthal, Matrix.of_apply]
  have h : x - y = (-1 : F) * (y - x) := by ring
  rw [h, map_mul, quadraticChar_neg_one_of_mod_one hq, one_mul]

theorem jacobsthal_transpose_mod_three (hq : Fintype.card F % 4 = 3) :
    (jacobsthal (F := F))ᵀ = -jacobsthal := by
  ext x y
  dsimp only [Matrix.transpose_apply, Matrix.neg_apply, jacobsthal, Matrix.of_apply]
  have h : x - y = (-1 : F) * (y - x) := by ring
  rw [h, map_mul, quadraticChar_neg_one_of_mod_three hq, neg_one_mul]

theorem quadraticChar_inv_eq {a : F} (ha : a ≠ 0) :
    quadraticChar F a⁻¹ = quadraticChar F a := by
  have hmul : quadraticChar F a * quadraticChar F a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  rcases quadraticChar_dichotomy ha with h | h
  · rw [h] at hmul ⊢
    linarith
  · rw [h] at hmul ⊢
    linarith

/-- Fundamental Jacobsthal autocorrelation identity:
`(Q * Qᵀ)_{x, y} = |F| * [x = y] - 1`. -/
theorem jacobsthal_mul_transpose_apply (hF : ringChar F ≠ 2) (x y : F) :
    ((jacobsthal (F := F) * (jacobsthal (F := F))ᵀ : Matrix F F ℤ) x y) =
      (if x = y then (Fintype.card F : ℤ) else 0) - 1 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, jacobsthal, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    have hterm : ∀ z : F, quadraticChar F (z - x) * quadraticChar F (z - x) =
        1 - if z = x then (1 : ℤ) else 0 := by
      intro z
      by_cases hz : z = x
      · subst hz
        simp
      · simp only [hz, ↓reduceIte, sub_zero]
        rcases quadraticChar_dichotomy (sub_ne_zero.mpr hz) with h | h <;> simp [h]
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [hxy, ↓reduceIte, zero_sub]
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have hinv_cancel : ∀ {u : F}, u ≠ 0 → (y - x) * ((y - x) * u⁻¹)⁻¹ = u := by
      intro u hu
      have hprod : ((y - x) * u⁻¹) * (u * (y - x)⁻¹) = 1 := by
        calc
          ((y - x) * u⁻¹) * (u * (y - x)⁻¹)
            = ((y - x) * (y - x)⁻¹) * (u⁻¹ * u) := by ring
          _ = 1 * 1 := by rw [mul_inv_cancel₀ hyx, inv_mul_cancel₀ hu]
          _ = 1 := mul_one 1
      have hne : (y - x) * u⁻¹ ≠ 0 := mul_ne_zero hyx (inv_ne_zero hu)
      calc
        (y - x) * ((y - x) * u⁻¹)⁻¹
          = (y - x) * (1 * ((y - x) * u⁻¹)⁻¹) := by rw [one_mul]
        _ = (y - x) * (((u * (y - x)⁻¹) * ((y - x) * u⁻¹)) * ((y - x) * u⁻¹)⁻¹) := by
            rw [mul_comm (u * (y - x)⁻¹), hprod]
        _ = (y - x) * ((u * (y - x)⁻¹) * (((y - x) * u⁻¹) * ((y - x) * u⁻¹)⁻¹)) := by
            rw [mul_assoc (u * (y - x)⁻¹)]
        _ = (y - x) * ((u * (y - x)⁻¹) * 1) := by rw [mul_inv_cancel₀ hne]
        _ = u * ((y - x) * (y - x)⁻¹) := by ring
        _ = u * 1 := by rw [mul_inv_cancel₀ hyx]
        _ = u := mul_one u
    let f : F → F := fun z => if z = y then 1 else 1 + (y - x) * (z - y)⁻¹
    let g : F → F := fun w => if w = 1 then y else y + (y - x) * (w - 1)⁻¹
    have hfg : ∀ z : F, g (f z) = z := by
      intro z
      by_cases hz : z = y
      · simp [f, g, hz]
      · have hzy : z - y ≠ 0 := sub_ne_zero.mpr hz
        have hne1 : 1 + (y - x) * (z - y)⁻¹ ≠ 1 := by
          intro h
          have h0 : (y - x) * (z - y)⁻¹ = 0 := by
            have hsub := congrArg (fun t => t - 1) h
            simpa using hsub
          exact mul_ne_zero hyx (inv_ne_zero hzy) h0
        simp only [f, g, hz, hne1, ↓reduceIte, add_sub_cancel_left]
        rw [hinv_cancel hzy]
        ring
    have hgf : ∀ w : F, f (g w) = w := by
      intro w
      by_cases hw : w = 1
      · simp [f, g, hw]
      · have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
        have hney : y + (y - x) * (w - 1)⁻¹ ≠ y := by
          intro h
          have h0 : (y - x) * (w - 1)⁻¹ = 0 := by
            have hsub := congrArg (fun t => t - y) h
            simpa using hsub
          exact mul_ne_zero hyx (inv_ne_zero hw1) h0
        simp only [f, g, hw, hney, ↓reduceIte, add_sub_cancel_left]
        rw [hinv_cancel hw1]
        ring
    let e : F ≃ F := ⟨f, g, hfg, hgf⟩
    have hterm : ∀ z : F, quadraticChar F (z - x) * quadraticChar F (z - y) =
        quadraticChar F (e z) - if z = y then 1 else 0 := by
      intro z
      by_cases hz : z = y
      · subst hz
        simp [e, f]
      · have hzy : z - y ≠ 0 := sub_ne_zero.mpr hz
        simp only [hz, ↓reduceIte, sub_zero, e, f, Equiv.coe_fn_mk]
        have hval : 1 + (y - x) * (z - y)⁻¹ = (z - x) * (z - y)⁻¹ := by
          calc
            1 + (y - x) * (z - y)⁻¹
              = (z - y) * (z - y)⁻¹ + (y - x) * (z - y)⁻¹ := by
                rw [mul_inv_cancel₀ hzy]
            _ = (z - x) * (z - y)⁻¹ := by ring
        rw [hval, map_mul, quadraticChar_inv_eq hzy]
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcomp : (∑ z : F, quadraticChar F (e z)) = ∑ w : F, quadraticChar F w :=
      e.sum_comp (fun w => quadraticChar F w)
    rw [hcomp, quadraticChar_sum_zero hF, zero_sub]

/-- Matrix form of the Jacobsthal autocorrelation identity: `Q * Qᵀ = |F| • 1 - J`. -/
theorem jacobsthal_mul_transpose (hF : ringChar F ≠ 2) :
    jacobsthal * (jacobsthal (F := F))ᵀ =
      (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - onesMat F F := by
  ext x y
  rw [jacobsthal_mul_transpose_apply hF x y, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, onesMat, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

end Jacobsthal

/-- Paley Type I construction: for any odd prime power `p ^ r ≡ 3 (mod 4)`, there exists an
integer Hadamard matrix of order `p ^ r + 1`. -/
theorem exists_intHadamard_paleyI (p r : ℕ) (hp : Nat.Prime p) (hr : r ≠ 0)
    (hp2 : p ≠ 2) (hq : p ^ r % 4 = 3) :
    ∃ M : Matrix (Fin (p ^ r + 1)) (Fin (p ^ r + 1)) ℤ, IsIntHadamard M := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let F := GaloisField p r
  let : Fintype F := Fintype.ofFinite F
  let : DecidableEq F := Classical.decEq F
  have hcardF : Fintype.card F = p ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r hr
  have hchar : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    exact hp2
  have hmod : Fintype.card F % 4 = 3 := by
    rw [hcardF]
    exact hq
  let Q : Matrix F F ℤ := jacobsthal
  let J12 : Matrix Unit F ℤ := onesMat Unit F
  let J21 : Matrix F Unit ℤ := onesMat F Unit
  let H : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ := Matrix.fromBlocks 1 J12 (-J21) (1 + Q)
  have hQt : Qᵀ = -Q := jacobsthal_transpose_mod_three hmod
  have hJ12_t : J12ᵀ = J21 := rfl
  have hJ21_t : J21ᵀ = J12 := rfl
  have hJ12_J21 : J12 * J21 = (Fintype.card F : ℤ) • (1 : Matrix Unit Unit ℤ) := by
    ext u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp [Matrix.mul_apply, J12, J21, onesMat]
  have hJ21_J12 : J21 * J12 = onesMat F F := by
    ext x y
    simp [Matrix.mul_apply, J21, J12, onesMat]
  have hJ12_Q : J12 * Q = 0 := by
    ext u y
    simp only [Matrix.mul_apply, J12, onesMat, Matrix.of_apply, one_mul, Matrix.zero_apply]
    exact jacobsthal_col_sum hchar y
  have hQ_J21 : Q * J21 = 0 := by
    ext x u
    simp only [Matrix.mul_apply, J21, onesMat, Matrix.of_apply, mul_one, Matrix.zero_apply]
    exact jacobsthal_row_sum hchar x
  have hgen : IsIntHadamardGen H := by
    refine ⟨fun a b => ?_, ?_⟩
    · rcases a with u | x <;> rcases b with v | y
      · left
        have huv : u = v := Subsingleton.elim u v
        subst huv
        rfl
      · left
        rfl
      · right
        rfl
      · change ((1 : Matrix F F ℤ) + Q) x y = 1 ∨ ((1 : Matrix F F ℤ) + Q) x y = -1
        rw [Matrix.add_apply]
        by_cases hxy : x = y
        · subst hxy
          left
          have hQxx : Q x x = 0 := jacobsthal_diag x
          rw [Matrix.one_apply_eq, hQxx, add_zero]
        · rw [Matrix.one_apply_ne hxy, zero_add]
          exact jacobsthal_off_diag hxy
    · have hcardSum : (Fintype.card (Unit ⊕ F) : ℤ) = (Fintype.card F : ℤ) + 1 := by
        rw [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one, add_comm]
      dsimp only [H]
      simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_neg,
        Matrix.transpose_add, hJ21_t, hJ12_t, hQt]
      rw [Matrix.fromBlocks_multiply, hcardSum, ← Matrix.fromBlocks_one,
        Matrix.fromBlocks_smul, smul_zero, smul_zero]
      refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [Matrix.mul_one, hJ12_J21, add_smul, one_smul, add_comm]
      · rw [Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, hJ12_Q,
          neg_zero, add_zero, neg_add_cancel]
      · rw [Matrix.neg_mul, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, hQ_J21,
          add_zero, neg_add_cancel]
      · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hJ21_J12,
          Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
          Matrix.mul_one, Matrix.mul_neg]
        have hQQ : -(Q * Q) = Q * Qᵀ := by
          rw [hQt, Matrix.mul_neg]
        rw [hQQ, jacobsthal_mul_transpose hchar]
        ext x y
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte]
          ring
        · simp only [hxy, ↓reduceIte]
          ring
  have hcard : Fintype.card (Unit ⊕ F) = p ^ r + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit, hcardF, add_comm]
  exact exists_intHadamard_of_gen hgen hcard

/-- Paley Type II construction: for any odd prime power `p ^ r ≡ 1 (mod 4)`, there exists an
integer Hadamard matrix of order `2 * (p ^ r + 1)`. -/
theorem exists_intHadamard_paleyII (p r : ℕ) (hp : Nat.Prime p) (hr : r ≠ 0)
    (hp2 : p ≠ 2) (hq : p ^ r % 4 = 1) :
    ∃ M : Matrix (Fin (2 * (p ^ r + 1))) (Fin (2 * (p ^ r + 1))) ℤ, IsIntHadamard M := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let F := GaloisField p r
  let : Fintype F := Fintype.ofFinite F
  let : DecidableEq F := Classical.decEq F
  have hcardF : Fintype.card F = p ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r hr
  have hchar : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    exact hp2
  have hmod : Fintype.card F % 4 = 1 := by
    rw [hcardF]
    exact hq
  let Q : Matrix F F ℤ := jacobsthal
  let J12 : Matrix Unit F ℤ := onesMat Unit F
  let J21 : Matrix F Unit ℤ := onesMat F Unit
  let S : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ := Matrix.fromBlocks 0 J12 J21 Q
  have hQt : Qᵀ = Q := jacobsthal_transpose_mod_one hmod
  have hSt : Sᵀ = S := by
    dsimp only [S]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, hQt]
    rfl
  have hS_diag : ∀ a : Unit ⊕ F, S a a = 0 := by
    intro a
    rcases a with u | x
    · rfl
    · exact jacobsthal_diag x
  have hS_off : ∀ {a b : Unit ⊕ F}, a ≠ b → S a b = 1 ∨ S a b = -1 := by
    intro a b hab
    rcases a with u | x <;> rcases b with v | y
    · exact False.elim (hab (congrArg Sum.inl (Subsingleton.elim u v)))
    · left; rfl
    · left; rfl
    · exact jacobsthal_off_diag (fun h => hab (congrArg Sum.inr h))
  have hJ12_J21 : J12 * J21 = (Fintype.card F : ℤ) • (1 : Matrix Unit Unit ℤ) := by
    ext u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp [Matrix.mul_apply, J12, J21, onesMat]
  have hJ21_J12 : J21 * J12 = onesMat F F := by
    ext x y
    simp [Matrix.mul_apply, J21, J12, onesMat]
  have hJ12_Q : J12 * Q = 0 := by
    ext u y
    simp only [Matrix.mul_apply, J12, onesMat, Matrix.of_apply, one_mul, Matrix.zero_apply]
    exact jacobsthal_col_sum hchar y
  have hQ_J21 : Q * J21 = 0 := by
    ext x u
    simp only [Matrix.mul_apply, J21, onesMat, Matrix.of_apply, mul_one, Matrix.zero_apply]
    exact jacobsthal_row_sum hchar x
  have hS_sq : S * S = (Fintype.card F : ℤ) • (1 : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ) := by
    dsimp only [S]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      smul_zero, smul_zero]
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.zero_mul, zero_add, hJ12_J21]
    · rw [Matrix.zero_mul, zero_add, hJ12_Q]
    · rw [Matrix.mul_zero, zero_add, hQ_J21]
    · have hQQ : Q * Q = Q * Qᵀ := by rw [hQt]
      rw [hJ21_J12, hQQ, jacobsthal_mul_transpose hchar]
      abel
  let H : Matrix ((Unit ⊕ F) ⊕ (Unit ⊕ F)) ((Unit ⊕ F) ⊕ (Unit ⊕ F)) ℤ :=
    Matrix.fromBlocks (S + 1) (S - 1) (S - 1) (-S - 1)
  have neg_pm : ∀ {z : ℤ}, (z = 1 ∨ z = -1) → (-z = 1 ∨ -z = -1) := by
    intro z hz
    rcases hz with h | h
    · right; rw [h]
    · left; rw [h]; ring
  have hgen : IsIntHadamardGen H := by
    refine ⟨fun u v => ?_, ?_⟩
    · rcases u with a | a <;> rcases v with b | b
      · change (S + 1) a b = 1 ∨ (S + 1) a b = -1
        rw [Matrix.add_apply]
        by_cases hab : a = b
        · subst hab; left; rw [hS_diag, Matrix.one_apply_eq, zero_add]
        · rw [Matrix.one_apply_ne hab, add_zero]; exact hS_off hab
      · change (S - 1) a b = 1 ∨ (S - 1) a b = -1
        rw [Matrix.sub_apply]
        by_cases hab : a = b
        · subst hab; right; rw [hS_diag, Matrix.one_apply_eq, zero_sub]
        · rw [Matrix.one_apply_ne hab, sub_zero]; exact hS_off hab
      · change (S - 1) a b = 1 ∨ (S - 1) a b = -1
        rw [Matrix.sub_apply]
        by_cases hab : a = b
        · subst hab; right; rw [hS_diag, Matrix.one_apply_eq, zero_sub]
        · rw [Matrix.one_apply_ne hab, sub_zero]; exact hS_off hab
      · change (-S - 1) a b = 1 ∨ (-S - 1) a b = -1
        rw [Matrix.sub_apply, Matrix.neg_apply]
        by_cases hab : a = b
        · subst hab; right; rw [hS_diag, Matrix.one_apply_eq, neg_zero, zero_sub]
        · rw [Matrix.one_apply_ne hab, sub_zero]; exact neg_pm (hS_off hab)
    · have hcard2 :
          (Fintype.card ((Unit ⊕ F) ⊕ (Unit ⊕ F)) : ℤ) =
            2 * ((Fintype.card F : ℤ) + 1) := by
        rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
        omega
      dsimp only [H]
      simp only [Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.transpose_neg, Matrix.transpose_one, hSt]
      have hrhs : (2 * ((Fintype.card F : ℤ) + 1)) •
            (1 : Matrix ((Unit ⊕ F) ⊕ (Unit ⊕ F)) ((Unit ⊕ F) ⊕ (Unit ⊕ F)) ℤ) =
          Matrix.fromBlocks
            ((2 * ((Fintype.card F : ℤ) + 1)) • (1 : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ)) 0 0
            ((2 * ((Fintype.card F : ℤ) + 1)) • (1 : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ)) := by
        conv_lhs => rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
      rw [Matrix.fromBlocks_multiply, hcard2, hrhs]
      have hdiag : (S + 1) * (S + 1) + (S - 1) * (S - 1) =
          (2 * ((Fintype.card F : ℤ) + 1)) • (1 : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, Matrix.mul_one, hS_sq]
        ext a b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte]; ring
        · simp only [hab, ↓reduceIte]; ring
      have hoff1 : (S + 1) * (S - 1) + (S - 1) * (-S - 1) = 0 := by
        have hsum0 : (S + 1) + (-S - 1) = 0 := by
          ext a b
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply]
          ring
        have hcomm : (S + 1) * (S - 1) = (S - 1) * (S + 1) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one]
          abel
        rw [hcomm, ← Matrix.mul_add, hsum0, Matrix.mul_zero]
      have hoff2 : (S - 1) * (S + 1) + (-S - 1) * (S - 1) = 0 := by
        have hsum0 : (S + 1) + (-S - 1) = 0 := by
          ext a b
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply]
          ring
        have hcomm : (-S - 1) * (S - 1) = (S - 1) * (-S - 1) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub,
            Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one]
          abel
        rw [hcomm, ← Matrix.mul_add, hsum0, Matrix.mul_zero]
      have hdiag2 : (S - 1) * (S - 1) + (-S - 1) * (-S - 1) =
          (2 * ((Fintype.card F : ℤ) + 1)) • (1 : Matrix (Unit ⊕ F) (Unit ⊕ F) ℤ) := by
        have hneg_sq : (-S - 1) * (-S - 1) = (S + 1) * (S + 1) := by
          have hn : -S - 1 = -(S + 1) := by
            ext a b
            simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply]
            ring
          rw [hn, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        rw [hneg_sq, add_comm, hdiag]
      exact Matrix.fromBlocks_inj.mpr ⟨hdiag, hoff1, hoff2, hdiag2⟩
  have hcard : Fintype.card ((Unit ⊕ F) ⊕ (Unit ⊕ F)) = 2 * (p ^ r + 1) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, hcardF]
    omega
  exact exists_intHadamard_of_gen hgen hcard

end Hadamard.Internal
