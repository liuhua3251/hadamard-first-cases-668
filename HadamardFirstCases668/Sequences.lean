module

public import HadamardFirstCases668.GoethalsSeidel

@[expose] public section

/-!
# Explicit Goethals–Seidel Sequence Certificates for 16 Primitive Odd Lengths

This module provides kernel-verified (`by decide`, zero `native_decide`) `±1` Goethals–Seidel
circulant quadruples for all 16 primitive odd lengths `m ≤ 166` not directly covered by Paley
Type I, Paley Type II, Miyamoto `H(4q)`, or Kronecker products:
`m ∈ {23, 39, 43, 47, 59, 65, 67, 93, 103, 107, 119, 127, 133, 151, 153, 163}`.
-/

namespace Hadamard.Internal

theorem exists_intHadamard_92 :
    ∃ M : Matrix (Fin 92) (Fin 92) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 23 = 92)
    (exists_intHadamard_of_checkGSBool (m := 23)
      (a :=
      [true, true, true, true, true, false, true, true, false, false, false, true, true, false,
       false, false, true, true, false, true, true, true, true])
      (b :=
      [true, false, true, true, true, false, false, true, true, false, true, false, false,
       true, false, true, true, false, false, true, true, true, false])
      (c :=
      [true, false, true, false, false, true, true, true, true, true, false, false, false,
       false, true, true, true, true, true, false, false, true, false])
      (d :=
      [true, false, false, true, true, false, true, false, true, false, false, false, false,
       false, false, true, false, true, false, true, true, false, false])
      (by decide))

theorem exists_intHadamard_156 :
    ∃ M : Matrix (Fin 156) (Fin 156) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 39 = 156)
    (exists_intHadamard_of_checkGSBool (m := 39)
      (a :=
      [true, true, false, true, false, true, false, false, true, false, false, false, true,
       true, true, true, false, false, true, false, false, true, false, false, true, true,
       true, true, false, false, false, true, false, false, true, false, true, false, true])
      (b :=
      [true, false, false, false, true, false, false, true, false, false, false, false, true,
       false, false, false, false, true, true, true, true, true, true, false, false, false,
       true, true, false, false, false, false, true, false, false, true, false, false, false])
      (c :=
      [true, true, false, false, false, false, false, false, false, false, true, false, true,
       false, false, false, true, true, true, false, true, true, false, false, false, true,
       false, true, true, false, false, true, true, false, true, true, false, true, false])
      (d :=
      [true, true, true, false, false, false, true, false, false, true, false, true, false,
       true, false, false, false, true, false, false, true, false, false, true, false, true,
       false, false, false, true, true, true, true, true, true, true, false, false, false])
      (by decide))

theorem exists_intHadamard_172 :
    ∃ M : Matrix (Fin 172) (Fin 172) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 43 = 172)
    (exists_intHadamard_of_checkGSBool (m := 43)
      (a :=
      [true, true, true, true, true, false, true, true, false, false, false, false, true,
       false, true, true, false, false, true, true, false, true, true, false, true, true,
       false, false, true, true, false, true, false, false, false, false, true, true, false,
       true, true, true, true])
      (b :=
      [true, true, true, false, false, false, true, true, false, false, true, false, true,
       false, true, false, true, true, false, false, false, false, false, false, false, false,
       true, true, false, true, false, true, false, true, false, false, true, true, false,
       false, false, true, true])
      (c :=
      [true, true, false, true, false, true, true, true, true, false, true, false, false, true,
       false, false, true, true, true, false, false, true, true, false, false, true, true,
       true, false, false, true, false, false, true, false, true, true, true, true, false,
       true, false, true])
      (d :=
      [true, false, true, true, false, false, false, false, false, true, true, true, true,
       false, true, false, true, true, true, false, true, true, true, true, false, true, true,
       true, false, true, false, true, true, true, true, false, false, false, false, false,
       true, true, false])
      (by decide))

theorem exists_intHadamard_188 :
    ∃ M : Matrix (Fin 188) (Fin 188) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 47 = 188)
    (exists_intHadamard_of_checkGSBool (m := 47)
      (a :=
      [true, false, true, false, false, false, false, false, true, true, true, false, true,
       false, false, true, true, true, true, true, false, false, true, true, false, false,
       false, true, true, false, true, true, true, true, true, true, true, true, true, true,
       false, true, true, false, false, true, false])
      (b :=
      [false, true, false, true, true, true, true, true, false, false, false, true, false,
       true, true, false, true, true, true, true, false, false, true, true, false, false,
       false, true, true, false, true, true, false, true, false, false, true, true, true,
       false, true, false, true, false, true, true, false])
      (c :=
      [false, true, false, true, true, true, true, true, false, false, false, true, false,
       true, true, false, false, false, false, false, true, true, false, false, true, true,
       true, false, false, true, false, true, true, true, true, true, true, true, true, true,
       false, true, true, false, false, true, false])
      (d :=
      [false, true, false, true, true, true, true, true, false, false, false, true, false,
       true, true, false, true, true, true, true, false, false, true, true, false, false,
       false, true, true, false, true, false, true, false, true, true, false, false, false,
       true, false, true, false, true, false, false, true])
      (by decide))

theorem exists_intHadamard_236 :
    ∃ M : Matrix (Fin 236) (Fin 236) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 59 = 236)
    (exists_intHadamard_of_checkGSBool (m := 59)
      (a :=
      [true, true, true, false, false, false, false, false, true, true, false, false, true,
       false, true, true, false, true, false, true, true, true, true, false, false, false,
       true, false, false, false, true, true, false, false, true, false, false, true, false,
       true, true, true, true, true, true, true, true, true, true, true, false, true, false,
       false, false, true, true, true, false])
      (b :=
      [false, false, false, true, true, true, true, true, false, false, true, true, false,
       true, false, false, true, false, true, false, true, true, true, false, false, false,
       true, false, false, false, true, true, false, false, true, false, false, true, false,
       true, false, true, false, true, true, false, false, false, true, false, false, true,
       false, true, true, true, false, true, false])
      (c :=
      [false, false, false, true, true, true, true, true, false, false, true, true, false,
       true, false, false, true, false, true, false, false, false, false, true, true, true,
       false, true, true, true, false, false, true, true, false, true, true, false, true, true,
       true, true, true, true, true, true, true, true, true, true, false, true, false, false,
       false, true, true, true, false])
      (d :=
      [false, false, false, true, true, true, true, true, false, false, true, true, false,
       true, false, false, true, false, true, false, true, true, true, false, false, false,
       true, false, false, false, true, true, false, false, true, false, false, true, false,
       false, true, false, true, false, false, true, true, true, false, true, true, false,
       true, false, false, false, true, false, true])
      (by decide))

theorem exists_intHadamard_260 :
    ∃ M : Matrix (Fin 260) (Fin 260) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 65 = 260)
    (exists_intHadamard_of_checkGSBool (m := 65)
      (a :=
      [true, true, false, false, true, true, false, false, true, true, true, true, true, true,
       false, true, true, false, true, true, false, true, false, false, true, true, true, true,
       false, true, false, true, false, false, false, false, true, false, true, false, true,
       true, false, false, false, false, false, true, false, true, true, true, true, true,
       true, true, false, true, false, true, true, false, false, false, false])
      (b :=
      [true, true, false, false, false, true, false, true, false, false, false, false, false,
       true, true, false, false, true, false, false, false, true, true, false, true, true,
       true, false, false, true, false, true, true, true, true, false, false, false, false,
       false, true, false, false, true, true, false, false, false, true, true, false, true,
       false, false, true, false, false, false, true, false, true, false, false, false, true])
      (c :=
      [true, true, true, false, false, true, false, false, false, false, false, false, true,
       false, true, false, false, false, false, false, false, true, false, false, true, true,
       true, true, false, true, false, true, false, true, true, false, false, true, false,
       true, true, false, true, true, true, false, false, true, true, true, false, true, false,
       false, true, false, false, true, true, false, true, false, true, false, true])
      (d :=
      [true, false, false, true, false, false, true, false, false, false, false, false, true,
       false, true, false, false, false, false, false, true, false, false, true, false, false,
       true, true, true, false, true, false, false, true, true, true, false, false, false,
       true, false, false, false, true, true, true, true, true, true, false, false, false,
       true, false, false, false, true, true, true, false, false, true, false, true, true])
      (by decide))

theorem exists_intHadamard_268 :
    ∃ M : Matrix (Fin 268) (Fin 268) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 67 = 268)
    (exists_intHadamard_of_checkGSBool (m := 67)
      (a :=
      [true, false, true, false, false, true, true, true, true, true, false, true, false,
       false, false, false, true, false, true, false, false, true, false, true, false, true,
       false, true, true, false, false, true, true, false, false, false, false, false, false,
       false, true, false, false, false, false, true, true, true, false, false, false, true,
       false, true, true, true, true, true, true, false, true, true, true, true, true, true,
       false])
      (b :=
      [false, true, false, true, false, true, false, false, true, true, true, true, true, true,
       false, true, false, false, true, true, true, false, true, true, false, false, false,
       false, true, true, false, true, true, true, true, true, true, true, false, true, false,
       false, true, false, true, true, false, true, true, false, false, true, true, true,
       false, false, false, true, false, true, true, false, false, true, true, true, false])
      (c :=
      [false, true, false, true, false, true, false, false, true, true, true, true, true, true,
       false, true, false, false, true, true, true, false, true, true, false, false, false,
       false, true, true, false, true, true, true, true, true, true, true, false, true, false,
       false, true, false, true, true, false, true, true, false, false, true, true, true,
       false, false, false, true, false, true, true, false, false, true, true, true, false])
      (d :=
      [false, false, true, true, false, false, true, true, false, true, false, false, true,
       true, false, true, false, true, false, true, true, true, false, true, true, true, true,
       true, false, false, false, false, false, true, true, false, false, false, false, false,
       true, true, true, true, true, false, true, true, true, false, true, false, true, false,
       true, true, false, false, true, false, true, true, false, false, true, true, false])
      (by decide))

private theorem list_tail_eq_drop_one (l : List Bool) : l.tail = l.drop 1 := by
  cases l <;> rfl

private theorem list_drop_tail : ∀ (k : ℕ) (l : List Bool), l.tail.drop k = l.drop (k + 1)
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | _, _ :: _ => rfl

private theorem list_drop_drop : ∀ (i j : ℕ) (l : List Bool), (l.drop i).drop j = l.drop (i + j)
  | 0, _, l => by rw [List.drop_zero, Nat.zero_add]
  | _ + 1, 0, [] => rfl
  | _ + 1, _ + 1, [] => rfl
  | i + 1, j, _ :: xs => by
    rw [Nat.succ_add]
    exact list_drop_drop i j xs

private theorem checkShiftsAux_add (target : ℕ) (a b c d : List Bool) :
    ∀ (k₁ k₂ : ℕ) (aa bb cc dd : List Bool),
      checkShiftsAux target a b c d k₁ aa bb cc dd = true →
      checkShiftsAux target a b c d k₂
        (aa.drop k₁) (bb.drop k₁) (cc.drop k₁) (dd.drop k₁) = true →
      checkShiftsAux target a b c d (k₁ + k₂) aa bb cc dd = true
  | 0, _, _, _, _, _, _, h₂ => by
    rw [Nat.zero_add]
    rw [List.drop_zero, List.drop_zero, List.drop_zero, List.drop_zero] at h₂
    exact h₂
  | k₁ + 1, k₂, aa, bb, cc, dd, h₁, h₂ => by
    rw [Nat.succ_add]
    dsimp only [checkShiftsAux] at h₁ ⊢
    rw [Bool.and_eq_true] at h₁ ⊢
    refine ⟨h₁.1, checkShiftsAux_add target a b c d k₁ k₂ aa.tail bb.tail cc.tail dd.tail h₁.2 ?_⟩
    rw [list_drop_tail, list_drop_tail, list_drop_tail, list_drop_tail]
    exact h₂

private theorem checkShiftsAux_drop_add (target : ℕ) (a b c d aa0 bb0 cc0 dd0 : List Bool)
    {s k₁ k₂ : ℕ}
    (h₁ : checkShiftsAux target a b c d k₁
      (aa0.drop s) (bb0.drop s) (cc0.drop s) (dd0.drop s) = true)
    (h₂ : checkShiftsAux target a b c d k₂
      (aa0.drop (s + k₁)) (bb0.drop (s + k₁)) (cc0.drop (s + k₁)) (dd0.drop (s + k₁)) = true) :
    checkShiftsAux target a b c d (k₁ + k₂)
      (aa0.drop s) (bb0.drop s) (cc0.drop s) (dd0.drop s) = true := by
  refine checkShiftsAux_add target a b c d k₁ k₂
    (aa0.drop s) (bb0.drop s) (cc0.drop s) (dd0.drop s) h₁ ?_
  rw [list_drop_drop, list_drop_drop, list_drop_drop, list_drop_drop]
  exact h₂

private theorem checkGSBool_of_shifts {m : ℕ} {a b c d : List Bool}
    (hm : 0 < m)
    (ha : a.length = m) (hb : b.length = m) (hc : c.length = m) (hd : d.length = m)
    (hshifts : checkShiftsAux (2 * m) a b c d (m - 1)
      (a ++ a).tail (b ++ b).tail (c ++ c).tail (d ++ d).tail = true) :
    checkGSBool m a b c d = true := by
  dsimp only [checkGSBool]
  simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq]
  exact ⟨hm, ha, hb, hc, hd, hshifts⟩

private def checkChunk (m : ℕ) (a b c d : List Bool) (s k : ℕ) : Bool :=
  checkShiftsAux (2 * m) a b c d k
    ((a ++ a).drop s) ((b ++ b).drop s) ((c ++ c).drop s) ((d ++ d).drop s)

private theorem checkShifts3 (m : ℕ) (a b c d : List Bool) {k₁ k₂ k₃ : ℕ}
    (h₁ : checkChunk m a b c d 1 k₁ = true)
    (h₂ : checkChunk m a b c d (1 + k₁) k₂ = true)
    (h₃ : checkChunk m a b c d (1 + k₁ + k₂) k₃ = true)
    (hk : k₁ + (k₂ + k₃) = m - 1) :
    checkShiftsAux (2 * m) a b c d (m - 1)
      (a ++ a).tail (b ++ b).tail (c ++ c).tail (d ++ d).tail = true := by
  rw [← hk, list_tail_eq_drop_one, list_tail_eq_drop_one,
    list_tail_eq_drop_one, list_tail_eq_drop_one]
  exact checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₁
    (checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₂ h₃)

private theorem checkShifts4 (m : ℕ) (a b c d : List Bool) {k₁ k₂ k₃ k₄ : ℕ}
    (h₁ : checkChunk m a b c d 1 k₁ = true)
    (h₂ : checkChunk m a b c d (1 + k₁) k₂ = true)
    (h₃ : checkChunk m a b c d (1 + k₁ + k₂) k₃ = true)
    (h₄ : checkChunk m a b c d (1 + k₁ + k₂ + k₃) k₄ = true)
    (hk : k₁ + (k₂ + (k₃ + k₄)) = m - 1) :
    checkShiftsAux (2 * m) a b c d (m - 1)
      (a ++ a).tail (b ++ b).tail (c ++ c).tail (d ++ d).tail = true := by
  rw [← hk, list_tail_eq_drop_one, list_tail_eq_drop_one,
    list_tail_eq_drop_one, list_tail_eq_drop_one]
  exact checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₁
    (checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₂
      (checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₃ h₄))

private theorem checkShifts5 (m : ℕ) (a b c d : List Bool) {k₁ k₂ k₃ k₄ k₅ : ℕ}
    (h₁ : checkChunk m a b c d 1 k₁ = true)
    (h₂ : checkChunk m a b c d (1 + k₁) k₂ = true)
    (h₃ : checkChunk m a b c d (1 + k₁ + k₂) k₃ = true)
    (h₄ : checkChunk m a b c d (1 + k₁ + k₂ + k₃) k₄ = true)
    (h₅ : checkChunk m a b c d (1 + k₁ + k₂ + k₃ + k₄) k₅ = true)
    (hk : k₁ + (k₂ + (k₃ + (k₄ + k₅))) = m - 1) :
    checkShiftsAux (2 * m) a b c d (m - 1)
      (a ++ a).tail (b ++ b).tail (c ++ c).tail (d ++ d).tail = true := by
  rw [← hk, list_tail_eq_drop_one, list_tail_eq_drop_one,
    list_tail_eq_drop_one, list_tail_eq_drop_one]
  exact checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₁
    (checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₂
      (checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₃
        (checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₄ h₅)))

private theorem checkShifts6 (m : ℕ) (a b c d : List Bool) {k₁ k₂ k₃ k₄ k₅ k₆ : ℕ}
    (h₁ : checkChunk m a b c d 1 k₁ = true)
    (h₂ : checkChunk m a b c d (1 + k₁) k₂ = true)
    (h₃ : checkChunk m a b c d (1 + k₁ + k₂) k₃ = true)
    (h₄ : checkChunk m a b c d (1 + k₁ + k₂ + k₃) k₄ = true)
    (h₅ : checkChunk m a b c d (1 + k₁ + k₂ + k₃ + k₄) k₅ = true)
    (h₆ : checkChunk m a b c d (1 + k₁ + k₂ + k₃ + k₄ + k₅) k₆ = true)
    (hk : k₁ + (k₂ + (k₃ + (k₄ + (k₅ + k₆)))) = m - 1) :
    checkShiftsAux (2 * m) a b c d (m - 1)
      (a ++ a).tail (b ++ b).tail (c ++ c).tail (d ++ d).tail = true := by
  rw [← hk, list_tail_eq_drop_one, list_tail_eq_drop_one,
    list_tail_eq_drop_one, list_tail_eq_drop_one]
  exact checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₁
    (checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₂
      (checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₃
        (checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₄
          (checkShiftsAux_drop_add (2 * m) a b c d (a ++ a) (b ++ b) (c ++ c) (d ++ d) h₅ h₆))))

private def seq93_a : List Bool :=
      [true, false, false, true, true, false, false, false, true, false, true, false, false,
       true, false, true, false, false, false, true, false, true, false, true, true, false,
       false, true, true, false, true, true, false, true, true, true, true, false, false,
       false, false, true, false, true, true, true, false, false, true, true, true, false,
       true, false, false, false, false, true, true, true, true, false, true, true, false,
       true, true, false, false, true, true, false, true, false, true, false, false, false,
       true, false, true, false, false, true, false, true, false, false, false, true, true,
       false, false]

private def seq93_b : List Bool :=
      [true, false, false, true, false, false, false, false, true, false, false, true, true,
       true, false, false, false, false, true, true, true, true, true, true, false, true,
       false, true, false, false, false, false, false, false, false, false, false, true, false,
       true, true, false, false, true, true, false, false, false, false, true, true, false,
       false, true, true, false, true, false, false, false, false, false, true, false, false,
       false, true, false, true, false, true, true, true, true, true, true, false, false,
       false, false, true, true, true, false, false, true, false, false, false, false, true,
       false, false]

private def seq93_c : List Bool :=
      [true, true, false, true, true, false, false, true, true, false, true, true, true, false,
       false, false, true, false, true, false, true, true, false, true, false, false, false,
       true, true, false, false, false, false, false, true, false, false, false, false, true,
       false, false, false, false, true, false, true, false, false, false, true, false, true,
       true, true, true, true, false, true, false, false, true, false, false, true, false,
       true, true, true, false, false, true, true, false, true, true, true, false, false, true,
       true, true, false, false, false, false, false, false, true, false, true, true, false]

private def seq93_d : List Bool :=
      [true, false, true, false, true, true, true, false, false, true, true, true, true, true,
       true, false, false, true, true, true, true, false, false, false, false, false, true,
       false, true, true, false, true, true, false, true, false, false, false, true, true,
       false, false, true, true, false, false, false, true, false, true, false, true, true,
       true, true, false, true, false, true, false, false, false, false, false, false, false,
       false, false, true, false, true, true, false, false, false, true, false, true, false,
       false, false, true, false, false, true, true, true, true, false, false, false, false,
       true]

set_option maxRecDepth 4096 in
private theorem checkGS_93_1 : checkChunk 93 seq93_a seq93_b seq93_c seq93_d 1 31 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_93_2 : checkChunk 93 seq93_a seq93_b seq93_c seq93_d 32 31 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_93_3 : checkChunk 93 seq93_a seq93_b seq93_c seq93_d 63 30 = true := by decide

set_option maxRecDepth 2048 in
private theorem checkGS_93 : checkGSBool 93 seq93_a seq93_b seq93_c seq93_d = true :=
  checkGSBool_of_shifts (by decide) (by decide) (by decide) (by decide) (by decide)
    (checkShifts3 93 seq93_a seq93_b seq93_c seq93_d checkGS_93_1 checkGS_93_2 checkGS_93_3 rfl)

theorem exists_intHadamard_372 :
    ∃ M : Matrix (Fin 372) (Fin 372) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 93 = 372)
    (exists_intHadamard_of_checkGSBool (m := 93)
      (a := seq93_a) (b := seq93_b) (c := seq93_c) (d := seq93_d) checkGS_93)

private def seq103_a : List Bool :=
      [true, true, true, false, false, true, true, true, true, true, true, true, true, true,
       false, true, true, false, false, false, true, false, true, true, true, false, false,
       true, true, false, false, false, false, false, false, false, true, true, false, false,
       false, false, true, false, true, true, true, true, true, false, false, false, true,
       true, true, false, true, true, false, true, true, false, false, false, true, false,
       false, true, false, true, true, false, true, false, true, false, false, false, true,
       false, false, false, true, true, true, true, true, false, false, false, true, false,
       true, false, true, true, true, false, false, true, false, true, true]

private def seq103_b : List Bool :=
      [true, true, false, false, false, true, false, false, true, false, true, true, true,
       false, false, false, false, true, false, true, true, true, false, true, true, true,
       false, false, true, false, false, false, false, true, true, false, true, true, false,
       true, true, false, false, true, false, true, true, false, true, false, true, true, true,
       true, true, true, true, false, true, true, true, true, false, false, true, false, false,
       false, false, true, false, false, false, false, true, true, true, true, false, false,
       true, false, true, false, true, false, false, false, false, true, true, false, false,
       true, true, false, true, true, false, false, false, true, false]

private def seq103_c : List Bool :=
      [true, true, false, false, false, true, false, false, true, false, true, true, true,
       false, false, false, false, true, false, true, true, true, false, true, true, true,
       false, false, true, false, false, false, false, true, true, false, true, true, false,
       true, true, false, false, true, false, true, true, false, true, false, true, true, true,
       true, true, true, true, false, true, true, true, true, false, false, true, false, false,
       false, false, true, false, false, false, false, true, true, true, true, false, false,
       true, false, true, false, true, false, false, false, false, true, true, false, false,
       true, true, false, true, true, false, false, false, true, false]

private def seq103_d : List Bool :=
      [true, true, true, false, true, true, false, true, false, true, false, true, true, true,
       true, false, false, false, true, true, true, false, true, true, true, false, true,
       false, true, true, true, false, true, false, true, false, false, true, false, false,
       true, true, false, false, false, false, true, true, false, true, true, true, true, true,
       true, false, true, true, false, false, false, false, true, true, false, false, true,
       false, false, true, false, true, false, true, true, true, false, true, false, true,
       true, true, false, true, true, true, false, false, false, true, true, true, true, false,
       true, false, true, false, true, true, false, true, true]

set_option maxRecDepth 4096 in
private theorem checkGS_103_1 : checkChunk 103 seq103_a seq103_b seq103_c seq103_d 1 34 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_103_2 : checkChunk 103 seq103_a seq103_b seq103_c seq103_d 35 34 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_103_3 : checkChunk 103 seq103_a seq103_b seq103_c seq103_d 69 34 = true := by decide

set_option maxRecDepth 2048 in
private theorem checkGS_103 : checkGSBool 103 seq103_a seq103_b seq103_c seq103_d = true :=
  checkGSBool_of_shifts (by decide) (by decide) (by decide) (by decide) (by decide)
    (checkShifts3 103 seq103_a seq103_b seq103_c seq103_d checkGS_103_1 checkGS_103_2 checkGS_103_3 rfl)

theorem exists_intHadamard_412 :
    ∃ M : Matrix (Fin 412) (Fin 412) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 103 = 412)
    (exists_intHadamard_of_checkGSBool (m := 103)
      (a := seq103_a) (b := seq103_b) (c := seq103_c) (d := seq103_d) checkGS_103)

private def seq107_a : List Bool :=
      [true, true, true, false, true, false, true, false, false, true, true, true, false, true,
       false, true, true, true, true, false, false, true, false, true, true, true, false,
       false, false, false, false, true, false, false, true, true, true, true, true, true,
       true, false, false, false, true, true, false, false, false, true, false, false, false,
       true, false, false, true, false, false, false, true, false, true, true, false, true,
       true, false, true, false, false, true, true, true, true, true, false, true, true, false,
       false, false, false, true, true, true, false, true, true, true, false, true, true, true,
       false, true, false, true, false, false, true, false, true, true, true, true, false]

private def seq107_b : List Bool :=
      [false, false, false, true, false, true, false, true, true, false, false, false, true,
       false, true, false, false, false, false, true, true, false, true, false, false, false,
       true, true, true, true, true, false, true, true, false, false, true, true, true, true,
       true, false, false, false, true, true, false, false, false, true, false, false, false,
       true, false, false, true, false, false, false, true, false, true, true, false, true,
       true, false, true, false, false, true, true, false, false, false, true, false, true,
       false, false, true, false, false, true, false, false, false, false, true, false, false,
       true, false, false, false, false, false, true, true, true, false, true, true, true,
       false, false]

private def seq107_c : List Bool :=
      [false, false, false, true, false, true, false, true, true, false, false, false, true,
       false, true, false, false, false, false, true, true, false, true, false, false, false,
       true, true, true, true, true, false, true, true, false, false, false, false, false,
       false, false, true, true, true, false, false, true, true, true, false, true, true, true,
       false, true, true, false, true, true, true, false, true, false, false, true, false,
       false, true, false, true, true, true, true, true, true, true, false, true, true, false,
       false, false, false, true, true, true, false, true, true, true, false, true, true, true,
       false, true, false, true, false, false, true, false, true, true, true, true, false]

private def seq107_d : List Bool :=
      [false, false, false, true, false, true, false, true, true, false, false, false, true,
       false, true, false, false, false, false, true, true, false, true, false, false, false,
       true, true, true, true, true, false, true, true, false, false, true, true, true, true,
       true, false, false, false, true, true, false, false, false, true, false, false, false,
       true, false, false, true, false, false, false, true, false, true, true, false, true,
       true, false, true, false, false, false, false, true, true, true, false, true, false,
       true, true, false, true, true, false, true, true, true, true, false, true, true, false,
       true, true, true, true, true, false, false, false, true, false, false, false, true,
       true]

set_option maxRecDepth 4096 in
private theorem checkGS_107_1 : checkChunk 107 seq107_a seq107_b seq107_c seq107_d 1 36 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_107_2 : checkChunk 107 seq107_a seq107_b seq107_c seq107_d 37 35 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_107_3 : checkChunk 107 seq107_a seq107_b seq107_c seq107_d 72 35 = true := by decide

set_option maxRecDepth 2048 in
private theorem checkGS_107 : checkGSBool 107 seq107_a seq107_b seq107_c seq107_d = true :=
  checkGSBool_of_shifts (by decide) (by decide) (by decide) (by decide) (by decide)
    (checkShifts3 107 seq107_a seq107_b seq107_c seq107_d checkGS_107_1 checkGS_107_2 checkGS_107_3 rfl)

theorem exists_intHadamard_428 :
    ∃ M : Matrix (Fin 428) (Fin 428) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 107 = 428)
    (exists_intHadamard_of_checkGSBool (m := 107)
      (a := seq107_a) (b := seq107_b) (c := seq107_c) (d := seq107_d) checkGS_107)

private def seq119_a : List Bool :=
      [true, false, true, false, false, true, false, true, true, false, true, true, false,
       false, false, true, true, true, false, false, true, true, false, false, true, true,
       true, true, true, true, false, true, true, true, false, true, false, false, false, true,
       true, true, true, false, true, false, false, true, true, false, false, false, false,
       true, false, true, true, true, false, true, true, true, false, false, true, false, true,
       true, true, true, true, true, false, true, true, false, true, false, true, true, true,
       true, true, false, false, true, true, true, true, true, false, true, false, true, false,
       true, false, true, false, false, false, false, true, true, false, false, true, true,
       false, true, false, false, false, false, false, false, true, true, false]

private def seq119_b : List Bool :=
      [false, true, false, true, true, false, true, false, false, true, false, false, true,
       true, true, false, false, false, true, true, false, false, true, true, false, false,
       false, false, false, false, true, false, false, false, true, false, true, true, true,
       false, true, true, true, false, true, false, false, true, true, false, false, false,
       false, true, false, true, true, true, false, true, true, true, false, false, true,
       false, true, true, true, true, true, true, false, true, true, false, true, false, true,
       true, false, true, true, false, true, false, false, false, false, false, false, true,
       true, true, true, false, false, true, true, false, true, true, true, true, true, false,
       false, false, false, true, false, false, false, false, true, true, false, true, false]

private def seq119_c : List Bool :=
      [false, true, false, true, true, false, true, false, false, true, false, false, true,
       true, true, false, false, false, true, true, false, false, true, true, false, false,
       false, false, false, false, true, false, false, false, true, false, true, true, true,
       false, false, false, false, true, false, true, true, false, false, true, true, true,
       true, false, true, false, false, false, true, false, false, false, true, true, false,
       true, false, false, false, false, false, false, true, false, false, true, false, true,
       false, true, true, true, true, false, false, true, true, true, true, true, false, true,
       false, true, false, true, false, true, false, false, false, false, true, true, false,
       false, true, true, false, true, false, false, false, false, false, false, true, true,
       false]

private def seq119_d : List Bool :=
      [false, true, false, true, true, false, true, false, false, true, false, false, true,
       true, true, false, false, false, true, true, false, false, true, true, false, false,
       false, false, false, false, true, false, false, false, true, false, true, true, true,
       false, true, true, true, false, true, false, false, true, true, false, false, false,
       false, true, false, true, true, true, false, true, true, true, false, false, true,
       false, true, true, true, true, true, true, false, true, true, false, true, false, true,
       false, true, false, false, true, false, true, true, true, true, true, true, false,
       false, false, false, true, true, false, false, true, false, false, false, false, false,
       true, true, true, true, false, true, true, true, true, false, false, true, false, true]

set_option maxRecDepth 4096 in
private theorem checkGS_119_1 : checkChunk 119 seq119_a seq119_b seq119_c seq119_d 1 30 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_119_2 : checkChunk 119 seq119_a seq119_b seq119_c seq119_d 31 30 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_119_3 : checkChunk 119 seq119_a seq119_b seq119_c seq119_d 61 30 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_119_4 : checkChunk 119 seq119_a seq119_b seq119_c seq119_d 91 28 = true := by decide

set_option maxRecDepth 2048 in
private theorem checkGS_119 : checkGSBool 119 seq119_a seq119_b seq119_c seq119_d = true :=
  checkGSBool_of_shifts (by decide) (by decide) (by decide) (by decide) (by decide)
    (checkShifts4 119 seq119_a seq119_b seq119_c seq119_d checkGS_119_1 checkGS_119_2 checkGS_119_3 checkGS_119_4 rfl)

theorem exists_intHadamard_476 :
    ∃ M : Matrix (Fin 476) (Fin 476) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 119 = 476)
    (exists_intHadamard_of_checkGSBool (m := 119)
      (a := seq119_a) (b := seq119_b) (c := seq119_c) (d := seq119_d) checkGS_119)

private def seq127_a : List Bool :=
      [true, false, false, true, false, true, true, true, false, false, true, false, true,
       false, true, false, false, false, false, false, true, false, false, true, true, false,
       false, true, true, true, false, false, false, true, false, false, false, false, false,
       true, true, false, false, true, false, true, true, false, true, false, false, true,
       false, true, true, true, true, true, true, true, false, false, false, true, false, true,
       true, true, false, false, false, false, false, false, false, true, false, true, true,
       false, true, false, false, true, false, true, true, false, false, true, true, true,
       true, true, false, true, true, true, false, false, false, true, true, false, false,
       true, true, false, true, true, true, true, true, false, true, false, true, false, true,
       true, false, false, false, true, false, true, true]

private def seq127_b : List Bool :=
      [true, false, false, true, false, true, true, false, false, true, true, false, true,
       false, false, false, false, true, true, false, true, true, false, true, true, false,
       false, false, false, true, false, false, false, true, true, false, true, true, false,
       true, true, true, true, true, false, true, true, true, true, false, false, false, false,
       true, false, false, false, true, true, false, false, true, false, false, false, true,
       true, false, true, false, false, false, true, false, true, true, false, false, true,
       false, true, false, true, true, true, true, true, true, false, false, true, false, true,
       false, true, false, true, false, false, false, false, true, false, false, false, true,
       true, true, false, false, false, false, false, false, true, false, true, true, false,
       false, false, false, true, false, false, false, false]

private def seq127_c : List Bool :=
      [true, false, false, true, false, false, true, true, false, false, false, true, true,
       true, true, false, false, false, false, true, false, false, true, true, true, true,
       true, false, true, true, false, false, false, false, false, true, false, false, true,
       true, false, false, false, true, true, true, true, false, true, true, true, false, true,
       true, false, false, true, true, true, false, false, false, false, false, false, true,
       false, true, false, true, true, false, false, true, false, true, true, false, true,
       false, false, true, false, true, false, true, true, false, true, false, true, false,
       true, false, false, false, true, true, true, false, true, true, false, false, true,
       true, true, false, false, false, false, false, true, false, true, false, true, false,
       false, false, false, false, false, false, false, false, false]

private def seq127_d : List Bool :=
      [true, true, true, true, true, false, true, false, true, true, false, false, true, true,
       false, true, true, true, true, false, false, false, false, false, true, false, true,
       false, false, true, true, true, true, false, true, true, true, false, false, true,
       false, false, false, true, false, true, false, false, true, false, false, false, true,
       true, false, false, false, false, true, false, true, false, true, false, true, true,
       false, false, true, false, true, true, true, false, false, false, false, false, true,
       true, false, true, false, true, false, true, true, false, false, false, true, false,
       false, false, false, false, true, false, false, true, false, false, false, true, true,
       true, true, false, false, false, false, false, false, true, false, true, true, false,
       false, false, true, true, false, false, true, false, false]

set_option maxRecDepth 4096 in
private theorem checkGS_127_1 : checkChunk 127 seq127_a seq127_b seq127_c seq127_d 1 32 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_127_2 : checkChunk 127 seq127_a seq127_b seq127_c seq127_d 33 32 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_127_3 : checkChunk 127 seq127_a seq127_b seq127_c seq127_d 65 31 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_127_4 : checkChunk 127 seq127_a seq127_b seq127_c seq127_d 96 31 = true := by decide

set_option maxRecDepth 2048 in
private theorem checkGS_127 : checkGSBool 127 seq127_a seq127_b seq127_c seq127_d = true :=
  checkGSBool_of_shifts (by decide) (by decide) (by decide) (by decide) (by decide)
    (checkShifts4 127 seq127_a seq127_b seq127_c seq127_d checkGS_127_1 checkGS_127_2 checkGS_127_3 checkGS_127_4 rfl)

theorem exists_intHadamard_508 :
    ∃ M : Matrix (Fin 508) (Fin 508) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 127 = 508)
    (exists_intHadamard_of_checkGSBool (m := 127)
      (a := seq127_a) (b := seq127_b) (c := seq127_c) (d := seq127_d) checkGS_127)

private def seq133_a : List Bool :=
      [true, true, false, false, false, false, false, false, false, false, true, false, false,
       false, true, true, false, true, true, true, false, true, true, false, false, false,
       false, true, true, true, true, false, false, false, false, true, true, false, true,
       true, true, false, true, true, true, false, false, true, false, false, false, true,
       false, false, false, true, true, true, false, true, false, false, true, false, false,
       true, true, true, false, false, false, true, false, false, false, true, true, true,
       true, false, false, true, true, false, false, true, false, false, true, true, true,
       true, true, false, true, true, true, true, true, true, false, true, true, false, false,
       true, false, true, true, true, false, false, true, true, false, true, false, false,
       false, true, false, true, false, true, true, true, false, false, false, false, false,
       true, false]

private def seq133_b : List Bool :=
      [true, true, false, false, false, false, true, false, false, false, false, true, true,
       true, false, false, true, false, false, false, false, true, false, true, false, false,
       true, true, true, true, true, true, false, false, true, false, true, false, false,
       false, false, true, false, false, false, true, true, false, false, false, false, false,
       false, false, false, true, true, true, false, false, false, false, false, true, false,
       true, false, false, true, false, true, false, true, false, true, false, false, true,
       true, true, false, true, true, false, false, true, false, true, false, true, false,
       false, false, false, false, true, false, true, false, false, true, true, false, true,
       false, true, false, true, true, true, false, true, true, true, false, false, true,
       false, true, false, true, true, true, false, false, true, false, true, true, false,
       false, false, false]

private def seq133_c : List Bool :=
      [true, true, true, true, false, false, true, true, false, false, true, true, true, true,
       true, false, true, false, false, false, true, false, false, true, false, true, true,
       false, true, true, true, true, true, false, false, false, false, false, false, false,
       false, false, false, true, true, true, true, true, true, false, true, true, false,
       false, true, true, true, true, false, false, false, true, false, false, true, true,
       true, false, false, false, false, true, true, true, false, true, true, true, false,
       true, true, false, true, false, false, true, false, false, true, true, false, false,
       false, true, true, false, true, true, false, false, false, true, true, false, true,
       true, false, false, true, false, true, false, false, true, false, true, false, true,
       false, true, false, false, false, false, true, false, true, false, false, true, false,
       false, true]

private def seq133_d : List Bool :=
      [true, false, false, false, true, true, true, false, true, true, true, true, true, true,
       true, false, true, false, false, true, false, true, false, true, true, false, true,
       true, false, false, false, true, false, true, false, false, true, true, true, false,
       false, false, false, true, true, true, true, true, false, true, false, true, true, true,
       false, false, false, true, true, false, true, false, false, false, false, false, true,
       false, false, true, false, true, true, false, false, true, false, false, true, true,
       false, true, false, true, true, false, true, false, true, false, false, false, false,
       false, true, false, true, false, false, false, false, false, true, false, false, false,
       true, true, false, true, false, false, true, false, false, true, false, false, false,
       true, false, true, false, false, true, true, false, false, false, false, true, false,
       false]

set_option maxRecDepth 4096 in
private theorem checkGS_133_1 : checkChunk 133 seq133_a seq133_b seq133_c seq133_d 1 33 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_133_2 : checkChunk 133 seq133_a seq133_b seq133_c seq133_d 34 33 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_133_3 : checkChunk 133 seq133_a seq133_b seq133_c seq133_d 67 33 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_133_4 : checkChunk 133 seq133_a seq133_b seq133_c seq133_d 100 33 = true := by decide

set_option maxRecDepth 2048 in
private theorem checkGS_133 : checkGSBool 133 seq133_a seq133_b seq133_c seq133_d = true :=
  checkGSBool_of_shifts (by decide) (by decide) (by decide) (by decide) (by decide)
    (checkShifts4 133 seq133_a seq133_b seq133_c seq133_d checkGS_133_1 checkGS_133_2 checkGS_133_3 checkGS_133_4 rfl)

theorem exists_intHadamard_532 :
    ∃ M : Matrix (Fin 532) (Fin 532) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 133 = 532)
    (exists_intHadamard_of_checkGSBool (m := 133)
      (a := seq133_a) (b := seq133_b) (c := seq133_c) (d := seq133_d) checkGS_133)

private def seq151_a : List Bool :=
      [false, true, false, true, true, false, false, false, true, true, true, false, true,
       true, true, false, false, false, false, true, true, false, true, false, true, true,
       true, false, true, true, false, false, true, false, false, true, true, false, false,
       true, false, true, false, false, true, false, true, true, false, true, true, false,
       false, true, false, true, false, true, false, true, false, true, false, false, true,
       false, true, false, false, false, true, true, true, true, true, true, true, true, true,
       true, true, true, false, false, false, true, false, true, false, false, true, false,
       true, false, true, false, true, false, true, false, false, true, true, false, true,
       true, false, true, false, false, true, false, true, false, false, true, true, false,
       false, true, false, false, true, true, false, true, true, true, false, true, false,
       true, true, false, false, false, false, true, true, true, false, true, true, true,
       false, false, false, true, true, false, true]

private def seq151_b : List Bool :=
      [false, false, false, false, false, true, true, true, false, true, true, true, true,
       true, false, true, false, false, true, false, true, false, true, false, false, true,
       false, false, false, true, true, false, false, false, false, true, true, true, false,
       true, true, false, false, false, true, true, true, false, true, true, true, false, true,
       true, true, false, true, false, true, false, false, true, false, false, false, false,
       true, false, false, true, true, false, true, false, false, true, false, true, true,
       false, true, true, true, false, false, false, false, false, true, true, true, false,
       false, false, true, true, true, false, true, true, true, true, true, true, true, false,
       false, true, true, true, true, true, false, false, true, false, true, true, false, true,
       true, false, true, true, false, true, true, true, false, true, true, false, false, true,
       true, false, false, true, false, false, false, false, false, false, true, true, true,
       true, true, false, false]

private def seq151_c : List Bool :=
      [false, false, false, false, false, true, true, true, false, true, true, true, true,
       true, false, true, false, false, true, false, true, false, true, false, false, true,
       false, false, false, true, true, false, false, false, false, true, true, true, false,
       true, true, false, false, false, true, true, true, false, true, true, true, false, true,
       true, true, false, true, false, true, false, false, true, false, false, false, false,
       true, false, false, true, true, false, true, false, false, true, false, true, true,
       false, true, true, true, false, false, false, false, false, true, true, true, false,
       false, false, true, true, true, false, true, true, true, true, true, true, true, false,
       false, true, true, true, true, true, false, false, true, false, true, true, false, true,
       true, false, true, true, false, true, true, true, false, true, true, false, false, true,
       true, false, false, true, false, false, false, false, false, false, true, true, true,
       true, true, false, false]

private def seq151_d : List Bool :=
      [false, false, false, false, false, false, true, false, false, true, false, true, true,
       true, true, true, false, true, false, false, true, true, true, true, false, true, false,
       true, true, false, true, true, false, true, false, true, false, true, false, false,
       false, false, false, false, false, true, false, false, true, true, false, false, true,
       true, true, false, false, false, true, false, true, true, false, false, false, true,
       false, true, false, true, true, true, true, true, false, false, false, true, true, true,
       false, false, true, true, false, false, false, true, true, true, true, false, true,
       false, true, false, true, true, false, true, true, true, true, true, true, false, false,
       true, true, true, true, false, true, true, true, true, true, true, false, false, true,
       false, true, true, false, true, true, true, false, true, true, true, true, false, true,
       true, true, false, false, false, false, true, true, true, false, true, false, false,
       true, true, true]

set_option maxRecDepth 4096 in
private theorem checkGS_151_1 : checkChunk 151 seq151_a seq151_b seq151_c seq151_d 1 30 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_151_2 : checkChunk 151 seq151_a seq151_b seq151_c seq151_d 31 30 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_151_3 : checkChunk 151 seq151_a seq151_b seq151_c seq151_d 61 30 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_151_4 : checkChunk 151 seq151_a seq151_b seq151_c seq151_d 91 30 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_151_5 : checkChunk 151 seq151_a seq151_b seq151_c seq151_d 121 30 = true := by decide

set_option maxRecDepth 2048 in
private theorem checkGS_151 : checkGSBool 151 seq151_a seq151_b seq151_c seq151_d = true :=
  checkGSBool_of_shifts (by decide) (by decide) (by decide) (by decide) (by decide)
    (checkShifts5 151 seq151_a seq151_b seq151_c seq151_d
      checkGS_151_1 checkGS_151_2 checkGS_151_3 checkGS_151_4 checkGS_151_5 rfl)

theorem exists_intHadamard_604 :
    ∃ M : Matrix (Fin 604) (Fin 604) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 151 = 604)
    (exists_intHadamard_of_checkGSBool (m := 151)
      (a := seq151_a) (b := seq151_b) (c := seq151_c) (d := seq151_d) checkGS_151)

private def seq153_a : List Bool :=
      [true, true, true, false, false, false, true, false, false, true, false, false, true,
       false, true, false, true, true, true, true, false, true, false, false, true, true, true,
       false, true, false, true, true, true, false, true, true, true, false, true, true, false,
       false, false, false, false, true, true, true, false, true, true, true, true, true,
       false, true, true, true, false, true, true, true, true, true, true, true, false, true,
       false, true, true, false, true, true, false, true, true, false, false, false, true,
       false, false, false, false, false, false, true, false, true, true, true, false, false,
       false, true, true, false, true, false, false, true, true, false, false, false, true,
       true, true, true, true, true, true, false, true, true, false, true, false, true, true,
       false, true, true, true, true, true, false, false, false, false, false, true, true,
       false, false, true, true, true, true, false, true, false, true, false, true, true, true,
       false, false, false, false, false]

private def seq153_b : List Bool :=
      [true, true, false, false, false, false, false, false, true, false, true, false, false,
       false, false, false, true, true, true, true, true, true, false, true, false, true,
       false, true, false, false, true, false, true, true, false, true, true, false, false,
       true, true, true, true, false, true, true, false, false, true, true, false, true, false,
       true, false, true, false, false, true, false, false, true, false, true, true, true,
       false, false, false, true, false, false, true, true, false, false, false, true, true,
       false, false, true, true, true, true, false, false, true, true, true, true, false,
       false, true, true, false, false, false, true, false, false, true, true, false, false,
       false, false, true, false, false, true, false, false, true, false, false, true, false,
       true, false, true, false, true, true, false, false, false, true, false, true, true,
       true, true, true, false, false, true, false, true, true, false, true, false, false,
       true, false, true, false, true, false, true, true, true]

private def seq153_c : List Bool :=
      [true, true, false, false, false, false, true, true, false, false, false, false, false,
       true, false, true, true, true, true, true, true, true, false, false, true, false, true,
       true, false, false, false, false, false, true, false, true, true, false, false, true,
       false, false, false, true, false, false, false, true, true, false, false, true, false,
       true, false, true, false, true, false, true, true, false, false, false, false, true,
       true, false, false, true, false, false, true, true, true, true, true, false, false,
       false, false, false, true, false, true, false, false, true, true, true, true, true,
       true, false, false, true, false, false, false, true, true, true, true, false, false,
       false, false, true, false, true, false, true, true, true, false, true, true, true, true,
       false, true, false, true, true, false, true, false, false, true, false, true, true,
       false, true, true, true, true, false, true, true, false, true, true, true, true, true,
       false, false, true, true, true, false, true]

private def seq153_d : List Bool :=
      [true, false, false, true, true, true, true, false, false, true, false, true, false,
       false, false, false, false, false, true, false, true, false, true, false, true, true,
       true, false, false, true, true, false, true, true, false, false, true, true, false,
       false, false, false, false, false, false, false, false, true, true, true, false, false,
       false, false, false, false, false, true, false, true, true, true, false, false, true,
       false, false, false, true, false, false, true, true, false, false, true, true, false,
       false, true, false, true, true, false, true, true, true, false, true, false, true, true,
       false, false, false, true, false, true, true, true, false, false, false, true, true,
       true, false, false, true, true, true, true, true, true, false, true, true, false, true,
       false, false, true, false, false, false, true, true, false, false, false, true, true,
       true, false, false, true, false, false, false, false, true, false, false, true, false,
       true, true, false, true, false, true, false, true]

set_option maxRecDepth 4096 in
private theorem checkGS_153_1 : checkChunk 153 seq153_a seq153_b seq153_c seq153_d 1 31 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_153_2 : checkChunk 153 seq153_a seq153_b seq153_c seq153_d 32 31 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_153_3 : checkChunk 153 seq153_a seq153_b seq153_c seq153_d 63 30 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_153_4 : checkChunk 153 seq153_a seq153_b seq153_c seq153_d 93 30 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_153_5 : checkChunk 153 seq153_a seq153_b seq153_c seq153_d 123 30 = true := by decide

set_option maxRecDepth 2048 in
private theorem checkGS_153 : checkGSBool 153 seq153_a seq153_b seq153_c seq153_d = true :=
  checkGSBool_of_shifts (by decide) (by decide) (by decide) (by decide) (by decide)
    (checkShifts5 153 seq153_a seq153_b seq153_c seq153_d
      checkGS_153_1 checkGS_153_2 checkGS_153_3 checkGS_153_4 checkGS_153_5 rfl)

theorem exists_intHadamard_612 :
    ∃ M : Matrix (Fin 612) (Fin 612) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 153 = 612)
    (exists_intHadamard_of_checkGSBool (m := 153)
      (a := seq153_a) (b := seq153_b) (c := seq153_c) (d := seq153_d) checkGS_153)

private def seq163_a : List Bool :=
      [true, false, false, true, false, false, true, false, false, false, true, true, true,
       false, false, false, false, false, true, true, true, true, true, true, false, true,
       true, false, false, true, true, false, true, false, false, true, true, false, false,
       false, false, true, true, false, true, false, true, true, false, false, true, false,
       true, false, true, false, false, true, false, true, true, true, true, true, true, true,
       true, false, true, false, true, false, false, true, true, true, false, true, true, true,
       false, false, true, true, false, false, false, true, false, false, false, true, true,
       false, true, false, true, false, false, false, false, false, false, false, false, true,
       false, true, true, false, true, false, true, false, true, true, false, false, true,
       false, true, false, false, true, true, true, true, false, false, true, true, false,
       true, false, false, true, true, false, false, true, false, false, false, false, false,
       false, true, true, true, true, true, false, false, false, true, true, true, false, true,
       true, false, true, true]

private def seq163_b : List Bool :=
      [true, false, true, true, true, true, true, true, true, false, false, true, true, true,
       true, true, false, true, false, false, false, true, true, false, false, true, false,
       true, true, false, false, true, false, false, false, false, false, true, false, true,
       false, false, true, true, true, true, true, true, true, true, true, false, false, false,
       false, true, false, true, false, false, true, false, false, false, false, true, false,
       true, false, true, false, true, true, true, false, false, true, true, false, false,
       true, true, false, true, false, false, true, true, false, true, true, false, true, true,
       true, false, false, false, true, true, false, true, true, true, false, false, true,
       true, false, true, false, true, false, false, true, false, true, true, true, false,
       true, false, true, false, false, false, false, true, true, true, true, false, false,
       false, true, true, false, true, true, false, false, true, true, true, true, false, true,
       true, false, true, false, false, true, true, true, true, true, true, false, true, true,
       true, false]

private def seq163_c : List Bool :=
      [true, false, true, true, false, true, false, true, true, true, true, true, true, true,
       false, true, true, true, false, false, false, false, false, false, false, false, true,
       true, true, false, false, true, false, true, true, true, true, true, false, true, false,
       true, true, false, true, true, false, false, true, false, true, false, false, false,
       true, true, true, false, false, false, false, true, true, false, true, false, false,
       false, false, false, false, false, false, true, true, false, true, false, false, false,
       true, true, false, false, false, false, true, false, false, false, false, true, true,
       true, true, false, true, false, true, true, false, false, true, true, false, false,
       true, true, false, false, false, true, false, true, true, true, true, true, false, true,
       true, true, false, false, false, false, true, true, false, true, true, false, true,
       false, true, false, true, false, true, false, false, true, true, true, true, false,
       false, true, false, true, true, true, false, false, true, false, false, true, true,
       true, false, false, false]

private def seq163_d : List Bool :=
      [true, true, true, true, true, false, false, true, true, true, false, true, false, false,
       true, false, true, true, false, true, true, false, false, true, false, false, false,
       false, true, true, true, false, false, true, true, false, false, false, true, false,
       true, false, false, true, false, true, false, false, false, true, false, false, true,
       true, false, false, true, false, true, true, false, false, false, false, false, false,
       false, false, false, true, true, true, false, true, false, false, true, false, true,
       false, true, false, true, false, false, true, true, false, false, false, true, false,
       true, false, true, false, false, false, true, false, false, false, false, true, true,
       true, true, false, true, false, true, false, false, true, true, false, true, true,
       false, true, true, true, false, true, true, true, false, false, false, false, false,
       false, false, true, false, false, false, false, true, false, true, true, true, false,
       false, false, false, false, true, true, false, true, true, false, false, false, false,
       true, false, true, true, false, true]

set_option maxRecDepth 4096 in
private theorem checkGS_163_1 : checkChunk 163 seq163_a seq163_b seq163_c seq163_d 1 27 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_163_2 : checkChunk 163 seq163_a seq163_b seq163_c seq163_d 28 27 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_163_3 : checkChunk 163 seq163_a seq163_b seq163_c seq163_d 55 27 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_163_4 : checkChunk 163 seq163_a seq163_b seq163_c seq163_d 82 27 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_163_5 : checkChunk 163 seq163_a seq163_b seq163_c seq163_d 109 27 = true := by decide
set_option maxRecDepth 4096 in
private theorem checkGS_163_6 : checkChunk 163 seq163_a seq163_b seq163_c seq163_d 136 27 = true := by decide

set_option maxRecDepth 2048 in
private theorem checkGS_163 : checkGSBool 163 seq163_a seq163_b seq163_c seq163_d = true :=
  checkGSBool_of_shifts (by decide) (by decide) (by decide) (by decide) (by decide)
    (checkShifts6 163 seq163_a seq163_b seq163_c seq163_d
      checkGS_163_1 checkGS_163_2 checkGS_163_3 checkGS_163_4 checkGS_163_5 checkGS_163_6 rfl)

theorem exists_intHadamard_652 :
    ∃ M : Matrix (Fin 652) (Fin 652) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 163 = 652)
    (exists_intHadamard_of_checkGSBool (m := 163)
      (a := seq163_a) (b := seq163_b) (c := seq163_c) (d := seq163_d) checkGS_163)

end Hadamard.Internal
