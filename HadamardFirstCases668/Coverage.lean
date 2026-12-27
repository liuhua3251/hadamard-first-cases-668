module

public import HadamardFirstCases668.Miyamoto
public import HadamardFirstCases668.Sequences

@[expose] public section

/-!
# Complete Coverage of All Hadamard Orders `4 * k ≤ 664` (`0 ≤ k ≤ 166`)

This module assembles the algebraic constructions from `Core.lean`, `Paley.lean`,
`Miyamoto.lean`, `GoethalsSeidel.lean`, and `Sequences.lean` to prove the existence of
Hadamard matrices for every order `4 * k` with `k ≤ 166`, establishing
`exists_realHadamard_four_mul_of_le_166`.
-/

namespace Hadamard.Internal

private theorem step_gt {k m : ℕ} (h : ¬ k ≤ m) : m + 1 ≤ k := by
  omega

private theorem leaf_eq {k c : ℕ} (hlo : c ≤ k) (hhi : k ≤ c)
    (hc : ∃ M : Matrix (Fin (4 * c)) (Fin (4 * c)) ℤ, IsIntHadamard M) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsIntHadamard M := by
  rw [Nat.le_antisymm hhi hlo]
  exact hc

private def noDivFrom (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 => (p % d != 0) && noDivFrom p (d + 1) fuel

private theorem noDivFrom_spec (p : ℕ) :
    ∀ (fuel d : ℕ), noDivFrom p d fuel = true →
      ∀ k, d ≤ k → k < d + fuel → ¬ k ∣ p
  | 0, d, _, k, hdk, hlt => by omega
  | fuel + 1, d, h, k, hdk, hlt => by
    dsimp only [noDivFrom] at h
    rw [Bool.and_eq_true] at h
    by_cases hkd : k = d
    · intro hdvd
      rw [hkd] at hdvd
      have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hne : (p % d != 0) = true := h.1
      rw [hmod] at hne
      cases hne
    · exact noDivFrom_spec p fuel (d + 1) h.2 k (by omega) (by omega)

private theorem prime_of_noDiv {p : ℕ} (hp : 2 ≤ p) (hbound : p < 26 * 26)
    (hcheck : noDivFrom p 2 24 = true) : Nat.Prime p := by
  rw [Nat.prime_def]
  refine ⟨hp, fun d hdvd => ?_⟩
  rcases hdvd with ⟨q, hq⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hq1 : q = 1
    · rw [hq1, Nat.mul_one] at hq
      exact Or.inr hq.symm
    · exfalso
      have hd2 : 2 ≤ d := by
        rcases d with _ | _ | _
        · rw [Nat.zero_mul] at hq; omega
        · exact absurd rfl hd1
        · omega
      have hq2 : 2 ≤ q := by
        rcases q with _ | _ | _
        · rw [Nat.mul_zero] at hq; omega
        · exact absurd rfl hq1
        · omega
      by_cases hd26 : d < 26
      · exact noDivFrom_spec p 24 2 hcheck d hd2 hd26 ⟨q, hq⟩
      · have hq26 : q < 26 := by
          by_contra hqge
          have hge : 26 * 26 ≤ d * q := Nat.mul_le_mul (by omega) (by omega)
          omega
        exact noDivFrom_spec p 24 2 hcheck q hq2 hq26 ⟨d, by rw [Nat.mul_comm]; exact hq⟩

theorem exists_intHadamard_8 :
    ∃ M : Matrix (Fin 8) (Fin 8) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 7 ^ 1 + 1 = 8)
    (exists_intHadamard_paleyI 7 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_12 :
    ∃ M : Matrix (Fin 12) (Fin 12) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 11 ^ 1 + 1 = 12)
    (exists_intHadamard_paleyI 11 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_16 :
    ∃ M : Matrix (Fin 16) (Fin 16) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 8 = 16)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_8)

theorem exists_intHadamard_20 :
    ∃ M : Matrix (Fin 20) (Fin 20) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 19 ^ 1 + 1 = 20)
    (exists_intHadamard_paleyI 19 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_24 :
    ∃ M : Matrix (Fin 24) (Fin 24) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 23 ^ 1 + 1 = 24)
    (exists_intHadamard_paleyI 23 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_28 :
    ∃ M : Matrix (Fin 28) (Fin 28) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 3 ^ 3 + 1 = 28)
    (exists_intHadamard_paleyI 3 3 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_32 :
    ∃ M : Matrix (Fin 32) (Fin 32) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 31 ^ 1 + 1 = 32)
    (exists_intHadamard_paleyI 31 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_36 :
    ∃ M : Matrix (Fin 36) (Fin 36) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (17 ^ 1 + 1) = 36)
    (exists_intHadamard_paleyII 17 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_40 :
    ∃ M : Matrix (Fin 40) (Fin 40) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 20 = 40)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_20)

theorem exists_intHadamard_44 :
    ∃ M : Matrix (Fin 44) (Fin 44) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 43 ^ 1 + 1 = 44)
    (exists_intHadamard_paleyI 43 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_48 :
    ∃ M : Matrix (Fin 48) (Fin 48) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 47 ^ 1 + 1 = 48)
    (exists_intHadamard_paleyI 47 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_52 :
    ∃ M : Matrix (Fin 52) (Fin 52) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (5 ^ 2 + 1) = 52)
    (exists_intHadamard_paleyII 5 2 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_56 :
    ∃ M : Matrix (Fin 56) (Fin 56) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 28 = 56)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_28)

theorem exists_intHadamard_60 :
    ∃ M : Matrix (Fin 60) (Fin 60) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 59 ^ 1 + 1 = 60)
    (exists_intHadamard_paleyI 59 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_64 :
    ∃ M : Matrix (Fin 64) (Fin 64) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 32 = 64)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_32)

theorem exists_intHadamard_68 :
    ∃ M : Matrix (Fin 68) (Fin 68) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 67 ^ 1 + 1 = 68)
    (exists_intHadamard_paleyI 67 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_72 :
    ∃ M : Matrix (Fin 72) (Fin 72) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 71 ^ 1 + 1 = 72)
    (exists_intHadamard_paleyI 71 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_76 :
    ∃ M : Matrix (Fin 76) (Fin 76) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (37 ^ 1 + 1) = 76)
    (exists_intHadamard_paleyII 37 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_80 :
    ∃ M : Matrix (Fin 80) (Fin 80) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 79 ^ 1 + 1 = 80)
    (exists_intHadamard_paleyI 79 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_84 :
    ∃ M : Matrix (Fin 84) (Fin 84) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 83 ^ 1 + 1 = 84)
    (exists_intHadamard_paleyI 83 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_88 :
    ∃ M : Matrix (Fin 88) (Fin 88) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 44 = 88)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_44)

theorem exists_intHadamard_96 :
    ∃ M : Matrix (Fin 96) (Fin 96) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 48 = 96)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_48)

theorem exists_intHadamard_100 :
    ∃ M : Matrix (Fin 100) (Fin 100) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (7 ^ 2 + 1) = 100)
    (exists_intHadamard_paleyII 7 2 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_104 :
    ∃ M : Matrix (Fin 104) (Fin 104) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 103 ^ 1 + 1 = 104)
    (exists_intHadamard_paleyI 103 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_108 :
    ∃ M : Matrix (Fin 108) (Fin 108) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 107 ^ 1 + 1 = 108)
    (exists_intHadamard_paleyI 107 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_112 :
    ∃ M : Matrix (Fin 112) (Fin 112) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 56 = 112)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_56)

theorem exists_intHadamard_116 :
    ∃ M : Matrix (Fin 116) (Fin 116) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 29 ^ 1 = 116)
    (exists_intHadamard_miyamoto 29 1 (by decide) (by decide)
      (by decide) (by decide)
      (exists_intHadamard_of_eq (by decide : 28 = 29 ^ 1 - 1)
        exists_intHadamard_28))

theorem exists_intHadamard_120 :
    ∃ M : Matrix (Fin 120) (Fin 120) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 60 = 120)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_60)

theorem exists_intHadamard_124 :
    ∃ M : Matrix (Fin 124) (Fin 124) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (61 ^ 1 + 1) = 124)
    (exists_intHadamard_paleyII 61 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_128 :
    ∃ M : Matrix (Fin 128) (Fin 128) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 127 ^ 1 + 1 = 128)
    (exists_intHadamard_paleyI 127 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_132 :
    ∃ M : Matrix (Fin 132) (Fin 132) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 131 ^ 1 + 1 = 132)
    (exists_intHadamard_paleyI 131 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_136 :
    ∃ M : Matrix (Fin 136) (Fin 136) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 68 = 136)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_68)

theorem exists_intHadamard_140 :
    ∃ M : Matrix (Fin 140) (Fin 140) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 139 ^ 1 + 1 = 140)
    (exists_intHadamard_paleyI 139 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_144 :
    ∃ M : Matrix (Fin 144) (Fin 144) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 72 = 144)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_72)

theorem exists_intHadamard_148 :
    ∃ M : Matrix (Fin 148) (Fin 148) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (73 ^ 1 + 1) = 148)
    (exists_intHadamard_paleyII 73 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_152 :
    ∃ M : Matrix (Fin 152) (Fin 152) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 151 ^ 1 + 1 = 152)
    (exists_intHadamard_paleyI 151 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_160 :
    ∃ M : Matrix (Fin 160) (Fin 160) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 80 = 160)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_80)

theorem exists_intHadamard_164 :
    ∃ M : Matrix (Fin 164) (Fin 164) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 163 ^ 1 + 1 = 164)
    (exists_intHadamard_paleyI 163 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_168 :
    ∃ M : Matrix (Fin 168) (Fin 168) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 167 ^ 1 + 1 = 168)
    (exists_intHadamard_paleyI 167 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_176 :
    ∃ M : Matrix (Fin 176) (Fin 176) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 88 = 176)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_88)

theorem exists_intHadamard_180 :
    ∃ M : Matrix (Fin 180) (Fin 180) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 179 ^ 1 + 1 = 180)
    (exists_intHadamard_paleyI 179 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_184 :
    ∃ M : Matrix (Fin 184) (Fin 184) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 92 = 184)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_92)

theorem exists_intHadamard_192 :
    ∃ M : Matrix (Fin 192) (Fin 192) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 191 ^ 1 + 1 = 192)
    (exists_intHadamard_paleyI 191 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_196 :
    ∃ M : Matrix (Fin 196) (Fin 196) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (97 ^ 1 + 1) = 196)
    (exists_intHadamard_paleyII 97 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_200 :
    ∃ M : Matrix (Fin 200) (Fin 200) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 199 ^ 1 + 1 = 200)
    (exists_intHadamard_paleyI 199 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_204 :
    ∃ M : Matrix (Fin 204) (Fin 204) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (101 ^ 1 + 1) = 204)
    (exists_intHadamard_paleyII 101 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_208 :
    ∃ M : Matrix (Fin 208) (Fin 208) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 104 = 208)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_104)

theorem exists_intHadamard_212 :
    ∃ M : Matrix (Fin 212) (Fin 212) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 211 ^ 1 + 1 = 212)
    (exists_intHadamard_paleyI 211 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_216 :
    ∃ M : Matrix (Fin 216) (Fin 216) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 108 = 216)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_108)

theorem exists_intHadamard_220 :
    ∃ M : Matrix (Fin 220) (Fin 220) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (109 ^ 1 + 1) = 220)
    (exists_intHadamard_paleyII 109 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_224 :
    ∃ M : Matrix (Fin 224) (Fin 224) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 223 ^ 1 + 1 = 224)
    (exists_intHadamard_paleyI 223 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_228 :
    ∃ M : Matrix (Fin 228) (Fin 228) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 227 ^ 1 + 1 = 228)
    (exists_intHadamard_paleyI 227 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_232 :
    ∃ M : Matrix (Fin 232) (Fin 232) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 116 = 232)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_116)

theorem exists_intHadamard_240 :
    ∃ M : Matrix (Fin 240) (Fin 240) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 239 ^ 1 + 1 = 240)
    (exists_intHadamard_paleyI 239 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_244 :
    ∃ M : Matrix (Fin 244) (Fin 244) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 3 ^ 5 + 1 = 244)
    (exists_intHadamard_paleyI 3 5 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_248 :
    ∃ M : Matrix (Fin 248) (Fin 248) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 124 = 248)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_124)

theorem exists_intHadamard_252 :
    ∃ M : Matrix (Fin 252) (Fin 252) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 251 ^ 1 + 1 = 252)
    (exists_intHadamard_paleyI 251 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_256 :
    ∃ M : Matrix (Fin 256) (Fin 256) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 128 = 256)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_128)

theorem exists_intHadamard_264 :
    ∃ M : Matrix (Fin 264) (Fin 264) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 263 ^ 1 + 1 = 264)
    (exists_intHadamard_paleyI 263 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_272 :
    ∃ M : Matrix (Fin 272) (Fin 272) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 271 ^ 1 + 1 = 272)
    (exists_intHadamard_paleyI 271 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_276 :
    ∃ M : Matrix (Fin 276) (Fin 276) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (137 ^ 1 + 1) = 276)
    (exists_intHadamard_paleyII 137 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_280 :
    ∃ M : Matrix (Fin 280) (Fin 280) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 140 = 280)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_140)

theorem exists_intHadamard_284 :
    ∃ M : Matrix (Fin 284) (Fin 284) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 283 ^ 1 + 1 = 284)
    (exists_intHadamard_paleyI 283 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_288 :
    ∃ M : Matrix (Fin 288) (Fin 288) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 144 = 288)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_144)

theorem exists_intHadamard_292 :
    ∃ M : Matrix (Fin 292) (Fin 292) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 73 ^ 1 = 292)
    (exists_intHadamard_miyamoto 73 1 (by decide) (by decide)
      (by decide) (by decide)
      (exists_intHadamard_of_eq (by decide : 72 = 73 ^ 1 - 1)
        exists_intHadamard_72))

theorem exists_intHadamard_296 :
    ∃ M : Matrix (Fin 296) (Fin 296) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 148 = 296)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_148)

theorem exists_intHadamard_300 :
    ∃ M : Matrix (Fin 300) (Fin 300) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (149 ^ 1 + 1) = 300)
    (exists_intHadamard_paleyII 149 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_304 :
    ∃ M : Matrix (Fin 304) (Fin 304) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 152 = 304)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_152)

theorem exists_intHadamard_308 :
    ∃ M : Matrix (Fin 308) (Fin 308) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 307 ^ 1 + 1 = 308)
    (exists_intHadamard_paleyI 307 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_312 :
    ∃ M : Matrix (Fin 312) (Fin 312) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 311 ^ 1 + 1 = 312)
    (exists_intHadamard_paleyI 311 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_316 :
    ∃ M : Matrix (Fin 316) (Fin 316) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (157 ^ 1 + 1) = 316)
    (exists_intHadamard_paleyII 157 1 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_320 :
    ∃ M : Matrix (Fin 320) (Fin 320) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 160 = 320)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_160)

theorem exists_intHadamard_324 :
    ∃ M : Matrix (Fin 324) (Fin 324) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 3 ^ 4 = 324)
    (exists_intHadamard_miyamoto 3 4 (by decide) (by decide)
      (by decide) (by decide)
      (exists_intHadamard_of_eq (by decide : 80 = 3 ^ 4 - 1)
        exists_intHadamard_80))

theorem exists_intHadamard_328 :
    ∃ M : Matrix (Fin 328) (Fin 328) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 164 = 328)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_164)

theorem exists_intHadamard_332 :
    ∃ M : Matrix (Fin 332) (Fin 332) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 331 ^ 1 + 1 = 332)
    (exists_intHadamard_paleyI 331 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_336 :
    ∃ M : Matrix (Fin 336) (Fin 336) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 168 = 336)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_168)

theorem exists_intHadamard_340 :
    ∃ M : Matrix (Fin 340) (Fin 340) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (13 ^ 2 + 1) = 340)
    (exists_intHadamard_paleyII 13 2 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_344 :
    ∃ M : Matrix (Fin 344) (Fin 344) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 7 ^ 3 + 1 = 344)
    (exists_intHadamard_paleyI 7 3 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_348 :
    ∃ M : Matrix (Fin 348) (Fin 348) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 347 ^ 1 + 1 = 348)
    (exists_intHadamard_paleyI 347 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_352 :
    ∃ M : Matrix (Fin 352) (Fin 352) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 176 = 352)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_176)

theorem exists_intHadamard_356 :
    ∃ M : Matrix (Fin 356) (Fin 356) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 89 ^ 1 = 356)
    (exists_intHadamard_miyamoto 89 1 (by decide) (by decide)
      (by decide) (by decide)
      (exists_intHadamard_of_eq (by decide : 88 = 89 ^ 1 - 1)
        exists_intHadamard_88))

theorem exists_intHadamard_360 :
    ∃ M : Matrix (Fin 360) (Fin 360) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 359 ^ 1 + 1 = 360)
    (exists_intHadamard_paleyI 359 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_364 :
    ∃ M : Matrix (Fin 364) (Fin 364) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (181 ^ 1 + 1) = 364)
    (exists_intHadamard_paleyII 181 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_368 :
    ∃ M : Matrix (Fin 368) (Fin 368) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 367 ^ 1 + 1 = 368)
    (exists_intHadamard_paleyI 367 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_376 :
    ∃ M : Matrix (Fin 376) (Fin 376) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 188 = 376)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_188)

theorem exists_intHadamard_380 :
    ∃ M : Matrix (Fin 380) (Fin 380) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 379 ^ 1 + 1 = 380)
    (exists_intHadamard_paleyI 379 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_384 :
    ∃ M : Matrix (Fin 384) (Fin 384) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 383 ^ 1 + 1 = 384)
    (exists_intHadamard_paleyI 383 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_388 :
    ∃ M : Matrix (Fin 388) (Fin 388) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (193 ^ 1 + 1) = 388)
    (exists_intHadamard_paleyII 193 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_392 :
    ∃ M : Matrix (Fin 392) (Fin 392) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 196 = 392)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_196)

theorem exists_intHadamard_396 :
    ∃ M : Matrix (Fin 396) (Fin 396) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (197 ^ 1 + 1) = 396)
    (exists_intHadamard_paleyII 197 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_400 :
    ∃ M : Matrix (Fin 400) (Fin 400) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 200 = 400)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_200)

theorem exists_intHadamard_404 :
    ∃ M : Matrix (Fin 404) (Fin 404) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 101 ^ 1 = 404)
    (exists_intHadamard_miyamoto 101 1 (by decide) (by decide)
      (by decide) (by decide)
      (exists_intHadamard_of_eq (by decide : 100 = 101 ^ 1 - 1)
        exists_intHadamard_100))

theorem exists_intHadamard_408 :
    ∃ M : Matrix (Fin 408) (Fin 408) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 204 = 408)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_204)

theorem exists_intHadamard_416 :
    ∃ M : Matrix (Fin 416) (Fin 416) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 208 = 416)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_208)

theorem exists_intHadamard_420 :
    ∃ M : Matrix (Fin 420) (Fin 420) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 419 ^ 1 + 1 = 420)
    (exists_intHadamard_paleyI 419 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_424 :
    ∃ M : Matrix (Fin 424) (Fin 424) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 212 = 424)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_212)

theorem exists_intHadamard_432 :
    ∃ M : Matrix (Fin 432) (Fin 432) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 431 ^ 1 + 1 = 432)
    (exists_intHadamard_paleyI 431 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_436 :
    ∃ M : Matrix (Fin 436) (Fin 436) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 109 ^ 1 = 436)
    (exists_intHadamard_miyamoto 109 1 (by decide) (by decide)
      (by decide) (by decide)
      (exists_intHadamard_of_eq (by decide : 108 = 109 ^ 1 - 1)
        exists_intHadamard_108))

theorem exists_intHadamard_440 :
    ∃ M : Matrix (Fin 440) (Fin 440) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 439 ^ 1 + 1 = 440)
    (exists_intHadamard_paleyI 439 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_444 :
    ∃ M : Matrix (Fin 444) (Fin 444) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 443 ^ 1 + 1 = 444)
    (exists_intHadamard_paleyI 443 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_448 :
    ∃ M : Matrix (Fin 448) (Fin 448) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 224 = 448)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_224)

theorem exists_intHadamard_452 :
    ∃ M : Matrix (Fin 452) (Fin 452) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 113 ^ 1 = 452)
    (exists_intHadamard_miyamoto 113 1 (by decide) (by decide)
      (by decide) (by decide)
      (exists_intHadamard_of_eq (by decide : 112 = 113 ^ 1 - 1)
        exists_intHadamard_112))

theorem exists_intHadamard_456 :
    ∃ M : Matrix (Fin 456) (Fin 456) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 228 = 456)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_228)

theorem exists_intHadamard_460 :
    ∃ M : Matrix (Fin 460) (Fin 460) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (229 ^ 1 + 1) = 460)
    (exists_intHadamard_paleyII 229 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_464 :
    ∃ M : Matrix (Fin 464) (Fin 464) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 463 ^ 1 + 1 = 464)
    (exists_intHadamard_paleyI 463 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_468 :
    ∃ M : Matrix (Fin 468) (Fin 468) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 467 ^ 1 + 1 = 468)
    (exists_intHadamard_paleyI 467 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_472 :
    ∃ M : Matrix (Fin 472) (Fin 472) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 236 = 472)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_236)

theorem exists_intHadamard_480 :
    ∃ M : Matrix (Fin 480) (Fin 480) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 479 ^ 1 + 1 = 480)
    (exists_intHadamard_paleyI 479 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_484 :
    ∃ M : Matrix (Fin 484) (Fin 484) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (241 ^ 1 + 1) = 484)
    (exists_intHadamard_paleyII 241 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_488 :
    ∃ M : Matrix (Fin 488) (Fin 488) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 487 ^ 1 + 1 = 488)
    (exists_intHadamard_paleyI 487 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_492 :
    ∃ M : Matrix (Fin 492) (Fin 492) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 491 ^ 1 + 1 = 492)
    (exists_intHadamard_paleyI 491 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_496 :
    ∃ M : Matrix (Fin 496) (Fin 496) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 248 = 496)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_248)

theorem exists_intHadamard_500 :
    ∃ M : Matrix (Fin 500) (Fin 500) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 499 ^ 1 + 1 = 500)
    (exists_intHadamard_paleyI 499 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_504 :
    ∃ M : Matrix (Fin 504) (Fin 504) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 503 ^ 1 + 1 = 504)
    (exists_intHadamard_paleyI 503 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_512 :
    ∃ M : Matrix (Fin 512) (Fin 512) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 256 = 512)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_256)

theorem exists_intHadamard_516 :
    ∃ M : Matrix (Fin 516) (Fin 516) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (257 ^ 1 + 1) = 516)
    (exists_intHadamard_paleyII 257 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_520 :
    ∃ M : Matrix (Fin 520) (Fin 520) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 260 = 520)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_260)

theorem exists_intHadamard_524 :
    ∃ M : Matrix (Fin 524) (Fin 524) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 523 ^ 1 + 1 = 524)
    (exists_intHadamard_paleyI 523 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_528 :
    ∃ M : Matrix (Fin 528) (Fin 528) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 264 = 528)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_264)

theorem exists_intHadamard_536 :
    ∃ M : Matrix (Fin 536) (Fin 536) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 268 = 536)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_268)

theorem exists_intHadamard_540 :
    ∃ M : Matrix (Fin 540) (Fin 540) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (269 ^ 1 + 1) = 540)
    (exists_intHadamard_paleyII 269 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_544 :
    ∃ M : Matrix (Fin 544) (Fin 544) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 272 = 544)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_272)

theorem exists_intHadamard_548 :
    ∃ M : Matrix (Fin 548) (Fin 548) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 547 ^ 1 + 1 = 548)
    (exists_intHadamard_paleyI 547 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_552 :
    ∃ M : Matrix (Fin 552) (Fin 552) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 276 = 552)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_276)

theorem exists_intHadamard_556 :
    ∃ M : Matrix (Fin 556) (Fin 556) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (277 ^ 1 + 1) = 556)
    (exists_intHadamard_paleyII 277 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_560 :
    ∃ M : Matrix (Fin 560) (Fin 560) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 280 = 560)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_280)

theorem exists_intHadamard_564 :
    ∃ M : Matrix (Fin 564) (Fin 564) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 563 ^ 1 + 1 = 564)
    (exists_intHadamard_paleyI 563 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_568 :
    ∃ M : Matrix (Fin 568) (Fin 568) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 284 = 568)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_284)

theorem exists_intHadamard_572 :
    ∃ M : Matrix (Fin 572) (Fin 572) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 571 ^ 1 + 1 = 572)
    (exists_intHadamard_paleyI 571 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_576 :
    ∃ M : Matrix (Fin 576) (Fin 576) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 288 = 576)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_288)

theorem exists_intHadamard_580 :
    ∃ M : Matrix (Fin 580) (Fin 580) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (17 ^ 2 + 1) = 580)
    (exists_intHadamard_paleyII 17 2 (by decide) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_584 :
    ∃ M : Matrix (Fin 584) (Fin 584) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 292 = 584)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_292)

theorem exists_intHadamard_588 :
    ∃ M : Matrix (Fin 588) (Fin 588) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 587 ^ 1 + 1 = 588)
    (exists_intHadamard_paleyI 587 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_592 :
    ∃ M : Matrix (Fin 592) (Fin 592) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 296 = 592)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_296)

theorem exists_intHadamard_596 :
    ∃ M : Matrix (Fin 596) (Fin 596) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 4 * 149 ^ 1 = 596)
    (exists_intHadamard_miyamoto 149 1 (by decide) (by decide)
      (by decide) (by decide)
      (exists_intHadamard_of_eq (by decide : 148 = 149 ^ 1 - 1)
        exists_intHadamard_148))

theorem exists_intHadamard_600 :
    ∃ M : Matrix (Fin 600) (Fin 600) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 599 ^ 1 + 1 = 600)
    (exists_intHadamard_paleyI 599 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_608 :
    ∃ M : Matrix (Fin 608) (Fin 608) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 607 ^ 1 + 1 = 608)
    (exists_intHadamard_paleyI 607 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_616 :
    ∃ M : Matrix (Fin 616) (Fin 616) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 308 = 616)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_308)

theorem exists_intHadamard_620 :
    ∃ M : Matrix (Fin 620) (Fin 620) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 619 ^ 1 + 1 = 620)
    (exists_intHadamard_paleyI 619 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_624 :
    ∃ M : Matrix (Fin 624) (Fin 624) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 312 = 624)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_312)

theorem exists_intHadamard_628 :
    ∃ M : Matrix (Fin 628) (Fin 628) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (313 ^ 1 + 1) = 628)
    (exists_intHadamard_paleyII 313 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_632 :
    ∃ M : Matrix (Fin 632) (Fin 632) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 631 ^ 1 + 1 = 632)
    (exists_intHadamard_paleyI 631 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_636 :
    ∃ M : Matrix (Fin 636) (Fin 636) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * (317 ^ 1 + 1) = 636)
    (exists_intHadamard_paleyII 317 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_640 :
    ∃ M : Matrix (Fin 640) (Fin 640) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 320 = 640)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_320)

theorem exists_intHadamard_644 :
    ∃ M : Matrix (Fin 644) (Fin 644) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 643 ^ 1 + 1 = 644)
    (exists_intHadamard_paleyI 643 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_648 :
    ∃ M : Matrix (Fin 648) (Fin 648) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 647 ^ 1 + 1 = 648)
    (exists_intHadamard_paleyI 647 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_656 :
    ∃ M : Matrix (Fin 656) (Fin 656) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 328 = 656)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_328)

theorem exists_intHadamard_660 :
    ∃ M : Matrix (Fin 660) (Fin 660) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 659 ^ 1 + 1 = 660)
    (exists_intHadamard_paleyI 659 1 (prime_of_noDiv (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide))

theorem exists_intHadamard_664 :
    ∃ M : Matrix (Fin 664) (Fin 664) ℤ, IsIntHadamard M :=
  exists_intHadamard_of_eq (by decide : 2 * 332 = 664)
    (exists_intHadamard_mul exists_intHadamard_two exists_intHadamard_332)

private theorem exists_intHadamard_range_0 {k : ℕ} (hlo : 0 ≤ k) (hhi : k ≤ 41) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsIntHadamard M :=
  if h_0_41 : k ≤ 20 then
    if h_0_20 : k ≤ 10 then
      if h_0_10 : k ≤ 5 then
        if h_0_5 : k ≤ 2 then
          if h_0_2 : k ≤ 1 then
            if h_0_1 : k ≤ 0 then
              leaf_eq hlo h_0_1 exists_intHadamard_zero
            else
              leaf_eq (step_gt h_0_1) h_0_2 exists_intHadamard_four
          else
            leaf_eq (step_gt h_0_2) h_0_5 exists_intHadamard_8
        else
          if h_3_5 : k ≤ 4 then
            if h_3_4 : k ≤ 3 then
              leaf_eq (step_gt h_0_5) h_3_4 exists_intHadamard_12
            else
              leaf_eq (step_gt h_3_4) h_3_5 exists_intHadamard_16
          else
            leaf_eq (step_gt h_3_5) h_0_10 exists_intHadamard_20
      else
        if h_6_10 : k ≤ 8 then
          if h_6_8 : k ≤ 7 then
            if h_6_7 : k ≤ 6 then
              leaf_eq (step_gt h_0_10) h_6_7 exists_intHadamard_24
            else
              leaf_eq (step_gt h_6_7) h_6_8 exists_intHadamard_28
          else
            leaf_eq (step_gt h_6_8) h_6_10 exists_intHadamard_32
        else
          if h_9_10 : k ≤ 9 then
            leaf_eq (step_gt h_6_10) h_9_10 exists_intHadamard_36
          else
            leaf_eq (step_gt h_9_10) h_0_20 exists_intHadamard_40
    else
      if h_11_20 : k ≤ 15 then
        if h_11_15 : k ≤ 13 then
          if h_11_13 : k ≤ 12 then
            if h_11_12 : k ≤ 11 then
              leaf_eq (step_gt h_0_20) h_11_12 exists_intHadamard_44
            else
              leaf_eq (step_gt h_11_12) h_11_13 exists_intHadamard_48
          else
            leaf_eq (step_gt h_11_13) h_11_15 exists_intHadamard_52
        else
          if h_14_15 : k ≤ 14 then
            leaf_eq (step_gt h_11_15) h_14_15 exists_intHadamard_56
          else
            leaf_eq (step_gt h_14_15) h_11_20 exists_intHadamard_60
      else
        if h_16_20 : k ≤ 18 then
          if h_16_18 : k ≤ 17 then
            if h_16_17 : k ≤ 16 then
              leaf_eq (step_gt h_11_20) h_16_17 exists_intHadamard_64
            else
              leaf_eq (step_gt h_16_17) h_16_18 exists_intHadamard_68
          else
            leaf_eq (step_gt h_16_18) h_16_20 exists_intHadamard_72
        else
          if h_19_20 : k ≤ 19 then
            leaf_eq (step_gt h_16_20) h_19_20 exists_intHadamard_76
          else
            leaf_eq (step_gt h_19_20) h_0_41 exists_intHadamard_80
  else
    if h_21_41 : k ≤ 31 then
      if h_21_31 : k ≤ 26 then
        if h_21_26 : k ≤ 23 then
          if h_21_23 : k ≤ 22 then
            if h_21_22 : k ≤ 21 then
              leaf_eq (step_gt h_0_41) h_21_22 exists_intHadamard_84
            else
              leaf_eq (step_gt h_21_22) h_21_23 exists_intHadamard_88
          else
            leaf_eq (step_gt h_21_23) h_21_26 exists_intHadamard_92
        else
          if h_24_26 : k ≤ 25 then
            if h_24_25 : k ≤ 24 then
              leaf_eq (step_gt h_21_26) h_24_25 exists_intHadamard_96
            else
              leaf_eq (step_gt h_24_25) h_24_26 exists_intHadamard_100
          else
            leaf_eq (step_gt h_24_26) h_21_31 exists_intHadamard_104
      else
        if h_27_31 : k ≤ 29 then
          if h_27_29 : k ≤ 28 then
            if h_27_28 : k ≤ 27 then
              leaf_eq (step_gt h_21_31) h_27_28 exists_intHadamard_108
            else
              leaf_eq (step_gt h_27_28) h_27_29 exists_intHadamard_112
          else
            leaf_eq (step_gt h_27_29) h_27_31 exists_intHadamard_116
        else
          if h_30_31 : k ≤ 30 then
            leaf_eq (step_gt h_27_31) h_30_31 exists_intHadamard_120
          else
            leaf_eq (step_gt h_30_31) h_21_41 exists_intHadamard_124
    else
      if h_32_41 : k ≤ 36 then
        if h_32_36 : k ≤ 34 then
          if h_32_34 : k ≤ 33 then
            if h_32_33 : k ≤ 32 then
              leaf_eq (step_gt h_21_41) h_32_33 exists_intHadamard_128
            else
              leaf_eq (step_gt h_32_33) h_32_34 exists_intHadamard_132
          else
            leaf_eq (step_gt h_32_34) h_32_36 exists_intHadamard_136
        else
          if h_35_36 : k ≤ 35 then
            leaf_eq (step_gt h_32_36) h_35_36 exists_intHadamard_140
          else
            leaf_eq (step_gt h_35_36) h_32_41 exists_intHadamard_144
      else
        if h_37_41 : k ≤ 39 then
          if h_37_39 : k ≤ 38 then
            if h_37_38 : k ≤ 37 then
              leaf_eq (step_gt h_32_41) h_37_38 exists_intHadamard_148
            else
              leaf_eq (step_gt h_37_38) h_37_39 exists_intHadamard_152
          else
            leaf_eq (step_gt h_37_39) h_37_41 exists_intHadamard_156
        else
          if h_40_41 : k ≤ 40 then
            leaf_eq (step_gt h_37_41) h_40_41 exists_intHadamard_160
          else
            leaf_eq (step_gt h_40_41) hhi exists_intHadamard_164

private theorem exists_intHadamard_range_1 {k : ℕ} (hlo : 42 ≤ k) (hhi : k ≤ 83) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsIntHadamard M :=
  if h_42_83 : k ≤ 62 then
    if h_42_62 : k ≤ 52 then
      if h_42_52 : k ≤ 47 then
        if h_42_47 : k ≤ 44 then
          if h_42_44 : k ≤ 43 then
            if h_42_43 : k ≤ 42 then
              leaf_eq hlo h_42_43 exists_intHadamard_168
            else
              leaf_eq (step_gt h_42_43) h_42_44 exists_intHadamard_172
          else
            leaf_eq (step_gt h_42_44) h_42_47 exists_intHadamard_176
        else
          if h_45_47 : k ≤ 46 then
            if h_45_46 : k ≤ 45 then
              leaf_eq (step_gt h_42_47) h_45_46 exists_intHadamard_180
            else
              leaf_eq (step_gt h_45_46) h_45_47 exists_intHadamard_184
          else
            leaf_eq (step_gt h_45_47) h_42_52 exists_intHadamard_188
      else
        if h_48_52 : k ≤ 50 then
          if h_48_50 : k ≤ 49 then
            if h_48_49 : k ≤ 48 then
              leaf_eq (step_gt h_42_52) h_48_49 exists_intHadamard_192
            else
              leaf_eq (step_gt h_48_49) h_48_50 exists_intHadamard_196
          else
            leaf_eq (step_gt h_48_50) h_48_52 exists_intHadamard_200
        else
          if h_51_52 : k ≤ 51 then
            leaf_eq (step_gt h_48_52) h_51_52 exists_intHadamard_204
          else
            leaf_eq (step_gt h_51_52) h_42_62 exists_intHadamard_208
    else
      if h_53_62 : k ≤ 57 then
        if h_53_57 : k ≤ 55 then
          if h_53_55 : k ≤ 54 then
            if h_53_54 : k ≤ 53 then
              leaf_eq (step_gt h_42_62) h_53_54 exists_intHadamard_212
            else
              leaf_eq (step_gt h_53_54) h_53_55 exists_intHadamard_216
          else
            leaf_eq (step_gt h_53_55) h_53_57 exists_intHadamard_220
        else
          if h_56_57 : k ≤ 56 then
            leaf_eq (step_gt h_53_57) h_56_57 exists_intHadamard_224
          else
            leaf_eq (step_gt h_56_57) h_53_62 exists_intHadamard_228
      else
        if h_58_62 : k ≤ 60 then
          if h_58_60 : k ≤ 59 then
            if h_58_59 : k ≤ 58 then
              leaf_eq (step_gt h_53_62) h_58_59 exists_intHadamard_232
            else
              leaf_eq (step_gt h_58_59) h_58_60 exists_intHadamard_236
          else
            leaf_eq (step_gt h_58_60) h_58_62 exists_intHadamard_240
        else
          if h_61_62 : k ≤ 61 then
            leaf_eq (step_gt h_58_62) h_61_62 exists_intHadamard_244
          else
            leaf_eq (step_gt h_61_62) h_42_83 exists_intHadamard_248
  else
    if h_63_83 : k ≤ 73 then
      if h_63_73 : k ≤ 68 then
        if h_63_68 : k ≤ 65 then
          if h_63_65 : k ≤ 64 then
            if h_63_64 : k ≤ 63 then
              leaf_eq (step_gt h_42_83) h_63_64 exists_intHadamard_252
            else
              leaf_eq (step_gt h_63_64) h_63_65 exists_intHadamard_256
          else
            leaf_eq (step_gt h_63_65) h_63_68 exists_intHadamard_260
        else
          if h_66_68 : k ≤ 67 then
            if h_66_67 : k ≤ 66 then
              leaf_eq (step_gt h_63_68) h_66_67 exists_intHadamard_264
            else
              leaf_eq (step_gt h_66_67) h_66_68 exists_intHadamard_268
          else
            leaf_eq (step_gt h_66_68) h_63_73 exists_intHadamard_272
      else
        if h_69_73 : k ≤ 71 then
          if h_69_71 : k ≤ 70 then
            if h_69_70 : k ≤ 69 then
              leaf_eq (step_gt h_63_73) h_69_70 exists_intHadamard_276
            else
              leaf_eq (step_gt h_69_70) h_69_71 exists_intHadamard_280
          else
            leaf_eq (step_gt h_69_71) h_69_73 exists_intHadamard_284
        else
          if h_72_73 : k ≤ 72 then
            leaf_eq (step_gt h_69_73) h_72_73 exists_intHadamard_288
          else
            leaf_eq (step_gt h_72_73) h_63_83 exists_intHadamard_292
    else
      if h_74_83 : k ≤ 78 then
        if h_74_78 : k ≤ 76 then
          if h_74_76 : k ≤ 75 then
            if h_74_75 : k ≤ 74 then
              leaf_eq (step_gt h_63_83) h_74_75 exists_intHadamard_296
            else
              leaf_eq (step_gt h_74_75) h_74_76 exists_intHadamard_300
          else
            leaf_eq (step_gt h_74_76) h_74_78 exists_intHadamard_304
        else
          if h_77_78 : k ≤ 77 then
            leaf_eq (step_gt h_74_78) h_77_78 exists_intHadamard_308
          else
            leaf_eq (step_gt h_77_78) h_74_83 exists_intHadamard_312
      else
        if h_79_83 : k ≤ 81 then
          if h_79_81 : k ≤ 80 then
            if h_79_80 : k ≤ 79 then
              leaf_eq (step_gt h_74_83) h_79_80 exists_intHadamard_316
            else
              leaf_eq (step_gt h_79_80) h_79_81 exists_intHadamard_320
          else
            leaf_eq (step_gt h_79_81) h_79_83 exists_intHadamard_324
        else
          if h_82_83 : k ≤ 82 then
            leaf_eq (step_gt h_79_83) h_82_83 exists_intHadamard_328
          else
            leaf_eq (step_gt h_82_83) hhi exists_intHadamard_332

private theorem exists_intHadamard_range_2 {k : ℕ} (hlo : 84 ≤ k) (hhi : k ≤ 125) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsIntHadamard M :=
  if h_84_125 : k ≤ 104 then
    if h_84_104 : k ≤ 94 then
      if h_84_94 : k ≤ 89 then
        if h_84_89 : k ≤ 86 then
          if h_84_86 : k ≤ 85 then
            if h_84_85 : k ≤ 84 then
              leaf_eq hlo h_84_85 exists_intHadamard_336
            else
              leaf_eq (step_gt h_84_85) h_84_86 exists_intHadamard_340
          else
            leaf_eq (step_gt h_84_86) h_84_89 exists_intHadamard_344
        else
          if h_87_89 : k ≤ 88 then
            if h_87_88 : k ≤ 87 then
              leaf_eq (step_gt h_84_89) h_87_88 exists_intHadamard_348
            else
              leaf_eq (step_gt h_87_88) h_87_89 exists_intHadamard_352
          else
            leaf_eq (step_gt h_87_89) h_84_94 exists_intHadamard_356
      else
        if h_90_94 : k ≤ 92 then
          if h_90_92 : k ≤ 91 then
            if h_90_91 : k ≤ 90 then
              leaf_eq (step_gt h_84_94) h_90_91 exists_intHadamard_360
            else
              leaf_eq (step_gt h_90_91) h_90_92 exists_intHadamard_364
          else
            leaf_eq (step_gt h_90_92) h_90_94 exists_intHadamard_368
        else
          if h_93_94 : k ≤ 93 then
            leaf_eq (step_gt h_90_94) h_93_94 exists_intHadamard_372
          else
            leaf_eq (step_gt h_93_94) h_84_104 exists_intHadamard_376
    else
      if h_95_104 : k ≤ 99 then
        if h_95_99 : k ≤ 97 then
          if h_95_97 : k ≤ 96 then
            if h_95_96 : k ≤ 95 then
              leaf_eq (step_gt h_84_104) h_95_96 exists_intHadamard_380
            else
              leaf_eq (step_gt h_95_96) h_95_97 exists_intHadamard_384
          else
            leaf_eq (step_gt h_95_97) h_95_99 exists_intHadamard_388
        else
          if h_98_99 : k ≤ 98 then
            leaf_eq (step_gt h_95_99) h_98_99 exists_intHadamard_392
          else
            leaf_eq (step_gt h_98_99) h_95_104 exists_intHadamard_396
      else
        if h_100_104 : k ≤ 102 then
          if h_100_102 : k ≤ 101 then
            if h_100_101 : k ≤ 100 then
              leaf_eq (step_gt h_95_104) h_100_101 exists_intHadamard_400
            else
              leaf_eq (step_gt h_100_101) h_100_102 exists_intHadamard_404
          else
            leaf_eq (step_gt h_100_102) h_100_104 exists_intHadamard_408
        else
          if h_103_104 : k ≤ 103 then
            leaf_eq (step_gt h_100_104) h_103_104 exists_intHadamard_412
          else
            leaf_eq (step_gt h_103_104) h_84_125 exists_intHadamard_416
  else
    if h_105_125 : k ≤ 115 then
      if h_105_115 : k ≤ 110 then
        if h_105_110 : k ≤ 107 then
          if h_105_107 : k ≤ 106 then
            if h_105_106 : k ≤ 105 then
              leaf_eq (step_gt h_84_125) h_105_106 exists_intHadamard_420
            else
              leaf_eq (step_gt h_105_106) h_105_107 exists_intHadamard_424
          else
            leaf_eq (step_gt h_105_107) h_105_110 exists_intHadamard_428
        else
          if h_108_110 : k ≤ 109 then
            if h_108_109 : k ≤ 108 then
              leaf_eq (step_gt h_105_110) h_108_109 exists_intHadamard_432
            else
              leaf_eq (step_gt h_108_109) h_108_110 exists_intHadamard_436
          else
            leaf_eq (step_gt h_108_110) h_105_115 exists_intHadamard_440
      else
        if h_111_115 : k ≤ 113 then
          if h_111_113 : k ≤ 112 then
            if h_111_112 : k ≤ 111 then
              leaf_eq (step_gt h_105_115) h_111_112 exists_intHadamard_444
            else
              leaf_eq (step_gt h_111_112) h_111_113 exists_intHadamard_448
          else
            leaf_eq (step_gt h_111_113) h_111_115 exists_intHadamard_452
        else
          if h_114_115 : k ≤ 114 then
            leaf_eq (step_gt h_111_115) h_114_115 exists_intHadamard_456
          else
            leaf_eq (step_gt h_114_115) h_105_125 exists_intHadamard_460
    else
      if h_116_125 : k ≤ 120 then
        if h_116_120 : k ≤ 118 then
          if h_116_118 : k ≤ 117 then
            if h_116_117 : k ≤ 116 then
              leaf_eq (step_gt h_105_125) h_116_117 exists_intHadamard_464
            else
              leaf_eq (step_gt h_116_117) h_116_118 exists_intHadamard_468
          else
            leaf_eq (step_gt h_116_118) h_116_120 exists_intHadamard_472
        else
          if h_119_120 : k ≤ 119 then
            leaf_eq (step_gt h_116_120) h_119_120 exists_intHadamard_476
          else
            leaf_eq (step_gt h_119_120) h_116_125 exists_intHadamard_480
      else
        if h_121_125 : k ≤ 123 then
          if h_121_123 : k ≤ 122 then
            if h_121_122 : k ≤ 121 then
              leaf_eq (step_gt h_116_125) h_121_122 exists_intHadamard_484
            else
              leaf_eq (step_gt h_121_122) h_121_123 exists_intHadamard_488
          else
            leaf_eq (step_gt h_121_123) h_121_125 exists_intHadamard_492
        else
          if h_124_125 : k ≤ 124 then
            leaf_eq (step_gt h_121_125) h_124_125 exists_intHadamard_496
          else
            leaf_eq (step_gt h_124_125) hhi exists_intHadamard_500

private theorem exists_intHadamard_range_3 {k : ℕ} (hlo : 126 ≤ k) (hhi : k ≤ 166) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsIntHadamard M :=
  if h_126_166 : k ≤ 146 then
    if h_126_146 : k ≤ 136 then
      if h_126_136 : k ≤ 131 then
        if h_126_131 : k ≤ 128 then
          if h_126_128 : k ≤ 127 then
            if h_126_127 : k ≤ 126 then
              leaf_eq hlo h_126_127 exists_intHadamard_504
            else
              leaf_eq (step_gt h_126_127) h_126_128 exists_intHadamard_508
          else
            leaf_eq (step_gt h_126_128) h_126_131 exists_intHadamard_512
        else
          if h_129_131 : k ≤ 130 then
            if h_129_130 : k ≤ 129 then
              leaf_eq (step_gt h_126_131) h_129_130 exists_intHadamard_516
            else
              leaf_eq (step_gt h_129_130) h_129_131 exists_intHadamard_520
          else
            leaf_eq (step_gt h_129_131) h_126_136 exists_intHadamard_524
      else
        if h_132_136 : k ≤ 134 then
          if h_132_134 : k ≤ 133 then
            if h_132_133 : k ≤ 132 then
              leaf_eq (step_gt h_126_136) h_132_133 exists_intHadamard_528
            else
              leaf_eq (step_gt h_132_133) h_132_134 exists_intHadamard_532
          else
            leaf_eq (step_gt h_132_134) h_132_136 exists_intHadamard_536
        else
          if h_135_136 : k ≤ 135 then
            leaf_eq (step_gt h_132_136) h_135_136 exists_intHadamard_540
          else
            leaf_eq (step_gt h_135_136) h_126_146 exists_intHadamard_544
    else
      if h_137_146 : k ≤ 141 then
        if h_137_141 : k ≤ 139 then
          if h_137_139 : k ≤ 138 then
            if h_137_138 : k ≤ 137 then
              leaf_eq (step_gt h_126_146) h_137_138 exists_intHadamard_548
            else
              leaf_eq (step_gt h_137_138) h_137_139 exists_intHadamard_552
          else
            leaf_eq (step_gt h_137_139) h_137_141 exists_intHadamard_556
        else
          if h_140_141 : k ≤ 140 then
            leaf_eq (step_gt h_137_141) h_140_141 exists_intHadamard_560
          else
            leaf_eq (step_gt h_140_141) h_137_146 exists_intHadamard_564
      else
        if h_142_146 : k ≤ 144 then
          if h_142_144 : k ≤ 143 then
            if h_142_143 : k ≤ 142 then
              leaf_eq (step_gt h_137_146) h_142_143 exists_intHadamard_568
            else
              leaf_eq (step_gt h_142_143) h_142_144 exists_intHadamard_572
          else
            leaf_eq (step_gt h_142_144) h_142_146 exists_intHadamard_576
        else
          if h_145_146 : k ≤ 145 then
            leaf_eq (step_gt h_142_146) h_145_146 exists_intHadamard_580
          else
            leaf_eq (step_gt h_145_146) h_126_166 exists_intHadamard_584
  else
    if h_147_166 : k ≤ 156 then
      if h_147_156 : k ≤ 151 then
        if h_147_151 : k ≤ 149 then
          if h_147_149 : k ≤ 148 then
            if h_147_148 : k ≤ 147 then
              leaf_eq (step_gt h_126_166) h_147_148 exists_intHadamard_588
            else
              leaf_eq (step_gt h_147_148) h_147_149 exists_intHadamard_592
          else
            leaf_eq (step_gt h_147_149) h_147_151 exists_intHadamard_596
        else
          if h_150_151 : k ≤ 150 then
            leaf_eq (step_gt h_147_151) h_150_151 exists_intHadamard_600
          else
            leaf_eq (step_gt h_150_151) h_147_156 exists_intHadamard_604
      else
        if h_152_156 : k ≤ 154 then
          if h_152_154 : k ≤ 153 then
            if h_152_153 : k ≤ 152 then
              leaf_eq (step_gt h_147_156) h_152_153 exists_intHadamard_608
            else
              leaf_eq (step_gt h_152_153) h_152_154 exists_intHadamard_612
          else
            leaf_eq (step_gt h_152_154) h_152_156 exists_intHadamard_616
        else
          if h_155_156 : k ≤ 155 then
            leaf_eq (step_gt h_152_156) h_155_156 exists_intHadamard_620
          else
            leaf_eq (step_gt h_155_156) h_147_166 exists_intHadamard_624
    else
      if h_157_166 : k ≤ 161 then
        if h_157_161 : k ≤ 159 then
          if h_157_159 : k ≤ 158 then
            if h_157_158 : k ≤ 157 then
              leaf_eq (step_gt h_147_166) h_157_158 exists_intHadamard_628
            else
              leaf_eq (step_gt h_157_158) h_157_159 exists_intHadamard_632
          else
            leaf_eq (step_gt h_157_159) h_157_161 exists_intHadamard_636
        else
          if h_160_161 : k ≤ 160 then
            leaf_eq (step_gt h_157_161) h_160_161 exists_intHadamard_640
          else
            leaf_eq (step_gt h_160_161) h_157_166 exists_intHadamard_644
      else
        if h_162_166 : k ≤ 164 then
          if h_162_164 : k ≤ 163 then
            if h_162_163 : k ≤ 162 then
              leaf_eq (step_gt h_157_166) h_162_163 exists_intHadamard_648
            else
              leaf_eq (step_gt h_162_163) h_162_164 exists_intHadamard_652
          else
            leaf_eq (step_gt h_162_164) h_162_166 exists_intHadamard_656
        else
          if h_165_166 : k ≤ 165 then
            leaf_eq (step_gt h_162_166) h_165_166 exists_intHadamard_660
          else
            leaf_eq (step_gt h_165_166) hhi exists_intHadamard_664

/-- Every order `4 * k` with `k ≤ 166` admits an integer Hadamard matrix. -/
theorem exists_intHadamard_four_mul_of_le_166 {k : ℕ} (hk : k ≤ 166) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℤ, IsIntHadamard M :=
  if h1 : k ≤ 83 then
    if h0 : k ≤ 41 then
      exists_intHadamard_range_0 (Nat.zero_le k) h0
    else
      exists_intHadamard_range_1 (step_gt h0) h1
  else
    if h2 : k ≤ 125 then
      exists_intHadamard_range_2 (step_gt h1) h2
    else
      exists_intHadamard_range_3 (step_gt h2) hk

/-- Every order `4 * k` with `k ≤ 166` admits a real Hadamard matrix achieving
`|det M| = (4 * k) ^ ((4 * k) / 2)`. -/
theorem exists_realHadamard_four_mul_of_le_166 {k : ℕ} (hk : k ≤ 166) :
    ∃ M : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ,
      (∀ (i j : Fin (4 * k)), M i j ∈ ({1, -1} : Finset ℝ)) ∧
      |M.det| = ((4 * k : ℕ) : ℝ) ^ (((4 * k : ℕ) : ℝ) / 2) := by
  rcases exists_intHadamard_four_mul_of_le_166 hk with ⟨M, hM⟩
  exact hM.toRealHadamard

end Hadamard.Internal
