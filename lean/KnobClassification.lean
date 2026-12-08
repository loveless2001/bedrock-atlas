import Mathlib.Tactic

namespace ArithmeticCompatibility.Knobs

variable {R : Type*} [CommRing R]

def PrimitiveSums (F : ℕ → R) : Prop :=
  ∀ a b, 1 < a → 1 < b → a.Coprime b → F (a + b) = F a + F b

theorem classify (F : ℕ → R) (hm : ∀ a b, F (a*b) = F a * F b)
    (ha : PrimitiveSums F) :
    ∃ e : R, e*e = e ∧ ∀ n : ℕ, 1 < n → F n = (n : R)*e := by
  have h5 : F 5 = F 2 + F 3 := ha 2 3 (by decide) (by decide) (by decide)
  have h7 : F 7 = F 2 + F 5 := ha 2 5 (by decide) (by decide) (by decide)
  have h4 : F 4 = F 2 * F 2 := hm 2 2
  have h8 : F 8 = F 2 * F 4 := hm 2 4
  have h9 : F 9 = F 3 * F 3 := hm 3 3
  have h34 : F 7 = F 3 + F 4 := ha 3 4 (by decide) (by decide) (by decide)
  have h35 : F 8 = F 3 + F 5 := ha 3 5 (by decide) (by decide) (by decide)
  have h27 : F 9 = F 2 + F 7 := ha 2 7 (by decide) (by decide) (by decide)
  rw [h7,h5,h4] at h34
  rw [h8,h4,h5] at h35
  rw [h9,h7,h5] at h27
  have sq : F 2 * F 2 = 2 * F 2 := by linear_combination -h34
  have cube : F 2 * (F 2 * F 2) = 4 * F 2 := by
    linear_combination (F 2 + 2) * sq
  rw [cube] at h35
  let e := F 3 - F 2
  have hx : F 2 = 2*e := by dsimp [e]; linear_combination h35
  have hy : F 3 = 3*e := by dsimp [e]; linear_combination h35
  rw [hx] at sq
  rw [hx,hy] at h27
  have idem : e*e = e := by linear_combination h27 - 2 * sq
  refine ⟨e, idem, ?_⟩
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 3
    · interval_cases n
      · simpa using hx
      · simpa using hy
    · by_cases even : 2 ∣ n
      · obtain ⟨m, rfl⟩ := even
        rw [hm, hx, ih m (by omega) (by omega), Nat.cast_mul]
        push_cast
        linear_combination (2 * (m : R)) * idem
      · have hc : Nat.Coprime 2 (n-2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        have eqn := ha 2 (n-2) (by decide) (by omega) hc
        have sum : 2+(n-2) = n := by omega
        rw [sum,hx,ih (n-2) (by omega) (by omega)] at eqn
        conv_rhs => rw [← sum, Nat.cast_add]
        push_cast
        linear_combination eqn

-- For a ring with zero divisors this includes mixtures of the two integer solutions.
def reading (e : R) (n : ℕ) : R := if n = 1 then 1 else (n : R)*e

theorem reading_mul (e : R) (he : e*e = e) (a b : ℕ) :
    reading e (a*b) = reading e a * reading e b := by
  by_cases ha : a = 1
  · simp [ha, reading]
  by_cases hb : b = 1
  · simp [hb, reading]
  have hab : a*b ≠ 1 := by simp [ha]
  simp only [reading, if_neg hab, if_neg ha, if_neg hb, Nat.cast_mul]
  linear_combination (-(a : R) * (b : R)) * he

theorem reading_sums (e : R) : PrimitiveSums (reading e) := by
  intro a b ha hb _
  simp only [reading, if_neg (show a+b ≠ 1 by omega), if_neg (show a ≠ 1 by omega),
    if_neg (show b ≠ 1 by omega), Nat.cast_add, add_mul]

#print axioms classify
#print axioms reading_mul
#print axioms reading_sums

end ArithmeticCompatibility.Knobs
