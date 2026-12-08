import Mathlib.Tactic

namespace ArithmeticCompatibility.SumProduct

-- All variables are exact real values; h and k are changes from a known solution.
theorem reciprocal_sum (a b h k : ℝ) (hh : h ≠ 0) (hk : k ≠ 0) :
    (a+h)+(b+k) = a+b ↔ 1/h + 1/k = 0 := by
  constructor
  · intro H
    field_simp [hh,hk]
    linarith
  · intro H
    field_simp [hh,hk] at H
    linarith

theorem reciprocal_product (a b h k : ℝ) (hh : h ≠ 0) (hk : k ≠ 0) :
    (a+h)*(b+k) = a*b ↔ a/h + b/k = -1 := by
  constructor
  · intro H
    field_simp [hh,hk]
    nlinarith
  · intro H
    field_simp [hh,hk] at H
    nlinarith

def circuit (a b c d : ℝ) : Prop :=
  a+b = 12 ∧ b*c = 77 ∧ c+d = 24 ∧ d*a = 65

theorem four_knobs (a b c d : ℝ) :
    circuit a b c d ↔
    (a=5 ∧ b=7 ∧ c=11 ∧ d=13) ∨ (a=13/2 ∧ b=11/2 ∧ c=14 ∧ d=10) := by
  constructor
  · rintro ⟨hs, hp, ht, hq⟩
    have elim : 24*a*b = 77*a+65*b := by
      linear_combination -(a*b)*ht + a*hp + b*hq
    rw [show b = 12-a by linarith] at elim
    have roots : (a-5)*(2*a-13) = 0 := by
      linear_combination (-1/12 : ℝ) * elim
    rcases mul_eq_zero.mp roots with h | h
    · left
      have ha : a=5 := by linarith
      have hb : b=7 := by linarith
      rw [hb] at hp
      exact ⟨ha,hb,by linarith,by linarith⟩
    · right
      have ha : a=13/2 := by linarith
      have hb : b=11/2 := by linarith
      rw [hb] at hp
      exact ⟨ha,hb,by linarith,by linarith⟩
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) <;> norm_num [circuit]

#print axioms reciprocal_sum
#print axioms reciprocal_product
#print axioms four_knobs

end ArithmeticCompatibility.SumProduct
