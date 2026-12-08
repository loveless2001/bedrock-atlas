import Mathlib.Tactic

namespace ArithmeticCompatibility.HaiNut

variable {G : Type*} [Group G]

-- No ordering or coordinates on states. In particular G may be a permutation group.
theorem recover (a b : G) (comm : Commute a b) (rel : a^3 = b^2) :
    ∃! u : G, u^2 = a ∧ u^3 = b := by
  have sq : (b*a⁻¹)^2 = a := by
    calc
      _ = b^2*(a⁻¹)^2 := (comm.symm.inv_right).mul_pow 2
      _ = a := by rw [← rel]; group
  have cube : (b*a⁻¹)^3 = b := by
    calc
      _ = (b*a⁻¹)^2 * (b*a⁻¹) := pow_succ _ 2
      _ = a*(b*a⁻¹) := by rw [sq]
      _ = b := by rw [← mul_assoc, comm.eq]; group
  refine ⟨b*a⁻¹, ⟨sq,cube⟩, ?_⟩
  rintro v ⟨ha,hb⟩
  rw [← ha,← hb]
  group

-- A route with i net A-presses and j net B-presses, including backwards moves.
theorem route (a b u : G) (ha : u^2 = a) (hb : u^3 = b) (i j : ℤ) :
    a^i * b^j = u^((2:ℤ)*i+3*j) := by
  have ha' : u^(2:ℤ) = a := (zpow_natCast u 2).trans ha
  have hb' : u^(3:ℤ) = b := (zpow_natCast u 3).trans hb
  rw [← ha',← hb',← zpow_mul,← zpow_mul, zpow_add]

-- For every integer n, there is a route using the buttons with displacement n.
theorem all_steps (a b u : G) (ha : u^2 = a) (hb : u^3 = b) (n : ℤ) :
    a^(-n) * b^n = u^n := by
  rw [route a b u ha hb]
  congr 1
  ring

#print axioms recover
#print axioms route
#print axioms all_steps

end ArithmeticCompatibility.HaiNut
