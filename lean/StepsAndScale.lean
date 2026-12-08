import Init

namespace ArithmeticCompatibility.Steps

theorem constant_step (F : Nat → Nat) (m : Nat) :
    (∀ n, F (n+1) = F n + m) ↔ ∀ n, F n = F 0 + n*m := by
  constructor
  · intro h n
    induction n with
    | zero => simp
    | succ n ih => rw [h, ih, Nat.succ_mul, Nat.add_assoc]
  · intro h n
    calc
      F (n+1) = F 0 + (n+1)*m := h _
      _ = (F 0 + n*m) + m := by rw [Nat.succ_mul, Nat.add_assoc]
      _ = F n + m := by rw [← h n]

theorem translate_then_scale (x a m : Nat) :
    m*(x+a) = m*x + m*a := Nat.mul_add _ _ _

theorem fixed_origin (F : Nat → Nat) (m : Nat) (h0 : F 0 = 0)
    (step : ∀ n, F (n+1) = F n + m) : ∀ n, F n = n*m := by
  intro n
  simpa [h0] using ((constant_step F m).mp step n)

#print axioms constant_step
#print axioms translate_then_scale
#print axioms fixed_origin

end ArithmeticCompatibility.Steps
