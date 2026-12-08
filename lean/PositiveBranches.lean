import Mathlib.Tactic

namespace ArithmeticCompatibility.PositiveBranches

variable {R : Type*} [CommRing R]

-- x,u,v are the readings of 2,3,5. Multiplicativity fixes 8,15,16.
def systemA (x u v : R) : Prop :=
  x = 2 ∧ u+v = x^3 ∧ 1+u*v = x^4

theorem normal_form (x u v : R) :
    systemA x u v ↔ x = 2 ∧ v = 8-u ∧ (u-3)*(u-5) = 0 := by
  constructor
  · rintro ⟨rfl, hs, hp⟩
    norm_num at hs hp
    have hv : v = 8-u := by linear_combination hs
    rw [hv] at hp
    exact ⟨rfl,hv,by linear_combination -hp⟩
  · rintro ⟨rfl,rfl,hp⟩
    exact ⟨rfl,by ring,by linear_combination -hp⟩

theorem exact_branches (x u v : ℝ) :
    systemA x u v ↔ x = 2 ∧ ((u=3 ∧ v=5) ∨ (u=5 ∧ v=3)) := by
  rw [normal_form]
  constructor
  · rintro ⟨rfl,rfl,h⟩
    refine ⟨rfl, ?_⟩
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl ⟨by linarith,by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
  · rintro ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> norm_num

theorem extra_relation (x u v : ℝ) :
    (systemA x u v ∧ x+u=v) ↔ (x=2 ∧ u=3 ∧ v=5) := by
  rw [exact_branches]
  constructor
  · rintro ⟨⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩,h⟩ <;> norm_num at *
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

def residual (x : ℤ) := (x-3)*(x-5)

-- A candidate y = x + m*h has the same lower digits as x.
theorem next_digit {p m x h s : ℤ} (hm : m ≠ 0) (hpm : p ∣ m)
    (hx : residual x = m*s) :
    m*p ∣ residual (x+m*h) ↔ p ∣ s+(2*x-8)*h := by
  obtain ⟨k,hk⟩ := hpm
  have expansion : residual (x+m*h) = m*(s+(2*x-8)*h) + m*m*h^2 := by
    unfold residual at *
    linear_combination hx
  rw [expansion]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w-k*h^2, ?_⟩
    apply mul_left_cancel₀ hm
    calc
      _ = m*p*w-m*m*h^2 := by linear_combination hw
      _ = _ := by rw [hk]; ring
  · rintro ⟨w,hw⟩
    refine ⟨w+k*h^2, ?_⟩
    rw [hw,hk]
    ring

theorem asymmetric_factor (u : ℝ) :
    u^2*(12-u)-245 = -(u-7)*(u^2-5*u-35) := by ring

#print axioms normal_form
#print axioms exact_branches
#print axioms extra_relation
#print axioms next_digit
#print axioms asymmetric_factor

end ArithmeticCompatibility.PositiveBranches
