import Mathlib.Tactic

namespace ArithmeticCompatibility.Cocycle

variable {G : Type*} [AddCommGroup G]

-- Only positive inputs to C appear in the recurrence.
def potential (C : ℕ → ℕ → G) : ℕ → G
  | 0 => 0
  | 1 => 0
  | n+2 => potential C (n+1) - C (n+1) 1

theorem step (C : ℕ → ℕ → G) (n : ℕ) (hn : 0 < n) :
    potential C (n+1) = potential C n - C n 1 := by
  cases n with
  | zero => omega
  | succ n => rfl

def AssociativeDefect (C : ℕ → ℕ → G) : Prop :=
  ∀ a b c, 0 < a → 0 < b → 0 < c →
    C a b + C (a+b) c = C b c + C a (b+c)

def Homogeneous (C : ℕ → ℕ → G) : Prop :=
  ∀ k a b, 0 < k → 0 < a → 0 < b → C (k*a) (k*b) = k • C a b

theorem recover (C : ℕ → ℕ → G) (h : AssociativeDefect C)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    potential C (a+b) = potential C a + potential C b - C a b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  induction t with
  | zero => simpa [potential] using step C a ha
  | succ t ih =>
    rw [show a+(t+2) = (a+(t+1))+1 by omega, step C (a+(t+1)) (by omega),
        ih (by omega), step C (t+1) (by omega)]
    have eqn := h a (t+1) 1 ha (by omega) (by decide)
    calc
      _ = potential C a + potential C (t+1) - (C a (t+1) + C (a+(t+1)) 1) := by abel
      _ = _ := by rw [eqn]; abel

theorem symmetry (C : ℕ → ℕ → G) (h : AssociativeDefect C)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : C a b = C b a := by
  have eq₁ := recover C h a b ha hb
  have eq₂ := recover C h b a hb ha
  rw [Nat.add_comm b a, add_comm (potential C b)] at eq₂
  exact sub_right_inj.mp (eq₁.symm.trans eq₂)

theorem leibniz (C : ℕ → ℕ → G) (h : AssociativeDefect C) (hs : Homogeneous C)
    (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    potential C (k*n) = k • potential C n + n • potential C k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  induction t with
  | zero => simp [potential]
  | succ t ih =>
    rw [Nat.mul_succ, recover C h (k*(t+1)) k (by positivity) hk, ih (by omega),
        step C (t+1) (by omega)]
    have eqn := hs k (t+1) 1 hk (by omega) (by decide)
    rw [Nat.mul_one] at eqn
    rw [eqn, nsmul_sub, succ_nsmul (potential C k) (t+1)]
    abel

theorem uniqueness (C : ℕ → ℕ → G) (F : ℕ → G) (h1 : F 1 = 0)
    (hf : ∀ a b, 0 < a → 0 < b → F (a+b) = F a + F b - C a b)
    (n : ℕ) (hn : 0 < n) : F n = potential C n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  induction t with
  | zero => exact h1
  | succ t ih => rw [hf (t+1) 1 (by omega) (by decide), h1, add_zero,
      step C (t+1) (by omega), ih (by omega)]

#print axioms recover
#print axioms symmetry
#print axioms leibniz
#print axioms uniqueness

theorem characterization (C : ℕ → ℕ → G) :
    (AssociativeDefect C ∧ Homogeneous C) ↔
    ∃ F : ℕ → G, F 1 = 0 ∧
      (∀ k n, 0 < k → 0 < n → F (k*n) = k • F n + n • F k) ∧
      (∀ a b, 0 < a → 0 < b → F (a+b) = F a + F b - C a b) := by
  constructor
  · rintro ⟨h, hs⟩
    exact ⟨potential C, rfl, leibniz C h hs, recover C h⟩
  · rintro ⟨F, _, hm, hf⟩
    have val (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
        C a b = F a + F b - F (a+b) := by rw [hf a b ha hb]; abel
    constructor
    · intro a b c ha hb hc
      rw [val a b ha hb, val (a+b) c (by omega) hc, val b c hb hc,
        val a (b+c) ha (by omega), Nat.add_assoc]
      abel
    · intro k a b hk ha hb
      rw [val (k*a) (k*b) (by positivity) (by positivity), val a b ha hb,
        ← Nat.mul_add, hm k a hk ha, hm k b hk hb, hm k (a+b) hk (by omega),
        add_nsmul, nsmul_sub, nsmul_add]
      abel

#print axioms characterization

end ArithmeticCompatibility.Cocycle
