import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace ArithmeticCompatibility

def delta (p : ℕ) (n : ℤ) : ℤ := (n - n ^ p) / p

theorem scaled_delta {p : ℕ} (hp : p.Prime) (n : ℤ) :
    (p : ℤ) * delta p n = n - n ^ p := by
  have h := Int.prime_dvd_pow_self_sub hp n
  have h' : (p : ℤ) ∣ n - n ^ p := by simpa using dvd_neg.mpr h
  exact Int.mul_ediv_cancel' h'

theorem scaled_add_defect {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    (p : ℤ) * (delta p (a+b) - delta p a - delta p b) =
      a ^ p + b ^ p - (a+b) ^ p := by
  simp only [mul_sub, scaled_delta hp]
  ring

-- At the differentiating prime, at most one digit is lost.
theorem delta_mod_drop {p : ℕ} (hp : p.Prime) {a b m : ℤ}
    (h : a ≡ b [ZMOD (p : ℤ)*m]) : delta p a ≡ delta p b [ZMOD m] := by
  apply Int.ModEq.mul_left_cancel' (c := (p : ℤ)) (by exact_mod_cast hp.ne_zero)
  simpa only [scaled_delta hp] using
    (show a - a^p ≡ b - b^p [ZMOD (p : ℤ)*m] from h.sub (h.pow p))

-- At a modulus prime to p, no digits are lost.
theorem delta_mod_coprime {p : ℕ} (hp : p.Prime) {a b m : ℤ}
    (hm : 0 < m) (hcop : Int.gcd m p = 1) (h : a ≡ b [ZMOD m]) :
    delta p a ≡ delta p b [ZMOD m] := by
  have hmul : (p : ℤ) * delta p a ≡ (p : ℤ) * delta p b [ZMOD m] := by
    simpa only [scaled_delta hp] using h.sub (h.pow p)
  simpa [hcop] using Int.ModEq.cancel_left_div_gcd hm hmul

theorem delta_multiple {p : ℕ} (hp : p.Prime) (u : ℤ) :
    delta p (p*u) = u * (1 - ((p : ℤ)*u)^(p-1)) := by
  have h := scaled_delta hp ((p : ℤ)*u)
  have he : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  have hw : ((p : ℤ)*u)^p = ((p : ℤ)*u)^(p-1)*((p : ℤ)*u) := by
    rw [← pow_succ, he]
  rw [hw] at h
  have hne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply mul_left_cancel₀ hne
  rw [h]
  ring

theorem commutator_two_three (n : ℤ) :
    72 * (delta 2 (delta 3 n) - delta 3 (delta 2 n)) =
      -n^2 * (n-1) * (n+1) * (7*n^2 - 9*n + 8) := by
  have h₂ (x : ℤ) : 2 * delta 2 x = x - x^2 := scaled_delta Nat.prime_two x
  have h₃ (x : ℤ) : 3 * delta 3 x = x - x^3 := scaled_delta Nat.prime_three x
  calc
    _ = 36*(2*delta 2 (delta 3 n)) - 24*(3*delta 3 (delta 2 n)) := by ring
    _ = 12*(3*delta 3 n) - 4*(3*delta 3 n)^2 -
        12*(2*delta 2 n) + 3*(2*delta 2 n)^3 := by rw [h₂, h₃]; ring
    _ = _ := by rw [h₃, h₂]; ring

-- The third relation kills the quotient over any additive abelian group.
theorem example_collapse {G : Type*} [AddCommGroup G] (e₂ e₃ : G)
    (h₂ : e₂ = 0) (h₃ : e₂ - e₃ = 0) : e₂ = 0 ∧ e₃ = 0 := by
  exact ⟨h₂, (sub_eq_zero.mp h₃).symm.trans h₂⟩

#print axioms scaled_delta
#print axioms scaled_add_defect
#print axioms delta_mod_drop
#print axioms delta_mod_coprime
#print axioms delta_multiple
#print axioms commutator_two_three
#print axioms example_collapse

-- Five primitive relations with both summands > 1 already force D(2)=D(3)=0.
-- The codomain may have torsion.
theorem collapse_without_one {G : Type*} [AddCommGroup G] (D : ℕ → G)
    (hm : ∀ a b, D (a*b) = a • D b + b • D a)
    (ha : ∀ a b, 1 < a → 1 < b → a.Coprime b → D (a+b) = D a + D b)
    (n : ℕ) (hn : 0 < n) : D n = 0 := by
  have h5 : D 5 = D 2 + D 3 := ha 2 3 (by decide) (by decide) (by decide)
  have h7 : D 7 = D 2 + D 5 := ha 2 5 (by decide) (by decide) (by decide)
  have h4 : D 4 = 2 • D 2 + 2 • D 2 := hm 2 2
  have h8 : D 8 = 2 • D 4 + 4 • D 2 := hm 2 4
  have h9 : D 9 = 3 • D 3 + 3 • D 3 := hm 3 3
  have h34 : D 7 = D 3 + D 4 := ha 3 4 (by decide) (by decide) (by decide)
  have h35 : D 8 = D 3 + D 5 := ha 3 5 (by decide) (by decide) (by decide)
  have h27 : D 9 = D 2 + D 7 := ha 2 7 (by decide) (by decide) (by decide)
  rw [h7, h5, h4] at h34
  rw [h8, h4, h5] at h35
  rw [h9, h7, h5] at h27
  let x := D 2
  let y := D 3
  have r : 2 • x = 0 := by
    change 2 • D 2 = 0
    calc
      _ = (D 3 + (2 • D 2 + 2 • D 2)) - (D 2 + (D 2 + D 3)) := by abel
      _ = 0 := sub_eq_zero.mpr h34.symm
  have s : 11 • x - 2 • y = 0 := by
    change 11 • D 2 - 2 • D 3 = 0
    calc
      _ = (2 • (2 • D 2 + 2 • D 2) + 4 • D 2) - (D 3 + (D 2 + D 3)) := by abel
      _ = 0 := sub_eq_zero.mpr h35
  have t : 5 • y - 3 • x = 0 := by
    change 5 • D 3 - 3 • D 2 = 0
    calc
      _ = (3 • D 3 + 3 • D 3) - (D 2 + (D 2 + (D 2 + D 3))) := by abel
      _ = 0 := sub_eq_zero.mpr h27
  have hx : x = 0 := by
    calc
      _ = 5 • (11 • x - 2 • y) + 2 • (5 • y - 3 • x) - 24 • (2 • x) := by abel
      _ = 0 := by rw [s, t, r]; simp
  have hy : y = 0 := by
    rw [hx] at s t
    simp at s t
    calc
      _ = 5 • y - 2 • (2 • y) := by abel
      _ = 0 := by rw [s, t]; simp
  change D 2 = 0 at hx
  change D 3 = 0 at hy
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 3
    · interval_cases n
      · have h1 : D 1 = 1 • D 1 + 1 • D 1 := hm 1 1
        simpa using (congrArg (fun z => z - D 1) h1).symm
      · exact hx
      · exact hy
    · by_cases hev : 2 ∣ n
      · obtain ⟨m, rfl⟩ := hev
        rw [hm, hx, ih m (by omega) (by omega)]
        simp
      · have hc : Nat.Coprime 2 (n-2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        have add := ha 2 (n-2) (by decide) (by omega) hc
        rw [show 2+(n-2) = n by omega, hx, ih (n-2) (by omega) (by omega)] at add
        simpa using add

#print axioms collapse_without_one

-- Exact obstruction to lifting the ordinary Leibniz rule past p.
theorem delta_product {p : ℕ} (hp : p.Prime) (x y : ℤ) :
    delta p (x*y) = x * delta p y + y * delta p x - p * delta p x * delta p y := by
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  calc
    _ = x*y - x^p*y^p := by rw [scaled_delta hp, mul_pow]
    _ = x*y - (x - (p : ℤ)*delta p x)*(y - (p : ℤ)*delta p y) := by
      rw [scaled_delta hp x, scaled_delta hp y]; ring
    _ = _ := by ring

theorem delta_product_mod {p : ℕ} (hp : p.Prime) (x y : ℤ) :
    delta p (x*y) ≡ x * delta p y + y * delta p x [ZMOD p] := by
  rw [delta_product hp, Int.modEq_iff_dvd]
  exact ⟨delta p x * delta p y, by ring⟩

example : ¬ (delta 2 (2*2) ≡ 2 * delta 2 2 + 2 * delta 2 2 [ZMOD 4]) := by decide

#print axioms delta_product
#print axioms delta_product_mod

end ArithmeticCompatibility
