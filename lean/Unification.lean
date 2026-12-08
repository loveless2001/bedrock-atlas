import Mathlib.Tactic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import KnobClassification

/-!
The vanishing of Leibniz maps that are additive on primitive sums
(`collapse_without_one` in `Compatibility.lean`) is a special case of the
idempotent classification `classify` in `KnobClassification.lean`.

Apply `classify` to the reading `n ↦ (n, D n)` with values in the trivial
square-zero extension `ℤ ⊕ G`.
-/

namespace ArithmeticCompatibility.Knobs

open TrivSqZeroExt

variable {G : Type*} [AddCommGroup G]

/-- `ℤ` is commutative, so it acts on `G` from the right by the same rule. -/
local instance : Module ℤᵐᵒᵖ G :=
  Module.compHom G (RingHom.fromOpposite (RingHom.id ℤ) (fun _ _ => Commute.all _ _))

local instance : IsCentralScalar ℤ G := ⟨fun _ _ => rfl⟩

/-- The reading `n ↦ (n, D n)` in `ℤ ⊕ G`. -/
def lift (D : ℕ → G) (n : ℕ) : TrivSqZeroExt ℤ G := inl (n : ℤ) + inr (D n)

theorem lift_mul (D : ℕ → G) (hm : ∀ a b, D (a*b) = a • D b + b • D a) (a b : ℕ) :
    lift D (a*b) = lift D a * lift D b := by
  ext
  · simp [lift]
  · simp [lift, hm, add_comm]
    exact (natCast_zsmul (D a) b).symm

theorem lift_sums (D : ℕ → G)
    (ha : ∀ a b, 1 < a → 1 < b → a.Coprime b → D (a+b) = D a + D b) :
    PrimitiveSums (lift D) := by
  intro a b h1 h2 hc
  ext
  · simp [lift]
  · simp [lift, ha a b h1 h2 hc]

/-- The only idempotent of `ℤ ⊕ G` whose first coordinate is `1` is `1`. -/
theorem idempotent_over_one (e : TrivSqZeroExt ℤ G) (idem : e*e = e) (h : e.fst = 1) :
    e.snd = 0 := by
  have s := congrArg TrivSqZeroExt.snd idem
  simp [h] at s
  exact s

theorem collapse_from_classify (D : ℕ → G)
    (hm : ∀ a b, D (a*b) = a • D b + b • D a)
    (ha : ∀ a b, 1 < a → 1 < b → a.Coprime b → D (a+b) = D a + D b)
    (n : ℕ) (hn : 0 < n) : D n = 0 := by
  obtain ⟨e, idem, he⟩ := classify (lift D) (lift_mul D hm) (lift_sums D ha)
  have f2 := congrArg TrivSqZeroExt.fst (he 2 (by decide))
  simp [lift] at f2
  have two : (2 : TrivSqZeroExt ℤ G).fst = 2 := rfl
  rw [two] at f2
  have hfst : e.fst = 1 := by omega
  have hsnd : e.snd = 0 := idempotent_over_one e idem hfst
  by_cases h1 : n = 1
  · subst h1
    have := hm 1 1
    simpa using this
  · have s := congrArg TrivSqZeroExt.snd (he n (by omega))
    simpa [lift, hsnd] using s

#print axioms collapse_from_classify

end ArithmeticCompatibility.Knobs
