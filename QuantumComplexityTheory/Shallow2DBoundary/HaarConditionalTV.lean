module

public import Init

/-!

# Conditional TV for integer-scaled binary kernels

For a history weight divided by a common denominator and two kernel entries
divided by a common denominator, the variation defined here is twice TV times
the product of the denominators. The research draft gives the corresponding
real-valued chain bound and the circuit and Haar arguments.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumComplexityTheory.Shallow2DBoundary.HaarConditionalTV

/-- Unscaled sum of the two absolute differences of a binary law. -/
def variation (p q : Bool → Int) : Nat :=
  (p false - q false).natAbs + (p true - q true).natAbs

/-- Extend an integer history mass by a binary integer kernel numerator. -/
def extend (w : Nat) (k : Bool → Nat) (b : Bool) : Int :=
  Int.ofNat w * Int.ofNat (k b)

/-- A shared history weight scales the sum of absolute differences. -/
theorem variation_extend_same_history (w : Nat) (p q : Bool → Nat) :
    variation (extend w p) (extend w q) =
      w * variation (fun b => Int.ofNat (p b)) (fun b => Int.ofNat (q b)) := by
  simp only [variation, extend, ← Int.mul_sub, Int.natAbs_mul, Int.natAbs_ofNat', Nat.mul_add]

/-- A shared kernel scales the history difference by its total numerator mass. -/
theorem variation_extend_same_kernel (w z : Nat) (k : Bool → Nat) :
    variation (extend w k) (extend z k) = (Int.ofNat w - Int.ofNat z).natAbs * (k false + k true) := by
  simp only [variation, extend, ← Int.sub_mul, Int.natAbs_mul, Int.natAbs_ofNat', Nat.mul_add]

/-- The triangle inequality for a binary variation numerator. -/
theorem variation_triangle (p q r : Bool → Int) :
    variation p r ≤ variation p q + variation q r := by
  have step (b : Bool) : (p b - r b).natAbs ≤ (p b - q b).natAbs + (q b - r b).natAbs := by
    have h : p b - r b = (p b - q b) + (q b - r b) := by omega
    rw [h]
    exact Int.natAbs_add_le _ _
  have hfalse := step false
  have htrue := step true
  unfold variation
  omega

/-- The conditional chain step with denominator equal to the truncated kernel's total mass. -/
theorem variation_extend_le (w z : Nat) (p q : Bool → Nat) :
    variation (extend w p) (extend z q) ≤
      (Int.ofNat w - Int.ofNat z).natAbs * (q false + q true) +
        w * variation (fun b => Int.ofNat (p b)) (fun b => Int.ofNat (q b)) := by
  have h := variation_triangle (extend w p) (extend w q) (extend z q)
  rw [variation_extend_same_history, variation_extend_same_kernel] at h
  exact Nat.le_trans h (Nat.le_of_eq (Nat.add_comm _ _))

/-- Numerators with denominator ten for the terminal bit at `t = 3/5`. -/
def parityKernel (odd outcome : Bool) : Nat :=
  if odd = outcome then 8 else 2

/-- The terminal variation numerator against a fair bit, with the history weight included. -/
def parityVariation (history : Nat × Bool) : Nat :=
  variation (extend history.1 (parityKernel history.2)) (extend history.1 (fun _ => 5))

/-- The two terminal outcomes contribute six units per unit of history weight. -/
theorem parityVariation_eq (w : Nat) (odd : Bool) : parityVariation (w, odd) = w * 6 := by
  unfold parityVariation
  rw [variation_extend_same_history]
  cases odd <;> rfl

/-- For total history weight `W`, the exact TV is `(6W)/(2 · 10W) = 3/10` when `W > 0`. -/
theorem chainParityVariation (history : List (Nat × Bool)) :
    (history.map parityVariation).sum = (history.map Prod.fst).sum * 6 := by
  induction history with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨w, odd⟩
    simp [parityVariation_eq, ih, Nat.add_mul]

end QuantumComplexityTheory.Shallow2DBoundary.HaarConditionalTV
