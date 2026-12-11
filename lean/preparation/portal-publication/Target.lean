import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact ∀ m : ℕ,
    let n := m ^ 2 + 1
    let s := Finset.sum (n.divisors.filter (fun d => ∃ r : ℕ, Nat.fib r = d)) id
    (∃ r : ℕ, s = Nat.fib r) → ∃ q : ℕ, 0 < q ∧ s = Nat.fib (2 * q)
