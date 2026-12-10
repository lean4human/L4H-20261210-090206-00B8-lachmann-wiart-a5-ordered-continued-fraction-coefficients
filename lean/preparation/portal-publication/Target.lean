import Mathlib

/-- The complete quotient reached after the given number of regular continued-fraction steps. -/
private noncomputable def lachmannWiartCompleteQuotient (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => lachmannWiartCompleteQuotient (Int.fract x)⁻¹ n

/-- Lachmann–Wiart Conjecture A.5 for the distinct digits in a purely periodic block. -/
def wishpool_target_prop : Prop :=
  ∀ x : ℝ, Irrational x →
    (∃ t c : ℤ, x ^ 2 - (t : ℝ) * x + (c : ℝ) = 0) →
    ∀ period : ℕ, 0 < period → lachmannWiartCompleteQuotient x period = x →
      let digits := (Finset.range period).image (fun i => ⌊lachmannWiartCompleteQuotient x i⌋)
      ∀ w ∈ digits,
        let larger := digits.filter (fun a => w < a)
        ((larger.card : ℤ) + 1) * w ≤ ⌊x⌋
