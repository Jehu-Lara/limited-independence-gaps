import Base

/-!
# Correlation gaps under limited independence: definitions

These are the only definitions needed to read the theorems. They use the standard vocabulary of
Mathlib: `ℝ`, `Finset`, `∑`, `∏`, `Monotone`, `sSup`.
-/

open Finset

namespace LimitedGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P` is a probability law on the subsets of the finite set `ι`. -/
structure IsLaw (P : Finset ι → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ P S
  total : ∑ S, P S = 1

/-- The expectation of `f` under `P`. -/
def expect (P f : Finset ι → ℝ) : ℝ := ∑ S, P S * f S

/-- The probability, under `P`, that the random set contains `i`. -/
def marginal (P : Finset ι → ℝ) (i : ι) : ℝ := ∑ S with i ∈ S, P S

/-- Under `P` any `t` of the events `i ∈ S` are mutually independent. -/
def TwiseIndep (t : ℕ) (P : Finset ι → ℝ) : Prop :=
  ∀ V : Finset ι, #V ≤ t → ∑ S with V ⊆ S, P S = ∏ i ∈ V, marginal P i

/-- `f` is nonnegative, monotone and submodular. -/
structure Admissible (f : Finset ι → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : Monotone f
  submod : ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T

/-- `f⁺(x)`: the largest expectation of `f` over all laws with marginals `x`. -/
noncomputable def concaveClosure (f : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  sSup {v | ∃ P, IsLaw P ∧ marginal P = x ∧ expect P f = v}

/-- the largest expectation of `f` over the `t`-wise independent laws with marginals `x`. -/
noncomputable def limitedClosure (t : ℕ) (f : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  sSup {v | ∃ P, IsLaw P ∧ TwiseIndep t P ∧ marginal P = x ∧ expect P f = v}

/-- All ratios of the two maxima with a positive denominator. -/
def ratios (t : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] : Set ℝ :=
  {r | ∃ (f : Finset ι → ℝ) (x : ι → ℝ), Admissible f ∧ (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
    0 < limitedClosure t f x ∧ r = concaveClosure f x / limitedClosure t f x}

/-- `b t n = ∑_{j ≤ t} (-1)^j C(n,j) n^{-j}` -/
noncomputable def b (t n : ℕ) : ℝ :=
  ∑ j ∈ range (t + 1), (-1) ^ j * (n.choose j : ℝ) * (1 / (n : ℝ)) ^ j

end LimitedGap
