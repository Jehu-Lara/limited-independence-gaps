import Top
/-! Altered statements. Lean must accept `good1` and `good2`, and reject the proofs of `bad1` to `bad5`. A rejected proof does
not say that the statement is false: whether `bad2` is true is open. -/
open Finset LimitedGap
-- control, a true statement
theorem good1 : IsGreatest (ratios 3 (Fin 4)) (16 / 11) := three_four
-- 1. another value
theorem bad1 : IsGreatest (ratios 3 (Fin 4)) (16 / 10) := by
  have h := gap_odd (ι := Fin 4) (t := 3) (by decide) (by simp)
    (by norm_num [b, sum_range_succ, Nat.choose])
  convert h using 1
  norm_num [b, sum_range_succ, Nat.choose]
-- 2. n = 6 with t = 3: the condition fails
theorem bad2 : IsGreatest (ratios 3 (Fin 6)) (108 / 73) := by
  have h := gap_odd (ι := Fin 6) (t := 3) (by decide) (by simp)
    (by norm_num [b, sum_range_succ, Nat.choose])
  convert h using 1
  norm_num [b, sum_range_succ, Nat.choose]
-- 3. even t
theorem bad3 : IsGreatest (ratios 4 (Fin 5)) (1 / (1 - b 4 5)) := by
  have h := gap_odd (ι := Fin 5) (t := 4) (by decide) (by simp)
    (by norm_num [b, sum_range_succ, Nat.choose])
  simpa using h
-- 4. the range for t = 5 extended to 20
theorem bad4 {n : ℕ} (h1 : 6 ≤ n) (h2 : n ≤ 20) : IsGreatest (ratios 5 (Fin n)) (1 / (1 - b 5 n)) := by
  have h := gap_odd (ι := Fin n) (t := 5) (by decide) (by simp; omega) (by
    rw [Fintype.card_fin]
    interval_cases n <;> norm_num [b, sum_range_succ, Nat.choose])
  rwa [Fintype.card_fin] at h
-- 5. the formula for even n applied to n = 5
theorem bad5 : IsGreatest (ratios 4 (Fin 5)) (1 / (1 - ((1 - 1 / (5 : ℝ)) ^ 5 - (1 / (5 : ℝ)) ^ 5))) := by
  have h := gap_top_even (ι := Fin 5) (by simp; decide) (by simp)
  simpa using h
-- 6. control: the case n = 4 of the formula for even n is 16/11
theorem good2 : IsGreatest (ratios 3 (Fin 4)) (16 / 11) := by
  have h := gap_top_even (ι := Fin 4) (by decide) (by simp)
  simp only [Fintype.card_fin] at h
  convert h using 1
  norm_num
#print axioms good2
