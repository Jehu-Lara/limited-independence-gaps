import Main

/-!
# The exact value of the gap for odd `t`
-/

open Finset

namespace LimitedGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `min (#S) 1` -/
def hit (S : Finset ι) : ℝ := if S = ∅ then 0 else 1

omit [Fintype ι] in
theorem hit_admissible : Admissible (hit : Finset ι → ℝ) := by
  refine ⟨fun S => ?_, fun S R h => ?_, fun S R => ?_⟩
  · unfold hit; split_ifs <;> norm_num
  · unfold hit
    by_cases q : R = ∅
    · subst q; rw [subset_empty.1 h]
    · rw [if_neg q]; split_ifs <;> norm_num
  · unfold hit
    by_cases q : S = ∅
    · subst q; simp
    · by_cases q' : R = ∅
      · subst q'; simp
      · rw [if_neg q, if_neg q', if_neg (fun h => q (union_eq_empty.1 h).1)]
        split_ifs <;> norm_num

theorem expect_hit {Q : Finset ι → ℝ} (hQ : IsLaw Q) : expect Q hit = 1 - Q ∅ := by
  have h : ∀ S, Q S * hit S = Q S - if S = ∅ then Q S else 0 := by
    intro S; unfold hit; split_ifs <;> ring
  unfold expect
  rw [sum_congr rfl fun S _ => h S, sum_sub_distrib, hQ.total, sum_ite_eq' univ ∅ Q,
    if_pos (mem_univ _)]

/-- for odd `t`, the empty set has mass at least the truncated sum, under every law -/
theorem empty_ge {t : ℕ} (ht : Odd t) {Q : Finset ι → ℝ} (hQ : IsLaw Q) (hi : TwiseIndep t Q) :
    T (t + 1) univ (marginal Q) ≤ Q ∅ := by
  have e : T (t + 1) univ (marginal Q) = ∑ S, Q S * T (t + 1) S fun _ => 1 := by
    have a1 : ∀ S : Finset ι, T (t + 1) S (fun _ => (1 : ℝ))
        = ∑ V, if V ⊆ S then (if #V < t + 1 then (-1 : ℝ) ^ #V else 0) else 0 := by
      intro S
      unfold T
      rw [show S.powerset = univ.filter fun V => V ⊆ S by ext V; simp, sum_filter]
      refine sum_congr rfl fun V _ => ?_
      simp only [prod_const_one, mul_one]
    simp only [a1, mul_sum]
    rw [sum_comm]
    unfold T
    rw [powerset_univ]
    refine sum_congr rfl fun V _ => ?_
    by_cases h : #V < t + 1
    · rw [if_pos h, ← hi V (by omega), mul_sum, sum_filter]
      refine sum_congr rfl fun S _ => ?_
      by_cases q : V ⊆ S <;> simp [q, h, mul_comm]
    · rw [if_neg h]
      exact (sum_eq_zero fun S _ => by simp [h]).symm
  rw [e]
  have a2 : ∀ S : Finset ι, T (t + 1) S (fun _ => (1 : ℝ)) ≤ if S = ∅ then 1 else 0 := by
    intro S
    refine ((bonferroni (x := fun _ : ι => (1 : ℝ)) (fun _ => ⟨zero_le_one, le_rfl⟩) S
      (t + 1)).1 ht.add_one).trans ?_
    by_cases q : S = ∅
    · simp [q]
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 q
      rw [prod_eq_zero hi (by ring), if_neg q]
  calc ∑ S, Q S * T (t + 1) S (fun _ => 1) ≤ ∑ S, Q S * if S = ∅ then 1 else 0 :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (a2 S) (hQ.nonneg S)
    _ = Q ∅ := by simp

theorem b_eq (t : ℕ) : T (t + 1) (univ : Finset ι) (fun _ => 1 / (Fintype.card ι : ℝ))
    = b t (Fintype.card ι) := by rw [T_const]; rfl

theorem b_lt_one {t : ℕ} (ht : Odd t) (hn : 2 ≤ Fintype.card ι) : b t (Fintype.card ι) < 1 := by
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have a0 : 0 < 1 / (Fintype.card ι : ℝ) := by positivity
  have a1 : 1 / (Fintype.card ι : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h := (bonferroni (x := fun _ : ι => 1 / (Fintype.card ι : ℝ))
    (fun _ => ⟨a0.le, a1⟩) univ (t + 1)).1 ht.add_one
  rw [b_eq, prod_const, card_univ] at h
  exact h.trans_lt (pow_lt_one₀ (by linarith) (by linarith) (by omega))

theorem bdd_limited (t : ℕ) {f : Finset ι → ℝ} (hf : Admissible f) (x : ι → ℝ) :
    BddAbove {v | ∃ P, IsLaw P ∧ TwiseIndep t P ∧ marginal P = x ∧ expect P f = v} :=
  ⟨f univ, by rintro v ⟨P, hP, _, _, rfl⟩; exact expect_le hP hf⟩

theorem bdd_concave {f : Finset ι → ℝ} (hf : Admissible f) (x : ι → ℝ) :
    BddAbove {v | ∃ P, IsLaw P ∧ marginal P = x ∧ expect P f = v} :=
  ⟨f univ, by rintro v ⟨P, hP, _, rfl⟩; exact expect_le hP hf⟩

/-- a law that selects one element shows that the first maximum is `1` -/
theorem concave_hit {x : ι → ℝ} (x0 : ∀ i, 0 ≤ x i) (x1 : ∑ i, x i = 1) :
    concaveClosure hit x = 1 := by
  let U : Finset ι → ℝ := fun S => ∑ i, if S = {i} then x i else 0
  have sU (g : Finset ι → ℝ) : ∑ S, U S * g S = ∑ i, x i * g {i} := by
    simp only [U, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  have hU : IsLaw U := ⟨fun S => sum_nonneg fun i _ => by split_ifs; exacts [x0 i, le_rfl], by
    rw [total_eq, sU]; simpa using x1⟩
  have mU : marginal U = x := by
    funext j; rw [marginal_eq, sU]; simp
  have eU : expect U hit = 1 := by
    unfold expect; rw [sU]; simpa [hit] using x1
  refine le_antisymm (csSup_le ⟨_, U, hU, mU, rfl⟩ ?_)
    (le_csSup (bdd_concave hit_admissible x) ⟨U, hU, mU, eU⟩)
  rintro v ⟨P, hP, _, rfl⟩
  rw [expect_hit hP]; linarith [hP.nonneg ∅]

/-- **Theorem 1, simultaneous form.** -/
theorem replace_law {t : ℕ} (ht : Odd t) (hn : 2 ≤ Fintype.card ι)
    (hstar : (1 - 1 / ((Fintype.card ι - 1 : ℕ) : ℝ)) ^ (Fintype.card ι - 1)
      ≤ b t (Fintype.card ι)) {P : Finset ι → ℝ} (hP : IsLaw P) :
    ∃ Q, IsLaw Q ∧ TwiseIndep t Q ∧ marginal Q = marginal P ∧
      ∀ f, Admissible f → (1 - b t (Fintype.card ι)) * expect P f ≤ expect Q f :=
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  simultaneous (single_trunc ht) hn (sub_nonneg.2 (b_lt_one ht hn).le) (by unfold cc; linarith)
    (by rw [b_eq]) hP

/-- if every law is good for `c`, no ratio exceeds `1 / c` -/
theorem ratio_le {t : ℕ} {c : ℝ} (c0 : 0 < c) (h : ∀ P : Finset ι → ℝ, IsLaw P → Good t c P) :
    ∀ r ∈ ratios t ι, r ≤ 1 / c := by
  rintro r ⟨f, x, hf, hx, hpos, rfl⟩
  rw [div_le_div_iff₀ hpos c0, one_mul]
  have : concaveClosure f x ≤ limitedClosure t f x / c := by
    refine csSup_le ⟨_, _, prod_law hx, prod_marginal x, rfl⟩ ?_
    rintro v ⟨P, hP, m, rfl⟩
    obtain ⟨Q, q1, q2, q3, q4⟩ := h P hP
    rw [le_div_iff₀ c0, mul_comm]
    exact (q4 f hf).trans (le_csSup (bdd_limited t hf x) ⟨Q, q1, q2, q3.trans m, rfl⟩)
  rwa [le_div_iff₀ c0] at this

theorem cc_pos {m : ℕ} (hm : 1 ≤ m) : 0 < cc m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < 1 / (m : ℝ) := by positivity
  have a1 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hm'
  exact sub_pos.2 (pow_lt_one₀ (by linarith) (by linarith) (by omega))

/-- **The general upper bound.** For odd `t` and `n = #ι ≥ 2` no ratio exceeds the larger of
`1 / (1 - b t n)` and `1 / (1 - (1 - 1/(n-1))^(n-1))`. -/
theorem gap_le {t : ℕ} (ht : Odd t) (hn : 2 ≤ Fintype.card ι) :
    ∀ r ∈ ratios t ι, r ≤ max (1 / (1 - b t (Fintype.card ι)))
      (1 / (1 - (1 - 1 / ((Fintype.card ι - 1 : ℕ) : ℝ)) ^ (Fintype.card ι - 1))) := by
  intro r hr
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have c0 : 0 < 1 - b t (Fintype.card ι) := sub_pos.2 (b_lt_one ht hn)
  have c1 : 0 < cc (Fintype.card ι - 1) := cc_pos (by omega)
  have h := ratio_le (c := min (1 - b t (Fintype.card ι)) (cc (Fintype.card ι - 1)))
    (lt_min c0 c1) (fun P hP => simultaneous (single_trunc ht) hn (le_min c0.le c1.le) (min_le_right _ _)
      (by rw [b_eq]; exact min_le_left _ _) hP) r hr
  rcases min_choice (1 - b t (Fintype.card ι)) (cc (Fintype.card ι - 1)) with q | q
  · rw [q] at h; exact h.trans (le_max_left _ _)
  · rw [q] at h; exact h.trans (le_max_right _ _)

/-- **Theorem 1.** For odd `t` and `n = #ι` with `(1 - 1/(n-1))^(n-1) ≤ b t n`, the largest ratio is
`1 / (1 - b t n)`, and it is attained. -/
theorem gap_odd {t : ℕ} (ht : Odd t) (hn : 2 ≤ Fintype.card ι)
    (hstar : (1 - 1 / ((Fintype.card ι - 1 : ℕ) : ℝ)) ^ (Fintype.card ι - 1)
      ≤ b t (Fintype.card ι)) :
    IsGreatest (ratios t ι) (1 / (1 - b t (Fintype.card ι))) := by
  have c0 : 0 < 1 - b t (Fintype.card ι) := sub_pos.2 (b_lt_one ht hn)
  have hn' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have ht1 : 1 ≤ t := ht.pos
  constructor
  · set x : ι → ℝ := fun _ => 1 / (Fintype.card ι : ℝ) with hx
    have x0 : ∀ i, 0 ≤ x i := fun i => by rw [hx]; positivity
    have x1 : ∑ i, x i = 1 := by
      rw [hx, sum_const, card_univ, nsmul_eq_mul]; field_simp
    have xI : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨x0 i, x1 ▸ single_le_sum (fun j _ => x0 j) (mem_univ i)⟩
    have hT := trunc_law x0 x1.le t
    have mT := trunc_marginal ht1 x
    have low : limitedClosure t hit x = 1 - b t (Fintype.card ι) := by
      refine le_antisymm (csSup_le ⟨_, _, hT, trunc_twise ht1 x, mT, rfl⟩ ?_)
        (le_csSup (bdd_limited t hit_admissible x) ⟨_, hT, trunc_twise ht1 x, mT, ?_⟩)
      · rintro v ⟨Q, hQ, hi, m, rfl⟩
        have := empty_ge ht hQ hi
        rw [m, b_eq] at this
        rw [expect_hit hQ]; linarith
      · rw [expect_hit hT]
        have := trunc_miss t x univ
        rw [b_eq] at this
        rw [← this]
        rw [sum_miss_univ]
    have up : concaveClosure hit x = 1 := concave_hit x0 x1
    exact ⟨hit, x, hit_admissible, xI, by rw [low]; exact c0, by rw [low, up]⟩
  · exact fun r hr => ratio_le c0 (fun P hP => replace_law ht hn hstar hP) r hr

/-! ### Particular values -/

theorem three_four : IsGreatest (ratios 3 (Fin 4)) (16 / 11) := by
  have h := gap_odd (ι := Fin 4) (t := 3) (by decide) (by simp)
    (by norm_num [b, sum_range_succ, Nat.choose])
  convert h using 1
  norm_num [b, sum_range_succ, Nat.choose]

theorem three_five : IsGreatest (ratios 3 (Fin 5)) (25 / 17) := by
  have h := gap_odd (ι := Fin 5) (t := 3) (by decide) (by simp)
    (by norm_num [b, sum_range_succ, Nat.choose])
  convert h using 1
  norm_num [b, sum_range_succ, Nat.choose]

theorem five_six : IsGreatest (ratios 5 (Fin 6)) (648 / 431) := by
  have h := gap_odd (ι := Fin 6) (t := 5) (by decide) (by simp)
    (by norm_num [b, sum_range_succ, Nat.choose])
  convert h using 1
  norm_num [b, sum_range_succ, Nat.choose]

/-- the whole range `6 ≤ n ≤ 19` for `t = 5` -/
theorem five_range {n : ℕ} (h1 : 6 ≤ n) (h2 : n ≤ 19) :
    IsGreatest (ratios 5 (Fin n)) (1 / (1 - b 5 n)) := by
  have h := gap_odd (ι := Fin n) (t := 5) (by decide) (by simp; omega) (by
    rw [Fintype.card_fin]
    interval_cases n <;> norm_num [b, sum_range_succ, Nat.choose])
  rwa [Fintype.card_fin] at h

end LimitedGap

#print axioms LimitedGap.replace_law
#print axioms LimitedGap.gap_odd
#print axioms LimitedGap.gap_le
#print axioms LimitedGap.three_four
#print axioms LimitedGap.three_five
#print axioms LimitedGap.five_range
