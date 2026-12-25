import Base

/-!
# Truncated inclusion-exclusion and the truncated law

`T k U x = ∑ (-1)^|V| ∏_{i ∈ V} x i` over the sets `V ⊆ U` with fewer than `k` elements.
`trunc t x` is an explicit law on sets of at most `t` elements. It is `t`-wise independent with
marginals `x`, whenever `x ≥ 0` and `∑ x ≤ 1`.
-/

open Finset

namespace LimitedGap

variable {ι : Type*} [DecidableEq ι]

/-- truncated inclusion-exclusion: only sets with fewer than `k` elements -/
def T (k : ℕ) (U : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ V ∈ U.powerset, if #V < k then (-1) ^ #V * ∏ i ∈ V, x i else 0

@[simp] theorem T_zero (U : Finset ι) (x : ι → ℝ) : T 0 U x = 0 := by simp [T]

@[simp] theorem T_empty (k : ℕ) (x : ι → ℝ) : T (k + 1) ∅ x = 1 := by simp [T]

theorem T_insert {a : ι} {U : Finset ι} (ha : a ∉ U) (k : ℕ) (x : ι → ℝ) :
    T (k + 1) (insert a U) x = T (k + 1) U x - x a * T k U x := by
  unfold T
  rw [sum_powerset_insert ha, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun V hV => ?_
  have hV' : a ∉ V := fun h => ha (mem_powerset.1 hV h)
  rw [card_insert_of_notMem hV', prod_insert hV']
  by_cases h : #V < k
  · rw [if_pos h, if_pos (by omega)]; ring
  · rw [if_neg h, if_neg (by omega)]; ring

theorem T_congr {U : Finset ι} {x y : ι → ℝ} (h : ∀ i ∈ U, x i = y i) (k : ℕ) :
    T k U x = T k U y := by
  refine sum_congr rfl fun V hV => ?_
  rw [prod_congr rfl fun i hi => h i (mem_powerset.1 hV hi)]

/-- if the marginals sum to at most one, the truncated sums are nonnegative -/
theorem T_step {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (U : Finset ι) : ∑ i ∈ U, x i ≤ 1 →
    ∀ k, (1 - ∑ i ∈ U, x i) * T k U x ≤ T (k + 1) U x := by
  have pos {U : Finset ι} (hU : ∑ i ∈ U, x i ≤ 1)
      (h : ∀ k, (1 - ∑ i ∈ U, x i) * T k U x ≤ T (k + 1) U x) : ∀ k, 0 ≤ T k U x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact (mul_nonneg (sub_nonneg.2 hU) ih).trans (h k)
  induction U using Finset.induction_on with
  | empty => intro _ k; cases k <;> simp
  | insert a U ha ih =>
    intro hU
    rw [sum_insert ha] at hU ⊢
    have hU' : ∑ i ∈ U, x i ≤ 1 := by linarith [hx a]
    have h := ih hU'
    have p := pos hU' h
    intro k
    cases k with
    | zero => rw [T_zero, mul_zero, T_insert ha, T_zero, mul_zero, sub_zero]; exact p 1
    | succ k =>
      rw [T_insert ha, T_insert ha]
      have h1 := h (k + 1)
      have h2 : 0 ≤ x a * (1 - (x a + ∑ i ∈ U, x i)) * T k U x :=
        mul_nonneg (mul_nonneg (hx a) (by linarith)) (p k)
      nlinarith

theorem T_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {U : Finset ι} (hU : ∑ i ∈ U, x i ≤ 1) (k : ℕ) :
    0 ≤ T k U x := by
  induction k with
  | zero => simp
  | succ k ih => exact (mul_nonneg (sub_nonneg.2 hU) ih).trans (T_step hx U hU k)

/-- Bonferroni inequalities -/
theorem bonferroni {x : ι → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (U : Finset ι) :
    ∀ k, (Even k → T k U x ≤ ∏ i ∈ U, (1 - x i)) ∧ (Odd k → ∏ i ∈ U, (1 - x i) ≤ T k U x) := by
  induction U using Finset.induction_on with
  | empty => intro k; cases k <;> simp
  | insert a U ha ih =>
    have hp : 0 ≤ ∏ i ∈ U, (1 - x i) := prod_nonneg fun i _ => sub_nonneg.2 (hx i).2
    intro k
    cases k with
    | zero =>
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      rw [T_zero]; exact prod_nonneg fun i _ => sub_nonneg.2 (hx i).2
    | succ k =>
      rw [T_insert ha, prod_insert ha]
      constructor
      · intro h
        have h1 := (ih (k + 1)).1 h
        have h2 := (ih k).2 (by
          rcases Nat.even_or_odd k with q | q
          · exact absurd h (Nat.not_even_iff_odd.2 q.add_one)
          · exact q)
        nlinarith [mul_le_mul_of_nonneg_left h2 (hx a).1]
      · intro h
        have h1 := (ih (k + 1)).2 h
        have h2 := (ih k).1 (by
          rcases Nat.even_or_odd k with q | q
          · exact q
          · exact absurd h (Nat.not_odd_iff_even.2 q.add_one))
        nlinarith [mul_le_mul_of_nonneg_left h2 (hx a).1]

/-! ### The truncated law -/

section
variable [Fintype ι]

/-- the truncated law -/
def trunc (t : ℕ) (x : ι → ℝ) (S : Finset ι) : ℝ := (∏ i ∈ S, x i) * T (t + 1 - #S) Sᶜ x

theorem trunc_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i ≤ 1) (t : ℕ) (S : Finset ι) :
    0 ≤ trunc t x S :=
  mul_nonneg (prod_nonneg fun i _ => hx i)
    (T_nonneg hx ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hx i).trans h1) _)

/-- the mass of the sets that contain `V` and miss `W` -/
theorem trunc_box (t : ℕ) (x : ι → ℝ) : ∀ (m : ℕ) (V W : Finset ι), Disjoint V W →
    #(univ \ (V ∪ W)) = m →
    ∑ S with V ⊆ S ∧ Disjoint S W, trunc t x S = (∏ i ∈ V, x i) * T (t + 1 - #V) W x := by
  intro m
  induction m with
  | zero =>
    intro V W hd h
    have hu : V ∪ W = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h
      exact univ_subset_iff.1 h
    have hW : W = Vᶜ := by
      ext i
      rw [mem_compl]
      constructor
      · exact fun h1 h2 => disjoint_left.1 hd h2 h1
      · intro h1
        have : i ∈ V ∪ W := hu ▸ mem_univ i
        exact (mem_union.1 this).resolve_left h1
    have hf : (univ.filter fun S => V ⊆ S ∧ Disjoint S W) = {V} := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        refine subset_antisymm (fun i hi => ?_) h1
        by_contra q
        exact disjoint_left.1 h2 hi (hW ▸ mem_compl.2 q)
      · rintro rfl; exact ⟨subset_rfl, hd⟩
    rw [hf, sum_singleton, trunc, hW]
  | succ m ih =>
    intro V W hd h
    obtain ⟨a, ha⟩ : (univ \ (V ∪ W)).Nonempty := card_pos.1 (by omega)
    have ha' : a ∉ V ∪ W := (mem_sdiff.1 ha).2
    have hV : a ∉ V := fun q => ha' (mem_union_left _ q)
    have hW : a ∉ W := fun q => ha' (mem_union_right _ q)
    have c1 : #(univ \ (insert a V ∪ W)) = m := by
      have e : univ \ (insert a V ∪ W) = (univ \ (V ∪ W)).erase a := by
        ext i; simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_erase]; tauto
      rw [e, card_erase_of_mem ha, h]; rfl
    have c2 : #(univ \ (V ∪ insert a W)) = m := by
      have e : univ \ (V ∪ insert a W) = (univ \ (V ∪ W)).erase a := by
        ext i; simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_erase]; tauto
      rw [e, card_erase_of_mem ha, h]; rfl
    have h1 := ih (insert a V) W (disjoint_insert_left.2 ⟨hW, hd⟩) c1
    have h2 := ih V (insert a W) (disjoint_insert_right.2 ⟨hV, hd⟩) c2
    rw [← sum_filter_add_sum_filter_not _ (fun S => a ∈ S), filter_filter, filter_filter]
    have e1 : (univ.filter fun S => (V ⊆ S ∧ Disjoint S W) ∧ a ∈ S)
        = univ.filter fun S => insert a V ⊆ S ∧ Disjoint S W := by
      ext S; simp only [mem_filter, mem_univ, true_and, insert_subset_iff]; tauto
    have e2 : (univ.filter fun S => (V ⊆ S ∧ Disjoint S W) ∧ a ∉ S)
        = univ.filter fun S => V ⊆ S ∧ Disjoint S (insert a W) := by
      ext S; simp only [mem_filter, mem_univ, true_and, disjoint_insert_right]; tauto
    rw [e1, e2, h1, h2, prod_insert hV, card_insert_of_notMem hV]
    rcases Nat.eq_zero_or_pos (t + 1 - #V) with q | q
    · rw [q, show t + 1 - (#V + 1) = 0 by omega]; simp
    · obtain ⟨k, hk⟩ : ∃ k, t + 1 - #V = k + 1 := ⟨t + 1 - #V - 1, by omega⟩
      rw [hk, show t + 1 - (#V + 1) = k by omega, T_insert hW]
      ring

/-- the truncated law has the right moments -/
theorem trunc_moment (t : ℕ) (x : ι → ℝ) (V : Finset ι) (h : #V ≤ t) :
    ∑ S with V ⊆ S, trunc t x S = ∏ i ∈ V, x i := by
  have := trunc_box t x _ V ∅ (disjoint_empty_right V) rfl
  rw [show t + 1 - #V = (t - #V) + 1 by omega, T_empty, mul_one] at this
  simpa using this

/-- the truncated law misses `W` with probability `T (t+1) W x` -/
theorem trunc_miss (t : ℕ) (x : ι → ℝ) (W : Finset ι) :
    ∑ S with Disjoint S W, trunc t x S = T (t + 1) W x := by
  have := trunc_box t x _ ∅ W (disjoint_empty_left W) rfl
  simpa using this

/-! ### Symmetrization -/

theorem T_pair {i j : ι} {W : Finset ι} (hij : i ≠ j) (hi : i ∉ W) (hj : j ∉ W) (k : ℕ)
    (x : ι → ℝ) : T (k + 2) (insert i (insert j W)) x
      = T (k + 2) W x - (x i + x j) * T (k + 1) W x + x i * x j * T k W x := by
  have : i ∉ insert j W := by simp [hij, hi]
  rw [T_insert this, T_insert hj, T_insert hj]; ring

/-- among nonnegative vectors of sum one, `T` is largest at the uniform vector -/
theorem T_le_uniform [Nonempty ι] (k : ℕ) : ∀ (m : ℕ) (x : ι → ℝ), (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
    #{i | x i ≠ 1 / (Fintype.card ι : ℝ)} = m →
    T (k + 2) (univ : Finset ι) x ≤ T (k + 2) (univ : Finset ι) fun _ => 1 / (Fintype.card ι : ℝ) := by
  set c : ℝ := 1 / (Fintype.card ι : ℝ) with hc
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hcs : ∑ _i : ι, c = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, hc]; field_simp
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx hs hm
    by_cases hall : ∀ i, x i = c
    · exact le_of_eq (T_congr (fun i _ => hall i) _)
    · push_neg at hall
      have low : ∃ i, x i < c := by
        by_contra q; push_neg at q
        obtain ⟨i, hi⟩ := hall
        have : ∑ _i : ι, c < ∑ i, x i :=
          sum_lt_sum (fun i _ => q i) ⟨i, mem_univ i, lt_of_le_of_ne (q i) (Ne.symm hi)⟩
        linarith
      have high : ∃ j, c < x j := by
        by_contra q; push_neg at q
        obtain ⟨i, hi⟩ := hall
        have : ∑ i, x i < ∑ _i : ι, c :=
          sum_lt_sum (fun i _ => q i) ⟨i, mem_univ i, lt_of_le_of_ne (q i) hi⟩
        linarith
      obtain ⟨i, hi⟩ := low
      obtain ⟨j, hj⟩ := high
      have hij : i ≠ j := by rintro rfl; linarith
      set W : Finset ι := (univ.erase i).erase j with hW
      have hiW : i ∉ W := by simp [hW]
      have hjW : j ∉ W := by simp [hW]
      have hu : (univ : Finset ι) = insert i (insert j W) := by
        rw [hW, insert_erase (by simp [hij.symm]), insert_erase (mem_univ i)]
      set y : ι → ℝ := fun l => if l = i then c else if l = j then x i + x j - c else x l with hy
      have yi : y i = c := by simp [hy]
      have yj : y j = x i + x j - c := by simp [hy, hij.symm]
      have yW : ∀ l ∈ W, y l = x l := by
        intro l hl
        have h1 : l ≠ i := fun q => hiW (q ▸ hl)
        have h2 : l ≠ j := fun q => hjW (q ▸ hl)
        simp [hy, h1, h2]
      have hcp : 0 ≤ c := by rw [hc]; positivity
      have hy0 : ∀ l, 0 ≤ y l := by
        intro l
        by_cases h1 : l = i
        · rw [h1, yi]; exact hcp
        · by_cases h2 : l = j
          · rw [h2, yj]; linarith [hx i]
          · simpa [hy, h1, h2] using hx l
      have sx : ∑ l, x l = x i + (x j + ∑ l ∈ W, x l) := by
        rw [hu, sum_insert (by simp [hij, hiW]), sum_insert hjW]
      have sy : ∑ l, y l = y i + (y j + ∑ l ∈ W, y l) := by
        rw [hu, sum_insert (by simp [hij, hiW]), sum_insert hjW]
      have hys : ∑ l, y l = 1 := by
        rw [sy, yi, yj, sum_congr rfl yW]; linarith
      have hcard : #{l | y l ≠ c} < m := by
        rw [← hm]
        refine card_lt_card ⟨fun l hl => ?_, fun q => ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hl ⊢
          by_cases h1 : l = i
          · exact absurd (h1 ▸ yi) hl
          · by_cases h2 : l = j
            · rw [h2]; exact ne_of_gt hj
            · simpa [hy, h1, h2] using hl
        · have : i ∈ univ.filter fun l => y l ≠ c :=
            q (by simp only [mem_filter, mem_univ, true_and]; exact ne_of_lt hi)
          simp only [mem_filter, mem_univ, true_and] at this
          exact this yi
      refine le_trans ?_ (ih _ hcard y hy0 hys rfl)
      have hWs : ∑ l ∈ W, x l ≤ 1 := by linarith [hx i, hx j]
      rw [hu, T_pair hij hiW hjW, T_pair hij hiW hjW, T_congr yW, T_congr yW, T_congr yW, yi, yj]
      have hT := T_nonneg hx hWs k
      have : 0 ≤ (c - x i) * (x j - c) * T k W x :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hT
      nlinarith

/-- `T` at a constant vector -/
theorem T_const (k : ℕ) (c : ℝ) :
    T k (univ : Finset ι) (fun _ => c)
      = ∑ j ∈ range k, (-1) ^ j * ((Fintype.card ι).choose j : ℝ) * c ^ j := by
  unfold T
  have h1 := Finset.sum_powerset_apply_card (x := (univ : Finset ι))
    (fun j => if j < k then (-1 : ℝ) ^ j * c ^ j else 0)
  simp only [prod_const]
  rw [h1, card_univ]
  set n := Fintype.card ι
  have e (N : ℕ) (hN : n + 1 ≤ N) (hk : k ≤ N) :
      ∑ m ∈ range (n + 1), n.choose m • (if m < k then (-1) ^ m * c ^ m else (0 : ℝ))
        = ∑ j ∈ range k, (-1) ^ j * (n.choose j : ℝ) * c ^ j := by
    have a1 : ∑ m ∈ range (n + 1), n.choose m • (if m < k then (-1) ^ m * c ^ m else (0 : ℝ))
        = ∑ m ∈ range N, n.choose m • (if m < k then (-1) ^ m * c ^ m else (0 : ℝ)) := by
      refine sum_subset (range_subset_range.2 hN) fun m _ hm => ?_
      rw [Nat.choose_eq_zero_of_lt (by simpa using hm), zero_smul]
    have a2 : ∑ j ∈ range k, (-1) ^ j * (n.choose j : ℝ) * c ^ j
        = ∑ m ∈ range N, n.choose m • (if m < k then (-1) ^ m * c ^ m else (0 : ℝ)) := by
      rw [← sum_subset (range_subset_range.2 hk) fun m _ hm => ?_]
      · refine sum_congr rfl fun m hm => ?_
        rw [if_pos (mem_range.1 hm), nsmul_eq_mul]; ring
      · rw [if_neg (by simpa using hm), smul_zero]
    rw [a1, a2]
  exact e (max (n + 1) k) (le_max_left _ _) (le_max_right _ _)

end

end LimitedGap
