import Defs
import Key
import Trunc

/-!
# The exact gap for odd `t`
-/

open Finset

namespace LimitedGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem expect_le {P f : Finset ι → ℝ} (hP : IsLaw P) (hf : Admissible f) :
    expect P f ≤ f univ := by
  calc expect P f ≤ ∑ S, P S * f univ :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hf.mono (subset_univ S)) (hP.nonneg S)
    _ = f univ := by rw [← sum_mul, hP.total, one_mul]

theorem expect_nonneg {P f : Finset ι → ℝ} (hP : IsLaw P) (hf : Admissible f) : 0 ≤ expect P f :=
  sum_nonneg fun S _ => mul_nonneg (hP.nonneg S) (hf.nonneg S)

theorem marginal_mem {P : Finset ι → ℝ} (hP : IsLaw P) (i : ι) :
    marginal P i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg fun S _ => hP.nonneg S,
    hP.total ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => hP.nonneg S⟩

/-- some `t`-wise independent law with the same marginals keeps the fraction `c` of all
expectations at once -/
def Good (t : ℕ) (c : ℝ) (P : Finset ι → ℝ) : Prop :=
  ∃ Q, IsLaw Q ∧ TwiseIndep t Q ∧ marginal Q = marginal P ∧
    ∀ f, Admissible f → c * expect P f ≤ expect Q f

/-! ### Mixing -/

theorem marginal_mix (P₀ P₁ : Finset ι → ℝ) (a b : ℝ) (i : ι) :
    marginal (fun S => a * P₀ S + b * P₁ S) i = a * marginal P₀ i + b * marginal P₁ i := by
  unfold marginal; rw [sum_add_distrib, mul_sum, mul_sum]

theorem expect_mix (P₀ P₁ f : Finset ι → ℝ) (a b : ℝ) :
    expect (fun S => a * P₀ S + b * P₁ S) f = a * expect P₀ f + b * expect P₁ f := by
  unfold expect; rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem good_mix {t : ℕ} {c : ℝ} {P₀ P₁ : Finset ι → ℝ} (h0 : Good t c P₀) (h1 : Good t c P₁)
    (i : ι) (hi : ∀ j, j ≠ i → marginal P₀ j = marginal P₁ j) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : Good t c fun S => (1 - q) * P₀ S + q * P₁ S := by
  obtain ⟨Q₀, l0, t0, m0, e0⟩ := h0
  obtain ⟨Q₁, l1, t1, m1, e1⟩ := h1
  refine ⟨fun S => (1 - q) * Q₀ S + q * Q₁ S, ⟨fun S => ?_, ?_⟩, fun V hV => ?_, ?_, fun f hf => ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.2 hq.2) (l0.nonneg S)) (mul_nonneg hq.1 (l1.nonneg S))
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, l0.total, l1.total]; ring
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, t0 V hV, t1 V hV]
    have hj : ∀ j, j ≠ i → marginal Q₀ j = marginal Q₁ j := by
      intro j hj; rw [m0, m1]; exact hi j hj
    have hj' : ∀ j, j ≠ i →
        marginal (fun S => (1 - q) * Q₀ S + q * Q₁ S) j = marginal Q₀ j := by
      intro j h; rw [marginal_mix, ← hj j h]; ring
    by_cases h : i ∈ V
    · rw [← insert_erase h]
      simp only [prod_insert (notMem_erase i V)]
      rw [prod_congr rfl fun j hj'' => (hj j (ne_of_mem_erase hj'')).symm,
        prod_congr rfl fun j hj'' => hj' j (ne_of_mem_erase hj''), marginal_mix]
      ring
    · have ne : ∀ j ∈ V, j ≠ i := fun j hj q => h (q ▸ hj)
      rw [prod_congr rfl fun j hj'' => (hj j (ne j hj'')).symm,
        prod_congr rfl fun j hj'' => hj' j (ne j hj'')]
      ring
  · funext j; rw [marginal_mix, marginal_mix, m0, m1]
  · rw [expect_mix, expect_mix]
    have a := mul_le_mul_of_nonneg_left (e0 f hf) (sub_nonneg.2 hq.2)
    have b := mul_le_mul_of_nonneg_left (e1 f hf) hq.1
    linarith

/-! ### Laws on antichains -/

/-- the support -/
noncomputable def supp (P : Finset ι → ℝ) : Finset (Finset ι) := univ.filter fun S => P S ≠ 0

theorem mem_supp {P : Finset ι → ℝ} {S : Finset ι} : S ∈ supp P ↔ P S ≠ 0 := by simp [supp]

theorem sum_supp (P g : Finset ι → ℝ) : ∑ S ∈ supp P, P S * g S = ∑ S, P S * g S := by
  refine sum_subset (subset_univ _) fun S _ h => ?_
  rw [mem_supp, not_not] at h; rw [h, zero_mul]

theorem marginal_supp (P : Finset ι → ℝ) (i : ι) : ∑ S ∈ supp P with i ∈ S, P S = marginal P i := by
  unfold marginal supp
  rw [filter_filter, sum_filter, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : P S = 0 <;> simp [h]

/-- the product law -/
def prodLaw (x : ι → ℝ) (S : Finset ι) : ℝ := (∏ i ∈ S, x i) * ∏ i ∈ univ \ S, (1 - x i)

theorem expect_prod (x : ι → ℝ) (f : Finset ι → ℝ) : expect (prodLaw x) f = ext univ x f := by
  unfold expect ext prodLaw; rw [powerset_univ]

theorem prod_box (x : ι → ℝ) (V : Finset ι) : ∑ S with V ⊆ S, prodLaw x S = ∏ i ∈ V, x i := by
  have h := ext_contains x V univ (W := ∅) (by simp) (by simp)
  rw [sdiff_empty, ← expect_prod] at h
  rw [← h, expect, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases q : V ⊆ S <;> simp [q]

theorem marginal_eq_box (P : Finset ι → ℝ) (i : ι) : marginal P i = ∑ S with {i} ⊆ S, P S := by
  unfold marginal; simp only [singleton_subset_iff]

theorem prod_law {x : ι → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) : IsLaw (prodLaw x) :=
  ⟨fun S => mul_nonneg (prod_nonneg fun i _ => (hx i).1)
    (prod_nonneg fun i _ => sub_nonneg.2 (hx i).2), by simpa using prod_box x ∅⟩

theorem prod_marginal (x : ι → ℝ) : marginal (prodLaw x) = x := by
  funext i; rw [marginal_eq_box, prod_box, prod_singleton]

theorem prod_twise (t : ℕ) (x : ι → ℝ) : TwiseIndep t (prodLaw x) := fun V _ => by
  rw [prod_box, prod_marginal]

theorem trunc_law {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i ≤ 1) (t : ℕ) :
    IsLaw (trunc t x) :=
  ⟨trunc_nonneg hx h1 t, by simpa using trunc_moment t x ∅ (by simp)⟩

theorem trunc_marginal {t : ℕ} (ht : 1 ≤ t) (x : ι → ℝ) : marginal (trunc t x) = x := by
  funext i; rw [marginal_eq_box, trunc_moment t x {i} (by simpa using ht), prod_singleton]

theorem trunc_twise {t : ℕ} (ht : 1 ≤ t) (x : ι → ℝ) : TwiseIndep t (trunc t x) := fun V hV => by
  rw [trunc_moment t x V hV, trunc_marginal ht]

theorem cc_le_one (m : ℕ) : cc m ≤ 1 := by
  unfold cc
  refine sub_le_self _ (pow_nonneg (sub_nonneg.2 ?_) m)
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h

/-- for all marginals of sum one there is a `t`-wise independent law that misses every proper
subset at most as often as the product law, and the whole set with probability at most `β` -/
def Single (t : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] (β : ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∃ Q, IsLaw Q ∧ TwiseIndep t Q ∧ marginal Q = x ∧
    (∀ U : Finset ι, U ≠ univ → ∑ S with Disjoint S U, Q S ≤ ∏ i ∈ U, (1 - x i)) ∧ Q ∅ ≤ β

theorem sum_miss_univ (Q : Finset ι → ℝ) : ∑ S with Disjoint S univ, Q S = Q ∅ := by
  rw [sum_eq_single_of_mem ∅ (by simp)]
  intro S hS hne
  exact absurd (eq_empty_of_forall_notMem fun i hi =>
    disjoint_left.1 (mem_filter.1 hS).2 hi (mem_univ i)) hne

/-- the truncated law -/
theorem single_trunc {t : ℕ} (ht : Odd t) [Nonempty ι] :
    Single t ι (T (t + 1) univ fun _ : ι => 1 / (Fintype.card ι : ℝ)) := by
  intro x x0 x1
  have hev : Even (t + 1) := ht.add_one
  have xI : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨x0 i, x1 ▸ single_le_sum (fun j _ => x0 j) (mem_univ i)⟩
  refine ⟨trunc t x, trunc_law x0 x1.le t, trunc_twise ht.pos x, trunc_marginal ht.pos x,
    fun U _ => ?_, ?_⟩
  · rw [trunc_miss]; exact (bonferroni xI U (t + 1)).1 hev
  · rw [← sum_miss_univ (trunc t x), trunc_miss]
    obtain ⟨k, hk⟩ : ∃ k, t + 1 = k + 2 := ⟨t - 1, by have := ht.pos; omega⟩
    rw [hk]; exact T_le_uniform k _ x x0 x1 rfl

theorem good_anti {t : ℕ} {β : ℝ} (hs : Single t ι β) {c : ℝ} (hn : 2 ≤ Fintype.card ι)
    (hc0 : 0 ≤ c) (hc : c ≤ cc (Fintype.card ι - 1)) (hb : c ≤ 1 - β)
    {P : Finset ι → ℝ} (hP : IsLaw P)
    (anti : ∀ S ∈ supp P, ∀ R ∈ supp P, S ⊆ R → S = R) : Good t c P := by
  have pos : ∀ S ∈ supp P, 0 < P S := fun S hS =>
    lt_of_le_of_ne (hP.nonneg S) (Ne.symm (mem_supp.1 hS))
  by_cases h2 : ∃ S ∈ supp P, 2 ≤ #S
  · refine ⟨prodLaw (marginal P), prod_law (marginal_mem hP), prod_twise t _, prod_marginal _,
      fun f hf => ?_⟩
    have h1 : ∑ S ∈ supp P, P S ≤ 1 := by
      rw [← hP.total]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => hP.nonneg S
    have k := key anti h2 pos h1 hf.nonneg hf.mono hf.submod
    rw [sum_supp] at k
    simp only [marginal_supp] at k
    rw [expect_prod]
    refine le_trans (mul_le_mul_of_nonneg_right hc (expect_nonneg hP hf)) ?_
    exact k
  · push_neg at h2
    by_cases he : ∅ ∈ supp P
    · -- the point mass at the empty set
      have only : ∀ S, S ≠ ∅ → P S = 0 := by
        intro S hS; by_contra q
        exact hS (anti ∅ he S (mem_supp.2 q) (empty_subset S)).symm
      have mz : ∀ i, marginal P i = 0 := fun i => sum_eq_zero fun S hS =>
        only S (by rintro rfl; simp at hS)
      refine ⟨P, hP, fun V _ => ?_, rfl, fun f hf => ?_⟩
      · rcases V.eq_empty_or_nonempty with q | ⟨i, hi⟩
        · subst q; simpa using hP.total
        · rw [prod_eq_zero hi (mz i)]
          exact sum_eq_zero fun S hS => only S (by
            rintro rfl; exact notMem_empty i ((mem_filter.1 hS).2 hi))
      · have := expect_nonneg hP hf
        nlinarith [cc_le_one (Fintype.card ι - 1)]
    · -- all sets are singletons
      have c1 : ∀ S ∈ supp P, #S = 1 := fun S hS => by
        have a := h2 S hS
        have b : 0 < #S := card_pos.2 (nonempty_iff_ne_empty.2 fun q => he (q ▸ hS))
        omega
      set x := marginal P with hx
      have xs : ∀ i, x i = P {i} := by
        intro i
        have e : x i = ∑ S with i ∈ S, P S := rfl
        rw [e]
        have hi : ({i} : Finset ι) ∈ univ.filter fun S : Finset ι => i ∈ S :=
          mem_filter.2 ⟨mem_univ _, mem_singleton_self i⟩
        refine sum_eq_single_of_mem ({i} : Finset ι) hi fun S hS hne => ?_
        by_contra q
        obtain ⟨a, ha⟩ := card_eq_one.1 (c1 S (mem_supp.2 q))
        rw [mem_filter, ha, mem_singleton] at hS
        exact hne (by rw [ha, hS.2])
      have sing (g : Finset ι → ℝ) : ∑ S, P S * g S = ∑ i, x i * g {i} := by
        rw [← sum_supp]
        have hinj : Set.InjOn (fun i : ι => ({i} : Finset ι)) (univ : Finset ι) :=
          fun a _ b _ h => singleton_injective h
        have e : ∑ i, x i * g {i} = ∑ S ∈ univ.image fun i : ι => ({i} : Finset ι), P S * g S := by
          rw [sum_image hinj]; exact sum_congr rfl fun i _ => by rw [xs]
        rw [e]
        refine sum_subset (fun S hS => ?_) fun S _ hS => ?_
        · obtain ⟨a, ha⟩ := card_eq_one.1 (c1 S hS)
          exact mem_image.2 ⟨a, mem_univ a, ha.symm⟩
        · rw [mem_supp, not_not] at hS; rw [hS, zero_mul]
      have x0 : ∀ i, 0 ≤ x i := fun i => (marginal_mem hP i).1
      have x1 : ∑ i, x i = 1 := by
        have := sing fun _ => 1
        simp only [mul_one] at this
        rw [← this, hP.total]
      obtain ⟨Q, hQ, tQ, mQ, missQ, eQ⟩ := hs x x0 x1
      refine ⟨Q, hQ, tQ, mQ, fun f hf => ?_⟩
      have H : ∀ U ⊆ (univ : Finset ι), c * ∑ i ∈ U, x i
          ≤ ∑ B ∈ (univ : Finset (Finset ι)) with ¬ Disjoint B U, Q B := by
        intro U _
        have e1 : ∑ B ∈ (univ : Finset (Finset ι)) with ¬ Disjoint B U, Q B
            = 1 - ∑ B with Disjoint B U, Q B := by
          rw [← hQ.total, ← sum_filter_add_sum_filter_not univ (fun B => Disjoint B U)]
          ring
        rw [e1]
        by_cases hU : U = univ
        · subst hU
          rw [x1, mul_one, sum_miss_univ]
          linarith
        · obtain ⟨j, hj⟩ : ∃ j, j ∉ U := by
            by_contra q; push_neg at q; exact hU (eq_univ_of_forall q)
          have b1 := missQ U hU
          set s : Finset ι := univ.erase j with hs
          have sc : #s = Fintype.card ι - 1 := by
            rw [hs, card_erase_of_mem (mem_univ j), card_univ]
          have hUs : U ⊆ s := fun i hi => mem_erase.2 ⟨fun q => hj (q ▸ hi), mem_univ i⟩
          let y : ι → ℝ := fun i => if i ∈ U then x i else 0
          have y1 : ∑ i ∈ s, y i = ∑ i ∈ U, x i := by
            rw [← sum_subset hUs fun i _ hi => by simp [y, hi]]
            exact sum_congr rfl fun i hi => by simp [y, hi]
          have y2 : ∏ i ∈ s, (1 - y i) = ∏ i ∈ U, (1 - x i) := by
            rw [← prod_subset hUs fun i _ hi => by simp [y, hi]]
            exact prod_congr rfl fun i hi => by simp [y, hi]
          have a2 := amgm s (by omega) (P := y) fun i _ => by
            by_cases q : i ∈ U
            · simpa [y, q] using (marginal_mem hP i).2
            · simp [y, q]
          rw [y1, y2, sc] at a2
          have u0 : 0 ≤ ∑ i ∈ U, x i := sum_nonneg fun i _ => x0 i
          have a4 := cc_lin (m := Fintype.card ι - 1) (by omega) u0
            ((sum_le_sum_of_subset_of_nonneg (subset_univ U) fun i _ _ => x0 i).trans x1.le)
          have a5 := mul_le_mul_of_nonneg_right hc u0
          linarith
      have L := layer (𝒜 := (univ : Finset ι)) (𝔅 := univ) (w := Q)
        (fun B _ => hQ.nonneg B) H _ (fun i => f {i}) f (fun i _ => hf.nonneg _)
        (fun B _ => hf.nonneg _)
        (fun B _ i hi _ => hf.mono (singleton_subset_iff.2 hi)) rfl
      unfold expect
      rw [sing f]
      exact L

/-! ### Comparable sets that differ in one element -/

theorem sum_delta (P g : Finset ι → ℝ) (S R : Finset ι) (a b : ℝ) :
    ∑ T, (P T + (if T = S then a else 0) + (if T = R then b else 0)) * g T
      = ∑ T, P T * g T + a * g S + b * g R := by
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

theorem marginal_eq (P : Finset ι → ℝ) (i : ι) :
    marginal P i = ∑ S, P S * if i ∈ S then 1 else 0 := by
  unfold marginal; rw [sum_filter]; exact sum_congr rfl fun S _ => by by_cases h : i ∈ S <;> simp [h]

theorem total_eq (P : Finset ι → ℝ) : ∑ S, P S = ∑ S, P S * 1 := by simp

theorem good_chain {t : ℕ} {β : ℝ} (hs : Single t ι β) {c : ℝ} (hn : 2 ≤ Fintype.card ι)
    (hc0 : 0 ≤ c) (hc : c ≤ cc (Fintype.card ι - 1)) (hb : c ≤ 1 - β) :
    ∀ (m : ℕ) (P : Finset ι → ℝ), IsLaw P →
      (∀ S ∈ supp P, ∀ R ∈ supp P, S ⊆ R → S ≠ R → #R = #S + 1) → #(supp P) = m → Good t c P := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro P hP hcov hm
    by_cases anti : ∀ S ∈ supp P, ∀ R ∈ supp P, S ⊆ R → S = R
    · exact good_anti hs hn hc0 hc hb hP anti
    push_neg at anti
    obtain ⟨S, hS, R, hR, hSR, hne⟩ := anti
    have hcard := hcov S hS R hR hSR hne
    obtain ⟨i, hi⟩ : ∃ i, R \ S = {i} := card_eq_one.1 (by
      rw [card_sdiff_of_subset hSR]; omega)
    have hiR : i ∈ R := (mem_sdiff.1 (hi ▸ mem_singleton_self i)).1
    have hiS : i ∉ S := (mem_sdiff.1 (hi ▸ mem_singleton_self i)).2
    have same : ∀ j, j ≠ i → (j ∈ S ↔ j ∈ R) := by
      intro j hj
      refine ⟨fun h => hSR h, fun h => ?_⟩
      by_contra q
      have : j ∈ R \ S := mem_sdiff.2 ⟨h, q⟩
      rw [hi, mem_singleton] at this
      exact hj this
    have a0 : 0 < P S := lt_of_le_of_ne (hP.nonneg S) (Ne.symm (mem_supp.1 hS))
    have b0 : 0 < P R := lt_of_le_of_ne (hP.nonneg R) (Ne.symm (mem_supp.1 hR))
    set u := P S with hu
    set v := P R with hv
    let P₀ : Finset ι → ℝ := fun T => P T + (if T = S then v else 0) + (if T = R then -v else 0)
    let P₁ : Finset ι → ℝ := fun T => P T + (if T = S then -u else 0) + (if T = R then u else 0)
    have l0 : IsLaw P₀ := by
      refine ⟨fun T => ?_, ?_⟩
      · by_cases q : T = R
        · subst q; simp [P₀, hne.symm, ← hv]
        · by_cases q' : T = S
          · subst q'; simp [P₀, hne]; linarith
          · simpa [P₀, q, q'] using hP.nonneg T
      · rw [total_eq, sum_delta, ← total_eq, hP.total]; ring
    have l1 : IsLaw P₁ := by
      refine ⟨fun T => ?_, ?_⟩
      · by_cases q : T = R
        · subst q; simp [P₁, hne.symm]; linarith
        · by_cases q' : T = S
          · subst q'; simp [P₁, hne, ← hu]
          · simpa [P₁, q, q'] using hP.nonneg T
      · rw [total_eq, sum_delta, ← total_eq, hP.total]; ring
    have s0 : supp P₀ ⊆ (supp P).erase R := by
      intro T hT
      rw [mem_supp] at hT
      refine mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl; exact hT (by simp [P₀, hne.symm, ← hv])
      · rw [mem_supp]; intro q
        by_cases q1 : T = S
        · subst q1; linarith
        · by_cases q2 : T = R
          · subst q2; linarith
          · exact hT (by simp [P₀, q1, q2, q])
    have s1 : supp P₁ ⊆ (supp P).erase S := by
      intro T hT
      rw [mem_supp] at hT
      refine mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl; exact hT (by simp [P₁, hne, ← hu])
      · rw [mem_supp]; intro q
        by_cases q1 : T = S
        · subst q1; linarith
        · by_cases q2 : T = R
          · subst q2; linarith
          · exact hT (by simp [P₁, q1, q2, q])
    have g0 : Good t c P₀ := by
      refine ih #(supp P₀) ?_ P₀ l0 (fun A hA B hB => hcov A (mem_of_mem_erase (s0 hA)) B
        (mem_of_mem_erase (s0 hB))) rfl
      rw [← hm]
      exact (card_le_card s0).trans_lt (card_erase_lt_of_mem hR)
    have g1 : Good t c P₁ := by
      refine ih #(supp P₁) ?_ P₁ l1 (fun A hA B hB => hcov A (mem_of_mem_erase (s1 hA)) B
        (mem_of_mem_erase (s1 hB))) rfl
      rw [← hm]
      exact (card_le_card s1).trans_lt (card_erase_lt_of_mem hS)
    have huv : 0 < u + v := by linarith
    have mx := good_mix g0 g1 i (fun j hj => by
      rw [marginal_eq, marginal_eq, sum_delta, sum_delta]
      by_cases q : j ∈ S
      · simp [q, (same j hj).1 q]
      · have q2 : j ∉ R := fun h => q ((same j hj).2 h)
        simp [q, q2]) (q := v / (u + v))
      ⟨by positivity, by rw [div_le_one huv]; linarith⟩
    convert mx using 1
    funext T
    by_cases q : T = R
    · subst q; simp only [P₀, P₁, hne.symm, if_true, if_false, ← hv]; field_simp; ring
    · by_cases q' : T = S
      · subst q'; simp only [P₀, P₁, hne, if_true, if_false, ← hu]; field_simp; ring
      · simp only [P₀, P₁, q, q', if_false]; ring

/-! ### Uncrossing -/

theorem uncross {P : Finset ι → ℝ} (hP : IsLaw P) : ∃ L : Finset ι → ℝ, IsLaw L ∧
    marginal L = marginal P ∧ (∀ f, Admissible f → expect P f ≤ expect L f) ∧
    ∀ S ∈ supp L, ∀ R ∈ supp L, S ⊆ R → S ≠ R → #R = #S + 1 := by
  let K : Set (Finset ι → ℝ) := {L | IsLaw L ∧ marginal L = marginal P ∧
    ∀ f, Admissible f → expect P f ≤ expect L f}
  have cont (g : Finset ι → ℝ) : Continuous fun L : Finset ι → ℝ => ∑ S, L S * g S :=
    continuous_finset_sum _ fun S _ => (continuous_apply S).mul continuous_const
  have Kc : IsClosed K := by
    have e : K = (⋂ S, {L : Finset ι → ℝ | 0 ≤ L S}) ∩ {L | ∑ S, L S * 1 = 1} ∩
        (⋂ i, {L | (∑ S, L S * if i ∈ S then 1 else 0) = marginal P i}) ∩
        ⋂ f : {f : Finset ι → ℝ // Admissible f}, {L | expect P f ≤ ∑ S, L S * f.1 S} := by
      ext L
      simp only [K, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨⟨h1.nonneg, by simpa using h1.total⟩, fun i => by rw [← marginal_eq, h2]⟩,
          fun f => h3 f.1 f.2⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, by simpa using h2⟩, funext fun i => by rw [marginal_eq, h3], fun f hf => h4 ⟨f, hf⟩⟩
    rw [e]
    refine ((IsClosed.inter (isClosed_iInter fun S => ?_) ?_).inter
      (isClosed_iInter fun i => ?_)).inter (isClosed_iInter fun f => ?_)
    · exact isClosed_le continuous_const (continuous_apply S)
    · exact isClosed_eq (cont _) continuous_const
    · exact isClosed_eq (cont _) continuous_const
    · exact isClosed_le continuous_const (cont _)
  have Kb : K ⊆ Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
    rintro L ⟨h, _, _⟩ S _
    exact ⟨h.nonneg S, h.total ▸ single_le_sum (fun R _ => h.nonneg R) (mem_univ S)⟩
  have Kk : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset Kc Kb
  obtain ⟨L, hL, hmin⟩ := Kk.exists_isMinOn ⟨P, hP, rfl, fun f _ => le_refl _⟩
    (cont fun S => (#S : ℝ) ^ 2).continuousOn
  refine ⟨L, hL.1, hL.2.1, hL.2.2, fun S hS R hR hSR hne => ?_⟩
  by_contra hcard
  have hlt : #S < #R := card_lt_card (hSR.ssubset_of_ne hne)
  have h2 : #S + 2 ≤ #R := by omega
  obtain ⟨i, hiR, hiS⟩ := exists_of_ssubset (hSR.ssubset_of_ne hne)
  have a0 : 0 < L S := lt_of_le_of_ne (hL.1.nonneg S) (Ne.symm (mem_supp.1 hS))
  have b0 : 0 < L R := lt_of_le_of_ne (hL.1.nonneg R) (Ne.symm (mem_supp.1 hR))
  set ε := min (L S) (L R) with hε
  have ε0 : 0 < ε := lt_min a0 b0
  let M : Finset ι → ℝ := fun T => L T + (if T = S then -ε else 0) + (if T = R then -ε else 0)
  let L' : Finset ι → ℝ := fun T => M T + (if T = insert i S then ε else 0)
    + (if T = R.erase i then ε else 0)
  have val (g : Finset ι → ℝ) : ∑ T, L' T * g T
      = ∑ T, L T * g T + ε * (g (insert i S) + g (R.erase i) - g S - g R) := by
    rw [sum_delta, sum_delta]; ring
  have M0 : ∀ T, 0 ≤ M T := by
    intro T
    by_cases q : T = S
    · subst q
      have := min_le_left (L T) (L R)
      simp only [M, hne, if_true, if_false]; linarith
    · by_cases q' : T = R
      · subst q'
        have := min_le_right (L S) (L T)
        simp only [M, q, if_true, if_false]; linarith
      · simpa [M, q, q'] using hL.1.nonneg T
  have hL' : L' ∈ K := by
    refine ⟨⟨fun T => ?_, ?_⟩, ?_, fun f hf => ?_⟩
    · have := M0 T
      simp only [L']
      split_ifs <;> linarith
    · rw [total_eq, val, ← total_eq, hL.1.total]; ring
    · rw [← hL.2.1]; funext j
      rw [marginal_eq, marginal_eq, val]
      by_cases q : j = i
      · subst q; simp [hiR, hiS]
      · by_cases q1 : j ∈ S
        · simp [q, q1, hSR q1]
        · by_cases q2 : j ∈ R <;> simp [q, q1, q2]
    · refine (hL.2.2 f hf).trans ?_
      unfold expect
      rw [val]
      have h := hf.submod (insert i S) (R.erase i)
      have e1 : insert i S ∪ R.erase i = R := by
        ext j; simp only [mem_union, mem_insert, mem_erase]
        constructor
        · rintro ((rfl | h) | h); exacts [hiR, hSR h, h.2]
        · intro h; by_cases q : j = i
          · exact Or.inl (Or.inl q)
          · exact Or.inr ⟨q, h⟩
      have e2 : insert i S ∩ R.erase i = S := by
        ext j; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨h | h, q, _⟩; exacts [absurd h q, h]
        · intro h; exact ⟨Or.inr h, fun q => hiS (q ▸ h), hSR h⟩
      rw [e1, e2] at h
      nlinarith
  have := hmin hL'
  simp only [Set.mem_setOf_eq] at this
  rw [val] at this
  rw [card_insert_of_notMem hiS, card_erase_of_mem hiR] at this
  have hr : ((#R - 1 : ℕ) : ℝ) = (#R : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hr] at this
  have h3 : (#S : ℝ) + 2 ≤ #R := by exact_mod_cast h2
  push_cast at this
  nlinarith

/-- every law on the subsets of an `n`-element set can be replaced by a `t`-wise independent law
with the same marginals that keeps the fraction `c` of the expectations of all admissible functions
at once -/
theorem simultaneous {t : ℕ} {β : ℝ} (hs : Single t ι β) {c : ℝ} (hn : 2 ≤ Fintype.card ι)
    (hc0 : 0 ≤ c) (hc : c ≤ cc (Fintype.card ι - 1)) (hb : c ≤ 1 - β)
    {P : Finset ι → ℝ} (hP : IsLaw P) : Good t c P := by
  obtain ⟨L, l, m, e, h⟩ := uncross hP
  obtain ⟨Q, q1, q2, q3, q4⟩ := good_chain hs hn hc0 hc hb _ L l h rfl
  exact ⟨Q, q1, q2, q3.trans m, fun f hf =>
    (mul_le_mul_of_nonneg_left (e f hf) hc0).trans (q4 f hf)⟩

end LimitedGap
