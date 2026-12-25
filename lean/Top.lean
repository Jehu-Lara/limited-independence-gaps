import Final

/-!
# `(n-1)`-wise independence on `n` elements

All `(n-1)`-wise independent laws with given marginals differ from the product law by a multiple of
`(-1)^|S|`. This gives the exact gap for `t = n - 1`.
-/

open Finset

namespace LimitedGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Alternating sums -/

theorem sgn_zero (a : ι) (p : Finset ι → Prop) [DecidablePred p]
    (hp : ∀ S, a ∉ S → (p (insert a S) ↔ p S)) : ∑ S with p S, (-1 : ℝ) ^ #S = 0 := by
  rw [sum_filter, ← powerset_univ, ← insert_erase (mem_univ a),
    sum_powerset_insert (notMem_erase a univ), ← sum_add_distrib]
  refine sum_eq_zero fun S hS => ?_
  have ha : a ∉ S := fun h => notMem_erase a univ (mem_powerset.1 hS h)
  rw [card_insert_of_notMem ha]
  by_cases h : p S
  · rw [if_pos h, if_pos ((hp S ha).2 h)]; ring
  · rw [if_neg h, if_neg (fun q => h ((hp S ha).1 q))]; ring

theorem sgn_box {V : Finset ι} (hV : V ≠ univ) : ∑ S with V ⊆ S, (-1 : ℝ) ^ #S = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ V := by
    by_contra q; push_neg at q; exact hV (eq_univ_of_forall q)
  exact sgn_zero a _ fun S _ => subset_insert_iff_of_notMem ha

theorem sgn_miss {U : Finset ι} (hU : U ≠ univ) : ∑ S with Disjoint S U, (-1 : ℝ) ^ #S = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ U := by
    by_contra q; push_neg at q; exact hU (eq_univ_of_forall q)
  refine sgn_zero a _ fun S _ => ?_
  rw [disjoint_insert_left]; exact and_iff_right ha

theorem prod_miss (x : ι → ℝ) (U : Finset ι) :
    ∑ S with Disjoint S U, prodLaw x S = ∏ i ∈ U, (1 - x i) := by
  have h := ext_miss x U univ
  rw [univ_inter, ← expect_prod] at h
  rw [← h, expect, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases q : Disjoint S U <;> simp [q]

/-- the product law, shifted by a multiple of the sign -/
def shift (x : ι → ℝ) (θ : ℝ) (S : Finset ι) : ℝ := prodLaw x S - θ * (-1) ^ #S

theorem ne_univ_of_card {V : Finset ι} (h : #V ≤ Fintype.card ι - 1) (hn : 1 ≤ Fintype.card ι) :
    V ≠ univ := by
  rintro rfl; rw [card_univ] at h; omega

theorem shift_box (x : ι → ℝ) (θ : ℝ) {V : Finset ι} (hV : V ≠ univ) :
    ∑ S with V ⊆ S, shift x θ S = ∏ i ∈ V, x i := by
  unfold shift; rw [sum_sub_distrib, ← mul_sum, sgn_box hV, prod_box]; ring

theorem shift_marginal (x : ι → ℝ) (θ : ℝ) (hn : 2 ≤ Fintype.card ι) :
    marginal (shift x θ) = x := by
  funext i
  rw [marginal_eq_box, shift_box x θ (ne_univ_of_card (by rw [card_singleton]; omega) (by omega)),
    prod_singleton]

theorem prod_empty_mass (x : ι → ℝ) : prodLaw x ∅ = ∏ i, (1 - x i) := by simp [prodLaw]

/-- laws of single elements for `t = n - 1`, given a bound for all even sets -/
theorem single_shift (hn : 2 ≤ Fintype.card ι) {β : ℝ}
    (H : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∀ S : Finset ι, Even #S →
      ∏ i, (1 - x i) - prodLaw x S ≤ β) : Single (Fintype.card ι - 1) ι β := by
  intro x x0 x1
  have xI : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨x0 i, x1 ▸ single_le_sum (fun j _ => x0 j) (mem_univ i)⟩
  obtain ⟨S₀, h0, hmin⟩ := exists_min_image (univ.filter fun S : Finset ι => Even #S) (prodLaw x)
    ⟨∅, by simp⟩
  have h0' : Even #S₀ := (mem_filter.1 h0).2
  have hm := (prod_law xI).nonneg
  have mU := shift_marginal x (prodLaw x S₀) hn
  refine ⟨shift x (prodLaw x S₀), ⟨fun S => ?_, ?_⟩, fun V hV => ?_, mU, fun U hU => ?_, ?_⟩
  · unfold shift
    rcases Nat.even_or_odd #S with h | h
    · rw [h.neg_one_pow]; linarith [hmin S (mem_filter.2 ⟨mem_univ S, h⟩)]
    · rw [h.neg_one_pow]; linarith [hm S, hm S₀]
  · have := shift_box x (prodLaw x S₀) (V := ∅)
      (ne_univ_of_card (by simp) (by omega))
    simpa using this
  · rw [shift_box x _ (ne_univ_of_card hV (by omega)), mU]
  · unfold shift
    rw [sum_sub_distrib, ← mul_sum, sgn_miss hU, prod_miss, mul_zero, sub_zero]
  · unfold shift
    rw [card_empty, pow_zero, mul_one, prod_empty_mass]
    exact H x x0 x1 S₀ h0'

/-- every `(n-1)`-wise independent law is a shift of the product law -/
theorem empty_ge_top (hn : 1 ≤ Fintype.card ι) {Q : Finset ι → ℝ} (hQ : IsLaw Q)
    (hi : TwiseIndep (Fintype.card ι - 1) Q) {S : Finset ι} (hS : Even #S) :
    ∏ i, (1 - marginal Q i) - prodLaw (marginal Q) S ≤ Q ∅ := by
  set x := marginal Q with hx
  set κ : ℝ := (Q univ - prodLaw x univ) * (-1) ^ #(univ : Finset ι) with hκ
  have sq : ((-1 : ℝ) ^ #(univ : Finset ι)) * (-1) ^ #(univ : Finset ι) = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨_, rfl⟩
  have key : ∀ (m : ℕ) (S : Finset ι), #(univ \ S) = m → Q S - prodLaw x S - κ * (-1) ^ #S = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro S hSm
      by_cases hu : S = univ
      · subst hu; rw [hκ, mul_assoc, sq]; ring
      · have h1 : ∑ R with S ⊆ R, (Q R - prodLaw x R - κ * (-1) ^ #R) = 0 := by
          have hc : #S ≤ Fintype.card ι - 1 := by
            have := card_lt_univ_of_notMem (s := S) (x := (not_forall.1 fun q =>
              hu (eq_univ_of_forall q)).choose) (not_forall.1 fun q =>
              hu (eq_univ_of_forall q)).choose_spec
            omega
          rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sgn_box hu, prod_box, hi S hc]; ring
        rw [sum_eq_single_of_mem S (by simp)] at h1
        · exact h1
        · intro R hR hne
          have hSR := (mem_filter.1 hR).2
          refine ih #(univ \ R) ?_ R rfl
          rw [← hSm]
          refine card_lt_card ⟨sdiff_subset_sdiff subset_rfl hSR, fun q => hne ?_⟩
          refine subset_antisymm (fun i hi => ?_) hSR
          by_contra hiS
          exact (mem_sdiff.1 (q (mem_sdiff.2 ⟨mem_univ i, hiS⟩))).2 hi
  have k1 := key _ ∅ rfl
  have k2 := key _ S rfl
  rw [card_empty, pow_zero, prod_empty_mass] at k1
  rw [hS.neg_one_pow] at k2
  linarith [hQ.nonneg S]

/-! ### Two inequalities for products -/

omit [Fintype ι] in
theorem prod_flip {x : ι → ℝ} {R : Finset ι} (x0 : ∀ i ∈ R, 0 ≤ x i) (x1 : ∑ i ∈ R, x i ≤ 1)
    (hR : #R ≠ 1) : ∏ i ∈ R, x i ≤ ∏ i ∈ R, (1 - x i) := by
  by_cases h : ∀ i ∈ R, x i ≤ 1 / 2
  · exact prod_le_prod x0 fun i hi => by linarith [h i hi]
  · push_neg at h
    obtain ⟨k, hk, hk2⟩ := h
    obtain ⟨l, hl, hlk⟩ : ∃ l ∈ R, l ≠ k := by
      have : 0 < #R := card_pos.2 ⟨k, hk⟩
      exact exists_mem_ne (by omega) k
    have pair : ∀ i ∈ R, i ≠ k → x i + x k ≤ 1 := by
      intro i hi hne
      rw [← add_sum_erase R x hk] at x1
      have := single_le_sum (fun j hj => x0 j (mem_of_mem_erase hj)) (mem_erase.2 ⟨hne, hi⟩)
      linarith
    have hl' : l ∈ R.erase k := mem_erase.2 ⟨hlk, hl⟩
    rw [← mul_prod_erase R x hk, ← mul_prod_erase R (fun i => 1 - x i) hk,
      ← mul_prod_erase _ x hl', ← mul_prod_erase _ (fun i => 1 - x i) hl', ← mul_assoc, ← mul_assoc]
    have a := x0 k hk
    have b := x0 l hl
    have c := pair l hl hlk
    refine mul_le_mul (by nlinarith) (prod_le_prod (fun i hi => ?_) fun i hi => ?_)
      (prod_nonneg fun i hi => ?_) (mul_nonneg (by linarith) (by linarith))
    · exact x0 i (mem_of_mem_erase (mem_of_mem_erase hi))
    · have := pair i (mem_of_mem_erase (mem_of_mem_erase hi))
        (ne_of_mem_erase (mem_of_mem_erase hi))
      linarith
    · exact x0 i (mem_of_mem_erase (mem_of_mem_erase hi))

omit [Fintype ι] in
/-- the difference of the two products is largest at the constant vector -/
theorem prod_smooth (E : Finset ι) (hE : Even #E) (c : ℝ) (hc : 0 ≤ c) : ∀ (m : ℕ) (x : ι → ℝ),
    (∀ i ∈ E, 0 ≤ x i) → ∑ i ∈ E, x i ≤ 1 → ∑ i ∈ E, x i = ∑ _i ∈ E, c → #{i ∈ E | x i ≠ c} = m →
    ∏ i ∈ E, (1 - x i) - ∏ i ∈ E, x i ≤ (1 - c) ^ #E - c ^ #E := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x x0 x1 hs hm
    by_cases hall : ∀ i ∈ E, x i = c
    · rw [prod_congr rfl hall, prod_congr rfl fun i hi => by rw [hall i hi], prod_const, prod_const]
    · push_neg at hall
      obtain ⟨i, hiE, hi⟩ : ∃ i ∈ E, x i < c := by
        by_contra q; push_neg at q
        obtain ⟨i, hiE, hi⟩ := hall
        linarith [sum_lt_sum q ⟨i, hiE, lt_of_le_of_ne (q i hiE) (Ne.symm hi)⟩]
      obtain ⟨j, hjE, hj⟩ : ∃ j ∈ E, c < x j := by
        by_contra q; push_neg at q
        obtain ⟨i, hiE, hi⟩ := hall
        linarith [sum_lt_sum q ⟨i, hiE, lt_of_le_of_ne (q i hiE) hi⟩]
      have hij : i ≠ j := by rintro rfl; linarith
      set W : Finset ι := (E.erase i).erase j with hW
      have hjE' : j ∈ E.erase i := mem_erase.2 ⟨hij.symm, hjE⟩
      have hiW : i ∉ W := by simp [hW]
      have hjW : j ∉ W := by simp [hW]
      have hWE : ∀ l ∈ W, l ∈ E := fun l hl => mem_of_mem_erase (mem_of_mem_erase hl)
      set y : ι → ℝ := fun l => if l = i then c else if l = j then x i + x j - c else x l with hy
      have yi : y i = c := by simp [hy]
      have yj : y j = x i + x j - c := by simp [hy, hij.symm]
      have yW : ∀ l ∈ W, y l = x l := by
        intro l hl
        have h1 : l ≠ i := fun q => hiW (q ▸ hl)
        have h2 : l ≠ j := fun q => hjW (q ▸ hl)
        simp [hy, h1, h2]
      have sp (g : ι → ℝ) : ∑ l ∈ E, g l = g i + (g j + ∑ l ∈ W, g l) := by
        rw [hW, add_sum_erase _ g hjE', add_sum_erase _ g hiE]
      have pp (g : ι → ℝ) : ∏ l ∈ E, g l = g i * (g j * ∏ l ∈ W, g l) := by
        rw [hW, mul_prod_erase _ g hjE', mul_prod_erase _ g hiE]
      have hsum : ∑ l ∈ E, y l = ∑ l ∈ E, x l := by
        rw [sp, sp, yi, yj, sum_congr rfl yW]; ring
      have hy0 : ∀ l ∈ E, 0 ≤ y l := by
        intro l hl
        by_cases h1 : l = i
        · rw [h1, yi]; exact hc
        · by_cases h2 : l = j
          · rw [h2, yj]; linarith [x0 i hiE]
          · simpa [hy, h1, h2] using x0 l hl
      have hcard : #{l ∈ E | y l ≠ c} < m := by
        rw [← hm]
        refine card_lt_card ⟨fun l hl => ?_, fun q => ?_⟩
        · rw [mem_filter] at hl ⊢
          refine ⟨hl.1, ?_⟩
          by_cases h1 : l = i
          · exact absurd (h1 ▸ yi) hl.2
          · by_cases h2 : l = j
            · rw [h2]; exact ne_of_gt hj
            · simpa [hy, h1, h2] using hl.2
        · exact (mem_filter.1 (q (mem_filter.2 ⟨hiE, ne_of_lt hi⟩))).2 yi
      refine le_trans ?_ (ih _ hcard y hy0 (hsum ▸ x1) (hsum.trans hs) rfl)
      have e7 : ∏ l ∈ W, (1 - y l) = ∏ l ∈ W, (1 - x l) :=
        prod_congr rfl fun l hl => by rw [yW l hl]
      rw [pp, pp, pp, pp, yi, yj, prod_congr rfl yW, e7]
      have c1 : #W ≠ 1 := by
        have : #W = #E - 1 - 1 := by rw [hW, card_erase_of_mem hjE', card_erase_of_mem hiE]
        obtain ⟨r, hr⟩ := hE
        omega
      have sW : ∑ l ∈ W, x l ≤ 1 := by
        rw [sp] at x1; linarith [x0 i hiE, x0 j hjE]
      have fl := prod_flip (fun l hl => x0 l (hWE l hl)) sW c1
      have : 0 ≤ (c - x i) * (x j - c) * (∏ l ∈ W, (1 - x l) - ∏ l ∈ W, x l) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.2 fl)
      nlinarith

/-! ### A numerical inequality -/

theorem three_pow (k : ℕ) (hk : 3 ≤ k) : (k + 1) ^ 2 ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ 3 k]; nlinarith

theorem star_top {m : ℕ} (hm : 4 ≤ m) :
    (1 - 1 / (m : ℝ)) ^ m + m * (1 / ((m : ℝ) + 1)) ^ (m + 1)
      ≤ (1 - 1 / ((m : ℝ) + 1)) ^ (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
  push_cast
  set a : ℝ := (k : ℝ) with ha
  have h1 : (0 : ℝ) < a := by linarith
  have h2 : (0 : ℝ) < a + 1 := by linarith
  have h3 : (0 : ℝ) < a + 1 + 1 := by linarith
  have e1 : 1 - 1 / (a + 1) = a / (a + 1) := by field_simp; ring
  have e2 : 1 - 1 / (a + 1 + 1) = (a + 1) / (a + 1 + 1) := by field_simp; ring
  rw [e1, e2]
  -- Bernoulli
  have hb := one_add_mul_le_pow (a := 1 / (a * (a + 2))) (by
    have : 0 < 1 / (a * (a + 2)) := by positivity
    linarith) (k + 1)
  have e3 : (a + 1) / (a + 1 + 1) = a / (a + 1) * (1 + 1 / (a * (a + 2))) := by
    field_simp; ring
  have hv : 0 < (a / (a + 1)) ^ (k + 1) := by positivity
  have s1 : (a / (a + 1)) ^ (k + 1) * (1 + 1 / ((a + 2) ^ 2 * a))
      ≤ ((a + 1) / (a + 1 + 1)) ^ (k + 1 + 1) := by
    rw [pow_succ _ (k + 1)]
    nth_rewrite 1 [e3]
    rw [mul_pow]
    have : (1 + 1 / ((a + 2) ^ 2 * a))
        = (1 + ((k + 1 : ℕ) : ℝ) * (1 / (a * (a + 2)))) * ((a + 1) / (a + 1 + 1)) := by
      push_cast; rw [← ha]; field_simp; ring
    rw [this, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (by positivity)) hv.le
  -- the remaining term
  have p1 : ((a + 1) ^ 2 : ℝ) ≤ 3 ^ k := by
    rw [ha]; exact_mod_cast three_pow k (by omega)
  have p2 : (a + 1) ^ 2 * (a + 1) ^ k ≤ (a * (a + 2)) ^ k := by
    calc (a + 1) ^ 2 * (a + 1) ^ k ≤ 3 ^ k * (a + 1) ^ k :=
          mul_le_mul_of_nonneg_right p1 (by positivity)
      _ = (3 * (a + 1)) ^ k := by rw [mul_pow]
      _ ≤ (a * (a + 2)) ^ k := pow_le_pow_left₀ (by positivity) (by nlinarith) k
  have s2 : (a + 1) * (1 / (a + 1 + 1)) ^ (k + 1 + 1)
      ≤ (a / (a + 1)) ^ (k + 1) * (1 / ((a + 2) ^ 2 * a)) := by
    have e4 : a + 1 + 1 = a + 2 := by ring
    rw [e4, div_pow, div_pow, one_pow, mul_one_div, div_mul_div_comm, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc (a + 1) * ((a + 1) ^ (k + 1) * ((a + 2) ^ 2 * a))
        = ((a + 1) ^ 2 * (a + 1) ^ k) * ((a + 2) ^ 2 * a) := by ring
      _ ≤ (a * (a + 2)) ^ k * ((a + 2) ^ 2 * a) := mul_le_mul_of_nonneg_right p2 (by positivity)
      _ = a ^ (k + 1) * (a + 2) ^ (k + 1 + 1) := by rw [mul_pow]; ring
  linarith

/-! ### The theorem for even `n` -/

/-- upper and lower bound together -/
theorem gap_of_single {t : ℕ} {β : ℝ} (hn : 2 ≤ Fintype.card ι) (hs : Single t ι β) (h1 : β < 1)
    (hstar : (1 - 1 / ((Fintype.card ι - 1 : ℕ) : ℝ)) ^ (Fintype.card ι - 1) ≤ β)
    {x : ι → ℝ} (x0 : ∀ i, 0 ≤ x i) (x1 : ∑ i, x i = 1)
    (hx : ∀ Q, IsLaw Q → TwiseIndep t Q → marginal Q = x → β ≤ Q ∅) :
    IsGreatest (ratios t ι) (1 / (1 - β)) := by
  have c0 : 0 < 1 - β := sub_pos.2 h1
  constructor
  · obtain ⟨Q, hQ, tQ, mQ, _, eQ⟩ := hs x x0 x1
    have low : limitedClosure t hit x = 1 - β := by
      refine le_antisymm (csSup_le ⟨_, Q, hQ, tQ, mQ, rfl⟩ ?_)
        (le_csSup (bdd_limited t hit_admissible x) ⟨Q, hQ, tQ, mQ, ?_⟩)
      · rintro v ⟨R, hR, tR, mR, rfl⟩
        rw [expect_hit hR]; linarith [hx R hR tR mR]
      · rw [expect_hit hQ, le_antisymm eQ (hx Q hQ tQ mQ)]
    exact ⟨hit, x, hit_admissible, fun i => ⟨x0 i, x1 ▸ single_le_sum (fun j _ => x0 j) (mem_univ i)⟩,
      by rw [low]; exact c0, by rw [low, concave_hit x0 x1]⟩
  · exact ratio_le c0 fun P hP => simultaneous hs hn c0.le (by unfold cc; linarith) le_rfl hP

theorem prod_split (x : ι → ℝ) (S : Finset ι) :
    (∏ i ∈ S, x i) * ∏ i ∈ univ \ S, x i = ∏ i, x i := prod_mul_prod_compl S x

/-- **Theorem 2, even case.** -/
theorem gap_top_even (he : Even (Fintype.card ι)) (hn : 4 ≤ Fintype.card ι) :
    IsGreatest (ratios (Fintype.card ι - 1) ι)
      (1 / (1 - ((1 - 1 / (Fintype.card ι : ℝ)) ^ Fintype.card ι
        - (1 / (Fintype.card ι : ℝ)) ^ Fintype.card ι))) := by
  have hn' : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  set c : ℝ := 1 / (Fintype.card ι : ℝ) with hc
  have c0 : 0 < c := by rw [hc]; positivity
  have c1 : c < 1 := by rw [hc, div_lt_one (by linarith)]; linarith
  have cs : ∑ _i : ι, c = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, hc]; field_simp
  have hs : Single (Fintype.card ι - 1) ι
      ((1 - c) ^ Fintype.card ι - c ^ Fintype.card ι) := by
    refine single_shift (by omega) fun x x0 x1 S hS => ?_
    have h1 := prod_smooth (univ : Finset ι) (by rwa [card_univ]) c c0.le _ x (fun i _ => x0 i)
      x1.le (x1.trans cs.symm) rfl
    rw [card_univ] at h1
    refine le_trans (sub_le_sub_left ?_ _) h1
    rw [← prod_split x S]
    refine mul_le_mul_of_nonneg_left (prod_flip (fun i _ => x0 i)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => x0 i).trans x1.le) ?_)
      (prod_nonneg fun i _ => x0 i)
    rw [card_sdiff_of_subset (subset_univ S), card_univ]
    have := card_le_univ S
    obtain ⟨a, ha⟩ := hS
    obtain ⟨b, hb⟩ := he
    omega
  refine gap_of_single (by omega) hs ?_ ?_ (x := fun _ => c) (fun _ => c0.le) cs ?_
  · have := pow_lt_one₀ (by linarith : 0 ≤ 1 - c) (by linarith) (by omega : Fintype.card ι ≠ 0)
    linarith [pow_pos c0 (Fintype.card ι)]
  · by_cases h4 : Fintype.card ι = 4
    · rw [hc, h4]; norm_num
    · have h := star_top (m := Fintype.card ι - 1) (by omega)
      have e : ((Fintype.card ι - 1 : ℕ) : ℝ) + 1 = Fintype.card ι := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [e, show Fintype.card ι - 1 + 1 = Fintype.card ι by omega] at h
      have h5 : (1 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Fintype.card ι - 1)
      nlinarith [pow_pos c0 (Fintype.card ι)]
  · intro Q hQ tQ mQ
    have h := empty_ge_top (by omega) hQ tQ (S := univ) (by rwa [card_univ])
    rw [mQ] at h
    simpa [prodLaw] using h

/-! ### The theorem for odd `n` -/

/-- the function that is maximized for odd `n = k + 2` -/
def H (k : ℕ) (a : ℝ) : ℝ := (k + 1) * a * ((1 - a) ^ (k + 1) - a ^ (k + 1))

theorem H_deriv (k : ℕ) (a : ℝ) :
    HasDerivAt (H k) ((k + 1) * ((1 - a) ^ k * (1 - (k + 2) * a) - (k + 2) * a ^ (k + 1))) a := by
  have h1 : HasDerivAt (fun a : ℝ => (1 - a) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (1 - a) ^ k * (-1)) a := by
    simpa using ((hasDerivAt_id a).const_sub 1).pow (k + 1)
  have h2 : HasDerivAt (fun a : ℝ => a ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * a ^ k) a := by
    simpa using hasDerivAt_pow (k + 1) a
  have h3 : HasDerivAt (fun a : ℝ => ((k : ℝ) + 1) * a) ((k : ℝ) + 1) a := by
    simpa using (hasDerivAt_id a).const_mul ((k : ℝ) + 1)
  refine HasDerivAt.congr_deriv (f := H k) (h3.mul (h1.sub h2)) ?_
  push_cast; ring

theorem H_max {k : ℕ} {a : ℝ} (h0 : 0 < a) (h1 : a < 1 / ((k : ℝ) + 2))
    (ha : (1 - a) ^ k * (1 - (k + 2) * a) = (k + 2) * a ^ (k + 1)) {y : ℝ} (y0 : 0 ≤ y)
    (y1 : y ≤ 1) : H k y ≤ H k a := by
  have k0 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hka : ((k : ℝ) + 2) * a < 1 := by rwa [lt_div_iff₀ k0, mul_comm] at h1
  have a1 : a < 1 := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have cont : Continuous (H k) := by unfold H; fun_prop
  rcases le_total y a with h | h
  · have mono : MonotoneOn (H k) (Set.Icc 0 a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a) cont.continuousOn
        (fun z _ => (H_deriv k z).differentiableAt.differentiableWithinAt) fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(H_deriv k z).deriv]
      refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
      calc ((k : ℝ) + 2) * z ^ (k + 1) ≤ (k + 2) * a ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le hz.2.le _) k0.le
        _ = (1 - a) ^ k * (1 - (k + 2) * a) := ha.symm
        _ ≤ (1 - z) ^ k * (1 - (k + 2) * z) :=
            mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith [hz.2]) _)
              (by nlinarith [hz.2]) (by linarith) (pow_nonneg (by linarith [hz.2]) _)
    exact mono ⟨y0, h⟩ ⟨h0.le, le_rfl⟩ h
  · have anti : AntitoneOn (H k) (Set.Icc a 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a 1) cont.continuousOn
        (fun z _ => (H_deriv k z).differentiableAt.differentiableWithinAt) fun z hz => ?_
      rw [interior_Icc] at hz
      rw [(H_deriv k z).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ?_)
      have z0 : 0 < z := h0.trans hz.1
      by_cases q : ((k : ℝ) + 2) * z ≤ 1
      · calc (1 - z) ^ k * (1 - (k + 2) * z) ≤ (1 - a) ^ k * (1 - (k + 2) * a) :=
              mul_le_mul (pow_le_pow_left₀ (by linarith [hz.2]) (by linarith [hz.1]) _)
                (by nlinarith [hz.1]) (by linarith) (pow_nonneg (by linarith) _)
          _ = (k + 2) * a ^ (k + 1) := ha
          _ ≤ (k + 2) * z ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hz.1.le _) k0.le
      · push_neg at q
        have a1 : (1 - z) ^ k * (1 - (k + 2) * z) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith [hz.2]) _) (by linarith)
        have a2 : 0 ≤ ((k : ℝ) + 2) * z ^ (k + 1) := by positivity
        linarith
    exact anti ⟨le_rfl, a1.le⟩ ⟨h, y1⟩ h

/-- **Theorem 2, odd case.** Here `n = k + 2 ≥ 5` is odd and `a` is the root in `(0, 1/n)` of
`(1 - a)^(n-2) (1 - n a) = n a^(n-1)`. -/
theorem gap_top_odd {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hn : Fintype.card ι = k + 2) {a : ℝ}
    (h0 : 0 < a) (h1 : a < 1 / ((k : ℝ) + 2))
    (ha : (1 - a) ^ k * (1 - (k + 2) * a) = (k + 2) * a ^ (k + 1)) :
    IsGreatest (ratios (k + 1) ι)
      (1 / (1 - (k + 1) * a * ((1 - a) ^ (k + 1) - a ^ (k + 1)))) := by
  have k0 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hka : ((k : ℝ) + 2) * a < 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at h1
  have a1 : a < 1 := by nlinarith
  have hc1 : Fintype.card ι - 1 = k + 1 := by omega
  have ev : Even (k + 1) := ho.add_one
  have ce : ∀ j : ι, #(univ.erase j) = k + 1 := fun j => by
    rw [card_erase_of_mem (mem_univ j), card_univ, hc1]
  have hs : Single (k + 1) ι (H k a) := by
    rw [← hc1]
    refine single_shift (by omega) fun x x0 x1 S hS => ?_
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
      by_contra q; push_neg at q
      rw [eq_univ_of_forall q, card_univ, hn] at hS
      exact (Nat.not_even_iff_odd.2 (ho.add_even even_two)) hS
    have xj : x j + ∑ i ∈ univ.erase j, x i = 1 := by rw [add_sum_erase univ x (mem_univ j), x1]
    set c : ℝ := (1 - x j) / (k + 1) with hc
    have sE : ∑ i ∈ univ.erase j, x i = 1 - x j := by linarith
    have sE0 : 0 ≤ ∑ i ∈ univ.erase j, x i := sum_nonneg fun i _ => x0 i
    have c0 : 0 ≤ c := by rw [hc]; exact div_nonneg (by linarith) (by positivity)
    have c1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; linarith [x0 j]
    have h2 := prod_smooth (univ.erase j) (by rwa [ce]) c c0 _ x (fun i _ => x0 i)
      (by linarith [x0 j]) (by rw [sE, sum_const, ce, nsmul_eq_mul, hc]; push_cast; field_simp) rfl
    rw [ce] at h2
    have h3 : (1 - x j) * ((1 - c) ^ (k + 1) - c ^ (k + 1)) = H k c := by
      have : 1 - x j = (k + 1) * c := by rw [hc]; field_simp
      rw [this]; rfl
    refine le_trans ?_ ((h3 ▸ mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - x j)).trans
      (H_max h0 h1 ha c0 c1))
    rw [← mul_prod_erase univ (fun i => 1 - x i) (mem_univ j), mul_sub]
    refine sub_le_sub_left ?_ _
    -- the mass of `S` is at least that of the complement of `j`
    have jS : j ∈ univ \ S := mem_sdiff.2 ⟨mem_univ j, hj⟩
    have e1 : univ.erase j = S ∪ (univ \ S).erase j := by
      ext i; simp only [mem_erase, mem_univ, and_true, mem_union, mem_sdiff, true_and]
      constructor
      · intro h; by_cases q : i ∈ S
        · exact Or.inl q
        · exact Or.inr ⟨h, q⟩
      · rintro (h | h)
        · exact fun q => hj (q ▸ h)
        · exact h.1
    have e2 : Disjoint S ((univ \ S).erase j) := by
      rw [disjoint_left]; intro i hi q
      exact (mem_sdiff.1 (mem_of_mem_erase q)).2 hi
    unfold prodLaw
    rw [e1, prod_union e2, ← mul_prod_erase (univ \ S) (fun i => 1 - x i) jS]
    have fl := prod_flip (x := x) (R := (univ \ S).erase j) (fun i _ => x0 i)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => x0 i).trans x1.le) (by
        rw [card_erase_of_mem jS, card_sdiff_of_subset (subset_univ S), card_univ, hn]
        obtain ⟨u, hu⟩ := hS
        obtain ⟨v, hv⟩ := ho
        omega)
    have p0 : 0 ≤ (1 - x j) * ∏ i ∈ S, x i :=
      mul_nonneg (by linarith) (prod_nonneg fun i _ => x0 i)
    nlinarith [mul_le_mul_of_nonneg_left fl p0]
  have hH : ((k : ℝ) + 1) * a * ((1 - a) ^ (k + 1) - a ^ (k + 1)) = H k a := rfl
  rw [hH]
  obtain ⟨j⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have x1 : ∑ i, (if i = j then 1 - (k + 1) * a else a) = 1 := by
    rw [← add_sum_erase univ _ (mem_univ j), if_pos rfl,
      sum_congr rfl fun i hi => if_neg (ne_of_mem_erase hi), sum_const, ce, nsmul_eq_mul]
    push_cast; ring
  refine gap_of_single (by omega) hs ?_ ?_ (x := fun i => if i = j then 1 - (k + 1) * a else a)
    (fun i => ?_) x1 ?_
  · have b1 : (1 - a) ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have b2 : 0 < a ^ (k + 1) := pow_pos h0 _
    have b3 : 0 < ((k : ℝ) + 1) * a := by positivity
    unfold H; nlinarith
  · have h := star_top (m := k + 1) (by omega)
    rw [hc1]
    refine le_trans ?_ (H_max h0 h1 ha (y := 1 / ((k : ℝ) + 2)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith))
    have e : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [e] at h
    refine (le_sub_iff_add_le.2 h).trans (le_of_eq ?_)
    have e5 : 1 - 1 / ((k : ℝ) + 2) = (k + 1) * (1 / ((k : ℝ) + 2)) := by field_simp; ring
    unfold H
    rw [pow_succ (1 - 1 / ((k : ℝ) + 2)) (k + 1), pow_succ (1 / ((k : ℝ) + 2)) (k + 1)]
    push_cast
    linear_combination (1 - 1 / ((k : ℝ) + 2)) ^ (k + 1) * e5
  · dsimp only; split_ifs
    · nlinarith
    · exact h0.le
  · intro Q hQ tQ mQ
    have h := empty_ge_top (by omega) hQ (hc1 ▸ tQ) (S := univ.erase j) (by rwa [ce])
    rw [mQ] at h
    refine le_trans (le_of_eq ?_) h
    unfold prodLaw
    have e6 : univ \ univ.erase j = {j} := by ext i; simp
    dsimp only
    rw [e6, prod_singleton, ← mul_prod_erase univ _ (mem_univ j), if_pos rfl,
      prod_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)],
      prod_congr (s₁ := univ.erase j) (f := fun i => if i = j then 1 - (k + 1) * a else a) rfl
        fun i hi => if_neg (ne_of_mem_erase hi), prod_const, prod_const, ce]
    unfold H; ring

end LimitedGap

#print axioms LimitedGap.gap_top_even
#print axioms LimitedGap.gap_top_odd
