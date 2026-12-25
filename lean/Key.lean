import Ext

/-!
# The key lemma

If a law lives on an antichain that contains a set with at least two elements, then full
independence already keeps the fraction `1 - (1 - 1/(n-1))^(n-1)` of the expectation of every
nonnegative monotone submodular function.
-/

open Finset

namespace LimitedGap

/-! ### A layer cake argument -/

theorem layer {α : Type*} [DecidableEq α] {𝒜 : Finset α} {𝔅 : Finset (Finset α)}
    {w : Finset α → ℝ} (hw : ∀ B ∈ 𝔅, 0 ≤ w B) {c : ℝ} {p : α → ℝ}
    (H : ∀ 𝒰 ⊆ 𝒜, c * ∑ S ∈ 𝒰, p S ≤ ∑ B ∈ 𝔅 with ¬ Disjoint B 𝒰, w B) :
    ∀ (m : ℕ) (v : α → ℝ) (G : Finset α → ℝ), (∀ S ∈ 𝒜, 0 ≤ v S) → (∀ B ∈ 𝔅, 0 ≤ G B) →
      (∀ B ∈ 𝔅, ∀ S ∈ B, S ∈ 𝒜 → v S ≤ G B) → #{S ∈ 𝒜 | v S ≠ 0} = m →
      c * ∑ S ∈ 𝒜, p S * v S ≤ ∑ B ∈ 𝔅, w B * G B := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v G hv hG hvG hm
    set 𝒰 := 𝒜.filter fun S => v S ≠ 0 with hU
    rcases 𝒰.eq_empty_or_nonempty with h0 | h0
    · have : ∀ S ∈ 𝒜, p S * v S = 0 := by
        intro S hS
        have : S ∉ 𝒰 := by rw [h0]; exact notMem_empty S
        have : v S = 0 := by
          by_contra q; exact this (mem_filter.2 ⟨hS, q⟩)
        rw [this, mul_zero]
      rw [sum_eq_zero this, mul_zero]
      exact sum_nonneg fun B hB => mul_nonneg (hw B hB) (hG B hB)
    · obtain ⟨S₀, hS₀, hmin⟩ := exists_min_image 𝒰 v h0
      have hS₀' := mem_filter.1 hS₀
      set μ := v S₀ with hμ
      have hpos : 0 < μ := lt_of_le_of_ne (hv _ hS₀'.1) (Ne.symm hS₀'.2)
      let v' : α → ℝ := fun S => if v S = 0 then 0 else v S - μ
      let G' : Finset α → ℝ := fun B => G B - if Disjoint B 𝒰 then 0 else μ
      have step := ih #{S ∈ 𝒜 | v' S ≠ 0} (by
          rw [← hm]
          refine card_lt_card ⟨fun S hS => ?_, fun q => ?_⟩
          · rw [mem_filter] at hS ⊢
            exact ⟨hS.1, fun q => hS.2 (by simp [v', q])⟩
          · have := (mem_filter.1 (q hS₀)).2
            exact this (by simp [v', ← hμ])) v' G'
        (by
          intro S hS
          by_cases q : v S = 0
          · simp [v', q]
          · simp only [v', q, if_false]
            exact sub_nonneg.2 (hmin S (mem_filter.2 ⟨hS, q⟩)))
        (by
          intro B hB
          by_cases q : Disjoint B 𝒰
          · simpa [G', q] using hG B hB
          · simp only [G', q, if_false]
            obtain ⟨S, h1, h2⟩ := not_disjoint_iff.1 q
            exact sub_nonneg.2 ((hmin S h2).trans (hvG B hB S h1 (mem_filter.1 h2).1)))
        (by
          intro B hB S hS hSA
          by_cases q : v S = 0
          · simp only [v', q, if_true]
            by_cases q' : Disjoint B 𝒰
            · simpa [G', q'] using hG B hB
            · simp only [G', q', if_false]
              obtain ⟨S, h1, h2⟩ := not_disjoint_iff.1 q'
              exact sub_nonneg.2 ((hmin S h2).trans (hvG B hB S h1 (mem_filter.1 h2).1))
          · have : ¬ Disjoint B 𝒰 := not_disjoint_iff.2 ⟨S, hS, mem_filter.2 ⟨hSA, q⟩⟩
            simp only [v', G', q, this, if_false]
            linarith [hvG B hB S hS hSA]) rfl
      have e1 : ∑ S ∈ 𝒜, p S * v S = ∑ S ∈ 𝒜, p S * v' S + μ * ∑ S ∈ 𝒰, p S := by
        rw [hU, sum_filter, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun S _ => ?_
        by_cases q : v S = 0
        · simp [v', q]
        · simp only [v', q, if_false, ne_eq, not_false_eq_true, if_true]; ring
      have e2 : ∑ B ∈ 𝔅, w B * G B
          = ∑ B ∈ 𝔅, w B * G' B + μ * ∑ B ∈ 𝔅 with ¬ Disjoint B 𝒰, w B := by
        rw [sum_filter, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun B _ => ?_
        by_cases q : Disjoint B 𝒰
        · simp [G', q]
        · simp only [G', q, if_false, not_false_eq_true, if_true]; ring
      have h3 := mul_le_mul_of_nonneg_left (H 𝒰 (filter_subset _ _)) hpos.le
      rw [e1, e2]
      nlinarith

/-! ### Independent unions of sets -/

variable {ι : Type*} [DecidableEq ι]

theorem union_submod {f : Finset ι → ℝ} (hf : Submod f) (W : Finset ι) :
    Submod fun A => f (W ∪ A) := by
  intro S T
  have := hf (W ∪ S) (W ∪ T)
  rwa [← union_union_distrib_left, ← union_inter_distrib_left] at this

theorem fam_le [Fintype ι] {π : Finset ι → ℝ} (hπ : ∀ S, π S ∈ Set.Icc (0 : ℝ) 1)
    (𝒜 : Finset (Finset ι)) : ∀ {g : Finset ι → ℝ}, Monotone g → Submod g →
    ext 𝒜 π (fun B => g (B.sup id))
      ≤ ext univ (fun i => 1 - ∏ S ∈ 𝒜 with i ∈ S, (1 - π S)) g := by
  induction 𝒜 using Finset.induction_on with
  | empty => intro g _ _; simp [ext_zero]
  | insert S 𝒜 hS ih =>
    intro g hm hs
    rw [ext_insert hS]
    set y : ι → ℝ := fun i => 1 - ∏ S ∈ 𝒜 with i ∈ S, (1 - π S) with hy
    have hy01 : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨sub_nonneg.2 (prod_le_one (fun S _ => sub_nonneg.2 (hπ S).2)
          fun S _ => sub_le_self _ (hπ S).1),
        sub_le_self _ (prod_nonneg fun S _ => sub_nonneg.2 (hπ S).2)⟩
    set z : ι → ℝ := fun i => if i ∈ S then 1 else y i with hz
    have hz01 : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i; by_cases q : i ∈ S
      · simp [hz, q]
      · simpa [hz, q] using hy01 i
    have hyz : ∀ i, y i ≤ z i := by
      intro i; by_cases q : i ∈ S
      · simpa [hz, q] using (hy01 i).2
      · simp [hz, q]
    have h1 := ih hm hs
    have h2 := ih (g := fun A => g (S ∪ A)) (fun A B h => hm (union_subset_union_right h))
      (union_submod hs S)
    have h3 := ext_concave hy01 hz01 hyz (hπ S) univ hm hs
    have e1 : ext univ z g = ext univ y (fun A => g (S ∪ A)) := by
      rw [hz, ext_union]; simp
    have e2 : (fun i => (1 - π S) * y i + π S * z i)
        = fun i => 1 - ∏ R ∈ insert S 𝒜 with i ∈ R, (1 - π R) := by
      funext i
      by_cases q : i ∈ S
      · rw [filter_insert, if_pos q, prod_insert (fun r => hS (mem_filter.1 r).1)]
        simp only [hz, hy, q, if_true]; ring
      · rw [filter_insert, if_neg q]
        simp only [hz, hy, q, if_false]; ring
    rw [← e2]
    refine le_trans ?_ h3
    rw [e1]
    have e3 : (fun A : Finset (Finset ι) => g ((insert S A).sup id))
        = fun A => g (S ∪ A.sup id) := by
      funext A; rw [sup_insert]; rfl
    rw [e3]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hπ S).2))
      (mul_le_mul_of_nonneg_left h2 (hπ S).1)

/-! ### Elementary inequalities -/

/-- the constant for `m` elements -/
noncomputable def cc (m : ℕ) : ℝ := 1 - (1 - 1 / (m : ℝ)) ^ m

theorem pow_anti {ξ x p : ℝ} (h0 : 0 < ξ) (h1 : ξ ≤ x) (h2 : x ≤ 1) (hp : 0 ≤ p) :
    (1 - x) ^ (p / x) ≤ (1 - ξ) ^ (p / ξ) := by
  have hx : 0 < x := h0.trans_le h1
  have hb := one_add_mul_self_le_rpow_one_add (s := -ξ) (by linarith) (p := x / ξ)
    ((one_le_div h0).2 h1)
  have e : 1 + x / ξ * -ξ = 1 - x := by field_simp; ring
  rw [e, ← sub_eq_add_neg] at hb
  calc (1 - x) ^ (p / x) ≤ ((1 - ξ) ^ (x / ξ)) ^ (p / x) :=
        Real.rpow_le_rpow (by linarith) hb (by positivity)
    _ = (1 - ξ) ^ (p / ξ) := by
        rw [← Real.rpow_mul (by linarith)]; congr 1; field_simp

theorem pow_le_lin {x P : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (h0 : 0 ≤ P) (h1 : P ≤ x) :
    (1 - x) ^ (P / x) ≤ 1 - P := by
  have hb := rpow_one_add_le_one_add_mul_self (s := -x) (by linarith) (p := P / x)
    (by positivity) ((div_le_one hx).2 h1)
  have e : 1 + P / x * -x = 1 - P := by field_simp; ring
  rwa [e, ← sub_eq_add_neg] at hb

theorem amgm {α : Type*} (s : Finset α) (hs : 0 < #s) {P : α → ℝ} (h1 : ∀ i ∈ s, P i ≤ 1) :
    ∏ i ∈ s, (1 - P i) ≤ (1 - (∑ i ∈ s, P i) / #s) ^ #s := by
  have hm : (0 : ℝ) < #s := by exact_mod_cast hs
  have h := Real.geom_mean_le_arith_mean_weighted s (fun _ => 1 / (#s : ℝ)) (fun i => 1 - P i)
    (fun _ _ => by positivity) (by rw [sum_const, nsmul_eq_mul]; field_simp)
    (fun i hi => sub_nonneg.2 (h1 i hi))
  have hp : 0 ≤ ∏ i ∈ s, (1 - P i) := prod_nonneg fun i hi => sub_nonneg.2 (h1 i hi)
  rw [Real.finset_prod_rpow s _ (fun i hi => sub_nonneg.2 (h1 i hi))] at h
  have e : ∑ i ∈ s, 1 / (#s : ℝ) * (1 - P i) = 1 - (∑ i ∈ s, P i) / #s := by
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]; field_simp
  rw [e] at h
  calc ∏ i ∈ s, (1 - P i) = ((∏ i ∈ s, (1 - P i)) ^ (1 / (#s : ℝ))) ^ #s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp]; field_simp; simp
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h _

theorem cc_lin {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    cc m * q ≤ 1 - (1 - q / m) ^ m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hm'
  have h := (convexOn_pow (𝕜 := ℝ) m).2 (Set.mem_Ici.2 (zero_le_one (α := ℝ)))
    (Set.mem_Ici.2 (sub_nonneg.2 hd)) (sub_nonneg.2 h1) h0 (by ring)
  simp only [smul_eq_mul, mul_one, one_pow] at h
  have e : 1 - q + q * (1 - 1 / (m : ℝ)) = 1 - q / m := by ring
  rw [e] at h
  unfold cc
  linarith

/-! ### The key lemma -/

theorem key [Fintype ι] {𝒜 : Finset (Finset ι)}
    (anti : ∀ S ∈ 𝒜, ∀ R ∈ 𝒜, S ⊆ R → S = R) (h2 : ∃ S ∈ 𝒜, 2 ≤ #S)
    {p : Finset ι → ℝ} (hp : ∀ S ∈ 𝒜, 0 < p S) (h1 : ∑ S ∈ 𝒜, p S ≤ 1)
    {f : Finset ι → ℝ} (hf : ∀ S, 0 ≤ f S) (hm : Monotone f) (hs : Submod f) :
    cc (Fintype.card ι - 1) * ∑ S ∈ 𝒜, p S * f S
      ≤ ext univ (fun i => ∑ S ∈ 𝒜 with i ∈ S, p S) f := by
  classical
  set x : ι → ℝ := fun i => ∑ S ∈ 𝒜 with i ∈ S, p S with hx
  have ne : ∀ S ∈ 𝒜, S.Nonempty := by
    intro S hS
    rw [nonempty_iff_ne_empty]
    rintro rfl
    obtain ⟨R, hR, hc⟩ := h2
    have := anti ∅ hS R hR (empty_subset R)
    rw [← this, card_empty] at hc
    omega
  have px : ∀ S ∈ 𝒜, ∀ i ∈ S, p S ≤ x i := fun S hS i hi =>
    single_le_sum (f := p) (fun R hR => (hp R (mem_filter.1 hR).1).le) (mem_filter.2 ⟨hS, hi⟩)
  have x1 : ∀ i, x i ≤ 1 := fun i =>
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S hS _ => (hp S hS).le).trans h1
  have x0 : ∀ i, 0 ≤ x i := fun i => sum_nonneg fun S hS => (hp S (mem_filter.1 hS).1).le
  let e := Fintype.equivFin ι
  let κ : ι → ℝ ×ₗ Fin (Fintype.card ι) := fun i => toLex (x i, e i)
  have κinj : Function.Injective κ := fun i j h => by
    have : (x i, e i) = (x j, e j) := toLex.injective h
    exact e.injective (Prod.ext_iff.1 this).2
  have κle : ∀ i j, κ i ≤ κ j → x i ≤ x j := by
    intro i j h
    rcases Prod.Lex.le_iff.1 h with q | q
    · exact le_of_lt q
    · exact le_of_eq q.1
  have hr : ∀ S : Finset ι, ∃ i, S ∈ 𝒜 → i ∈ S ∧ ∀ j ∈ S, κ i ≤ κ j := by
    intro S
    by_cases hS : S ∈ 𝒜
    · obtain ⟨i, hi, h⟩ := exists_min_image S κ (ne S hS)
      exact ⟨i, fun _ => ⟨hi, h⟩⟩
    · obtain ⟨R, hR, _⟩ := h2
      obtain ⟨i, _⟩ := ne R hR
      exact ⟨i, fun q => absurd q hS⟩
  choose r hr using hr
  -- some element is never a representative
  obtain ⟨j, hj⟩ : ∃ j, ∀ S ∈ 𝒜, r S ≠ j := by
    set T₀ : Finset ι := (𝒜.filter fun S => 2 ≤ #S).biUnion id with hT
    have hT0 : T₀.Nonempty := by
      obtain ⟨R, hR, hc⟩ := h2
      obtain ⟨i, hi⟩ := ne R hR
      exact ⟨i, mem_biUnion.2 ⟨R, mem_filter.2 ⟨hR, hc⟩, hi⟩⟩
    obtain ⟨j, hj, hmax⟩ := exists_max_image T₀ κ hT0
    refine ⟨j, fun S hS q => ?_⟩
    have hjS : j ∈ S := q ▸ (hr S hS).1
    by_cases hc : 2 ≤ #S
    · obtain ⟨k, hk, hkj⟩ := exists_mem_ne (by omega : 1 < #S) j
      have a1 := hmax k (mem_biUnion.2 ⟨S, mem_filter.2 ⟨hS, hc⟩, hk⟩)
      have a2 := (hr S hS).2 k hk
      rw [q] at a2
      exact hkj (κinj (le_antisymm a1 a2))
    · obtain ⟨R, hR, hjR⟩ := mem_biUnion.1 hj
      have hR' := mem_filter.1 hR
      have hS1 : #S = 1 := by have := card_pos.2 (ne S hS); omega
      obtain ⟨a, ha⟩ := card_eq_one.1 hS1
      have hSj : S = {j} := by rw [ha] at hjS ⊢; rw [mem_singleton.1 hjS]
      have := anti S hS R hR'.1 (by rw [hSj]; exact singleton_subset_iff.2 hjR)
      rw [this] at hc
      exact hc hR'.2
  have rpos : ∀ S ∈ 𝒜, 0 < x (r S) := fun S hS => (hp S hS).trans_le (px S hS _ (hr S hS).1)
  let π : Finset ι → ℝ := fun S => if S ∈ 𝒜 then 1 - (1 - x (r S)) ^ (p S / x (r S)) else 0
  have πe : ∀ S ∈ 𝒜, 1 - π S = (1 - x (r S)) ^ (p S / x (r S)) := by
    intro S hS; simp only [π, hS, if_true]; ring
  have hπ : ∀ S, π S ∈ Set.Icc (0 : ℝ) 1 := by
    intro S
    by_cases hS : S ∈ 𝒜
    · have a0 : 0 ≤ 1 - x (r S) := sub_nonneg.2 (x1 _)
      have a1 : 0 ≤ (1 - x (r S)) ^ (p S / x (r S)) := Real.rpow_nonneg a0 _
      have a2 : (1 - x (r S)) ^ (p S / x (r S)) ≤ 1 :=
        Real.rpow_le_one a0 (by linarith [rpos S hS]) (div_nonneg (hp S hS).le (rpos S hS).le)
      rw [← πe S hS] at a1 a2
      exact ⟨by linarith, by linarith⟩
    · simp [π, hS]
  -- the union of the chosen sets is dominated by the independent set
  have dom : ∀ i, 1 - ∏ S ∈ 𝒜 with i ∈ S, (1 - π S) ≤ x i := by
    intro i
    rcases (𝒜.filter fun S => i ∈ S).eq_empty_or_nonempty with h0 | ⟨R, hR⟩
    · rw [h0, prod_empty, sub_self]; exact x0 i
    · have hR' := mem_filter.1 hR
      have xi : 0 < x i := (hp R hR'.1).trans_le (px R hR'.1 i hR'.2)
      have a1 : ∏ S ∈ 𝒜 with i ∈ S, (1 - x i) ^ (p S / x i)
          ≤ ∏ S ∈ 𝒜 with i ∈ S, (1 - π S) := by
        refine prod_le_prod (fun S _ => Real.rpow_nonneg (sub_nonneg.2 (x1 i)) _) fun S hS => ?_
        have hS' := mem_filter.1 hS
        rw [πe S hS'.1]
        exact pow_anti (rpos S hS'.1) (κle _ _ ((hr S hS'.1).2 i hS'.2)) (x1 i) (hp S hS'.1).le
      have a2 : ∏ S ∈ 𝒜 with i ∈ S, (1 - x i) ^ (p S / x i) = 1 - x i := by
        rw [← Real.rpow_sum_of_nonneg (sub_nonneg.2 (x1 i))
          (fun S hS => div_nonneg (hp S (mem_filter.1 hS).1).le xi.le), ← sum_div]
        rw [show ∑ S ∈ 𝒜 with i ∈ S, p S = x i from rfl, div_self xi.ne', Real.rpow_one]
      linarith
  have πy : ∀ i, 1 - ∏ S ∈ 𝒜 with i ∈ S, (1 - π S) ∈ Set.Icc (0 : ℝ) 1 := fun i =>
    ⟨sub_nonneg.2 (prod_le_one (fun S _ => sub_nonneg.2 (hπ S).2)
        fun S _ => sub_le_self _ (hπ S).1),
      sub_le_self _ (prod_nonneg fun S _ => sub_nonneg.2 (hπ S).2)⟩
  have up : ext 𝒜 π (fun B => f (B.sup id)) ≤ ext univ x f :=
    (fam_le hπ 𝒜 hm hs).trans (ext_mono_x πy (fun i => ⟨x0 i, x1 i⟩) dom univ hm)
  refine le_trans ?_ up
  have hn : 0 < Fintype.card ι - 1 := by
    obtain ⟨S, hS, hc⟩ := h2
    have := card_le_univ S
    omega
  -- every subfamily is hit often enough
  have H : ∀ 𝒰 ⊆ 𝒜, cc (Fintype.card ι - 1) * ∑ S ∈ 𝒰, p S
      ≤ ∑ B ∈ 𝒜.powerset with ¬ Disjoint B 𝒰, (∏ S ∈ B, π S) * ∏ S ∈ 𝒜 \ B, (1 - π S) := by
    intro 𝒰 hU
    have e1 : ∑ B ∈ 𝒜.powerset with ¬ Disjoint B 𝒰, (∏ S ∈ B, π S) * ∏ S ∈ 𝒜 \ B, (1 - π S)
        = 1 - ∏ S ∈ 𝒰, (1 - π S) := by
      have a1 := ext_miss π 𝒰 𝒜
      have a2 := ext_one π 𝒜
      rw [inter_eq_right.2 hU] at a1
      have a3 : ext 𝒜 π (fun B => 1 - if Disjoint B 𝒰 then (1 : ℝ) else 0)
          = 1 - ∏ S ∈ 𝒰, (1 - π S) := by rw [ext_sub, a1, a2]
      rw [← a3]
      unfold ext
      rw [sum_filter]
      refine sum_congr rfl fun B _ => ?_
      by_cases q : Disjoint B 𝒰 <;> simp [q]
    rw [e1]
    set s : Finset ι := univ.erase j with hs'
    have sc : #s = Fintype.card ι - 1 := by rw [hs', card_erase_of_mem (mem_univ j), card_univ]
    let P : ι → ℝ := fun i => ∑ S ∈ 𝒰 with r S = i, p S
    have hmap : ∀ S ∈ 𝒰, r S ∈ s := fun S hS => mem_erase.2 ⟨hj S (hU hS), mem_univ _⟩
    have P0 : ∀ i, 0 ≤ P i := fun i => sum_nonneg fun S hS => (hp S (hU (mem_filter.1 hS).1)).le
    have Px : ∀ i, P i ≤ x i := by
      intro i
      refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_)
        fun S hS _ => (hp S (mem_filter.1 hS).1).le
      have hS' := mem_filter.1 hS
      exact mem_filter.2 ⟨hU hS'.1, hS'.2 ▸ (hr S (hU hS'.1)).1⟩
    have a1 : ∏ S ∈ 𝒰, (1 - π S) ≤ ∏ i ∈ s, (1 - P i) := by
      rw [← prod_fiberwise_of_maps_to hmap]
      refine prod_le_prod (fun i _ => prod_nonneg fun S _ => sub_nonneg.2 (hπ S).2) fun i _ => ?_
      rcases (𝒰.filter fun S => r S = i).eq_empty_or_nonempty with h0 | ⟨R, hR⟩
      · simp [P, h0]
      · have hR' := mem_filter.1 hR
        have xi : 0 < x i := hR'.2 ▸ rpos R (hU hR'.1)
        have : ∏ S ∈ 𝒰 with r S = i, (1 - π S) = (1 - x i) ^ (P i / x i) := by
          rw [sum_div, Real.rpow_sum_of_nonneg (sub_nonneg.2 (x1 i))
            (fun S hS => div_nonneg (hp S (hU (mem_filter.1 hS).1)).le xi.le)]
          refine prod_congr rfl fun S hS => ?_
          have hS' := mem_filter.1 hS
          rw [πe S (hU hS'.1), hS'.2]
        rw [this]
        exact pow_le_lin xi (x1 i) (P0 i) (Px i)
    have a2 := amgm s (by rw [sc]; exact hn) (P := P) fun i _ => (Px i).trans (x1 i)
    have a3 : ∑ i ∈ s, P i = ∑ S ∈ 𝒰, p S := sum_fiberwise_of_maps_to hmap _
    rw [a3, sc] at a2
    have a4 := cc_lin (m := Fintype.card ι - 1) hn (q := ∑ S ∈ 𝒰, p S)
      (sum_nonneg fun S hS => (hp S (hU hS)).le)
      ((sum_le_sum_of_subset_of_nonneg hU fun S hS _ => (hp S hS).le).trans h1)
    linarith
  refine layer (𝔅 := 𝒜.powerset)
    (w := fun B => (∏ S ∈ B, π S) * ∏ S ∈ 𝒜 \ B, (1 - π S))
    (fun B _ => mul_nonneg (prod_nonneg fun S _ => (hπ S).1)
      (prod_nonneg fun S _ => sub_nonneg.2 (hπ S).2)) H _ f (fun B => f (B.sup id))
    (fun S _ => hf S) (fun B _ => hf _) (fun B _ S hS _ => hm (le_sup (f := id) hS)) rfl

end LimitedGap
