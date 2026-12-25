import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Prod.Lex
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic


/-!
# The multilinear extension

`ext U x f` is the expectation of `f R`, where `R ⊆ U` contains each `i ∈ U` independently with
probability `x i`.
-/

/-! Altered copy of `Ext`, `Trunc` and `Key` with three false changes: `T (t - #S)` in `trunc`, `1 - 2 * P`, and
`cc (Fintype.card ι - 2)`. Lean must reject this file. -/

open Finset

namespace LimitedGap

variable {ι : Type*} [DecidableEq ι]

/-- the multilinear extension over the coordinates in `U` -/
def ext (U : Finset ι) (x : ι → ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ A ∈ U.powerset, (∏ i ∈ A, x i) * (∏ i ∈ U \ A, (1 - x i)) * f A

/-- submodularity -/
def Submod (f : Finset ι → ℝ) : Prop := ∀ S T, f (S ∪ T) + f (S ∩ T) ≤ f S + f T

@[simp] theorem ext_empty (x : ι → ℝ) (f : Finset ι → ℝ) : ext ∅ x f = f ∅ := by simp [ext]

theorem ext_insert {a : ι} {U : Finset ι} (ha : a ∉ U) (x : ι → ℝ) (f : Finset ι → ℝ) :
    ext (insert a U) x f = (1 - x a) * ext U x f + x a * ext U x (fun A => f (insert a A)) := by
  unfold ext
  rw [sum_powerset_insert ha, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun A hA => ?_
  · have hA' : a ∉ A := fun h => ha (mem_powerset.1 hA h)
    rw [insert_sdiff_of_notMem _ hA', prod_insert (fun h => ha (mem_sdiff.1 h).1)]
    ring
  · have hA' : a ∉ A := fun h => ha (mem_powerset.1 hA h)
    have : insert a U \ insert a A = U \ A := by
      ext i; simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨h | h, k⟩
        · exact absurd (Or.inl h) k
        · exact ⟨h, fun q => k (Or.inr q)⟩
      · rintro ⟨h, k⟩
        exact ⟨Or.inr h, by rintro (q | q); exacts [ha (q ▸ h), k q]⟩
    rw [this, prod_insert hA']
    ring

theorem ext_add (U : Finset ι) (x : ι → ℝ) (f g : Finset ι → ℝ) :
    ext U x (fun A => f A + g A) = ext U x f + ext U x g := by
  unfold ext; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem ext_smul (U : Finset ι) (x : ι → ℝ) (c : ℝ) (f : Finset ι → ℝ) :
    ext U x (fun A => c * f A) = c * ext U x f := by
  unfold ext; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem ext_sub (U : Finset ι) (x : ι → ℝ) (f g : Finset ι → ℝ) :
    ext U x (fun A => f A - g A) = ext U x f - ext U x g := by
  unfold ext; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem ext_le_ext {U : Finset ι} {x : ι → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {f g : Finset ι → ℝ} (h : ∀ A, f A ≤ g A) : ext U x f ≤ ext U x g :=
  sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h A)
    (mul_nonneg (prod_nonneg fun i _ => (hx i).1) (prod_nonneg fun i _ => sub_nonneg.2 (hx i).2))

theorem insert_mono_fun {f : Finset ι → ℝ} (hf : Monotone f) (a : ι) :
    Monotone fun A => f (insert a A) := fun _ _ h => hf (insert_subset_insert a h)

theorem insert_submod {f : Finset ι → ℝ} (hf : Submod f) (a : ι) :
    Submod fun A => f (insert a A) := by
  intro S T
  have := hf (insert a S) (insert a T)
  rwa [← insert_union_distrib, ← insert_inter_distrib] at this

/-- the gain of a new element is antitone -/
theorem gain_anti {f : Finset ι → ℝ} (hm : Monotone f) (hs : Submod f) (a : ι) :
    Antitone fun A => f (insert a A) - f A := by
  intro A B h
  dsimp only
  by_cases hb : a ∈ B
  · rw [insert_eq_of_mem hb, sub_self]
    exact sub_nonneg.2 (hm (subset_insert a A))
  · have := hs (insert a A) B
    have e1 : insert a A ∪ B = insert a B := by
      rw [insert_union, union_eq_right.2 h]
    have e2 : insert a A ∩ B = A := by
      rw [insert_inter_of_notMem hb, inter_eq_left.2 h]
    rw [e1, e2] at this
    linarith

theorem ext_mono_x {x y : ι → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (hxy : ∀ i, x i ≤ y i) (U : Finset ι) :
    ∀ {f : Finset ι → ℝ}, Monotone f → ext U x f ≤ ext U y f := by
  induction U using Finset.induction_on with
  | empty => intro f _; simp
  | insert a U ha ih =>
    intro f hf
    rw [ext_insert ha, ext_insert ha]
    have h1 := ih hf
    have h2 := ih (insert_mono_fun hf a)
    have h3 : ext U x f ≤ ext U x (fun A => f (insert a A)) :=
      ext_le_ext hx fun A => hf (subset_insert a A)
    have h4 : ext U y f ≤ ext U y (fun A => f (insert a A)) :=
      ext_le_ext hy fun A => hf (subset_insert a A)
    nlinarith [(hx a).1, (hx a).2, (hy a).1, (hy a).2, hxy a,
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 (hx a).2),
      mul_le_mul_of_nonneg_left h2 (hx a).1, mul_nonneg (sub_nonneg.2 (hxy a)) (sub_nonneg.2 h4)]

/-- concavity of the multilinear extension of a monotone submodular function along nonnegative
directions -/
theorem ext_concave {y z : ι → ℝ} (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) (hyz : ∀ i, y i ≤ z i) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (U : Finset ι) : ∀ {f : Finset ι → ℝ}, Monotone f → Submod f →
      (1 - q) * ext U y f + q * ext U z f ≤ ext U (fun i => (1 - q) * y i + q * z i) f := by
  induction U using Finset.induction_on with
  | empty => intro f _ _; simp; linarith
  | insert a U ha ih =>
    intro f hm hs
    rw [ext_insert ha, ext_insert ha, ext_insert ha]
    have h1 := ih hm hs
    have h2 := ih (insert_mono_fun hm a) (insert_submod hs a)
    set w : ι → ℝ := fun i => (1 - q) * y i + q * z i with hw
    have hwa : w a = (1 - q) * y a + q * z a := rfl
    have w0 : 0 ≤ w a := by rw [hwa]; nlinarith [hq.1, hq.2, (hy a).1, (hz a).1]
    have w1 : w a ≤ 1 := by rw [hwa]; nlinarith [hq.1, hq.2, (hy a).2, (hz a).2]
    have hD : ext U z (fun A => f (insert a A)) - ext U z f
        ≤ ext U y (fun A => f (insert a A)) - ext U y f := by
      have := ext_mono_x hy hz hyz U (f := fun A => -(f (insert a A) - f A))
        (fun A B h => neg_le_neg (gain_anti hm hs a h))
      have e (v : ι → ℝ) : ext U v (fun A => -(f (insert a A) - f A))
          = -(ext U v (fun A => f (insert a A)) - ext U v f) := by
        rw [← ext_sub, ← neg_one_mul (ext U v _), ← ext_smul]; congr 1; funext A; ring
      rw [e, e] at this
      linarith
    have k1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 w1)
    have k2 := mul_le_mul_of_nonneg_left h2 w0
    have k3 := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hq.2) hq.1)
      (sub_nonneg.2 (hyz a))) (sub_nonneg.2 hD)
    refine le_trans (le_of_sub_nonneg ?_) (add_le_add k1 k2)
    rw [hwa]
    refine k3.trans (le_of_eq ?_)
    ring

/-- adding a fixed set is the same as raising its coordinates to one -/
theorem ext_union (S : Finset ι) (x : ι → ℝ) (U : Finset ι) : ∀ g : Finset ι → ℝ,
    ext U (fun i => if i ∈ S then 1 else x i) g = ext U x (fun A => g ((S ∩ U) ∪ A)) := by
  induction U using Finset.induction_on with
  | empty => intro g; simp
  | insert a U ha ih =>
    intro g
    rw [ext_insert ha, ext_insert ha]
    by_cases h : a ∈ S
    · have e : S ∩ insert a U = insert a (S ∩ U) := by rw [inter_insert_of_mem h]
      simp only [h, if_true, sub_self, zero_mul, zero_add, one_mul]
      rw [ih, e]
      simp only [insert_union, union_insert, insert_idem]
      ring
    · have e : S ∩ insert a U = S ∩ U := by rw [inter_insert_of_notMem h]
      simp only [h, if_false]
      rw [ih, ih, e]
      simp only [union_insert]

theorem ext_zero (U : Finset ι) : ∀ g : Finset ι → ℝ, ext U (fun _ => 0) g = g ∅ := by
  induction U using Finset.induction_on with
  | empty => intro g; simp
  | insert a U ha ih => intro g; rw [ext_insert ha, ih]; ring

/-- the probability that `R` misses `W` -/
theorem ext_miss (x : ι → ℝ) (W : Finset ι) (U : Finset ι) :
    ext U x (fun A => if Disjoint A W then 1 else 0) = ∏ i ∈ U ∩ W, (1 - x i) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [ext_insert ha, ih]
    by_cases h : a ∈ W
    · have : (fun A => if Disjoint (insert a A) W then (1 : ℝ) else 0) = fun _ => 0 * 0 := by
        funext A; rw [if_neg]; · ring
        · rw [disjoint_insert_left]; exact fun q => q.1 h
      rw [this, ext_smul, insert_inter_of_mem h, prod_insert (fun q => ha (mem_inter.1 q).1)]
      ring
    · have : (fun A => if Disjoint (insert a A) W then (1 : ℝ) else 0)
          = fun A => if Disjoint A W then 1 else 0 := by
        funext A; simp only [disjoint_insert_left, h, not_false_eq_true, true_and]
      rw [this, ih, insert_inter_of_notMem h]
      ring

/-- total mass one -/
theorem ext_one (x : ι → ℝ) (U : Finset ι) : ext U x (fun _ => 1) = 1 := by
  have := ext_miss x ∅ U
  simpa using this

/-- the probability that `R` contains `V` -/
theorem ext_contains (x : ι → ℝ) (V : Finset ι) (U : Finset ι) : ∀ {W : Finset ι}, V ⊆ U ∪ W →
    Disjoint U W →
    ext U x (fun A => if V ⊆ A ∪ W then 1 else 0) = ∏ i ∈ V \ W, x i := by
  induction U using Finset.induction_on with
  | empty =>
    intro W h _
    rw [empty_union] at h
    simp [h, sdiff_eq_empty_iff_subset.2 h]
  | insert a U ha ih =>
    intro W h hd
    rw [ext_insert ha]
    have haW : a ∉ W := fun q => (disjoint_left.1 hd) (mem_insert_self a U) q
    have hd' : Disjoint U W := hd.mono_left (subset_insert a U)
    have e2 : ext U x (fun A => if V ⊆ insert a A ∪ W then (1 : ℝ) else 0)
        = ∏ i ∈ V \ insert a W, x i := by
      have := ih (W := insert a W) (by rwa [union_insert, ← insert_union])
        (by rw [disjoint_insert_right]; exact ⟨ha, hd'⟩)
      simpa only [union_insert, insert_union] using this
    rw [e2]
    by_cases hV : a ∈ V
    · have e1 : ext U x (fun A => if V ⊆ A ∪ W then (1 : ℝ) else 0) = 0 := by
        refine sum_eq_zero fun A hA => ?_
        dsimp only; rw [if_neg, mul_zero]
        intro q
        rcases mem_union.1 (q hV) with q | q
        · exact ha (mem_powerset.1 hA q)
        · exact haW q
      have e3 : V \ W = insert a (V \ insert a W) := by
        ext i; simp only [mem_sdiff, mem_insert, not_or]
        constructor
        · rintro ⟨h1, h2⟩; by_cases q : i = a
          · exact Or.inl q
          · exact Or.inr ⟨h1, q, h2⟩
        · rintro (rfl | ⟨h1, _, h2⟩); exacts [⟨hV, haW⟩, ⟨h1, h2⟩]
      rw [e1, e3, prod_insert (by simp)]
      ring
    · have e1 := ih (W := W) (fun i hi => by
        rcases mem_union.1 (h hi) with q | q
        · rcases mem_insert.1 q with q | q
          · exact absurd (q ▸ hi) hV
          · exact mem_union_left _ q
        · exact mem_union_right _ q) hd'
      have e3 : V \ insert a W = V \ W := by
        ext i; simp only [mem_sdiff, mem_insert, not_or]
        exact ⟨fun q => ⟨q.1, q.2.2⟩, fun q => ⟨q.1, fun r => hV (r ▸ q.1), q.2⟩⟩
      rw [e1, e3]
      ring

end LimitedGap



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
def trunc (t : ℕ) (x : ι → ℝ) (S : Finset ι) : ℝ := (∏ i ∈ S, x i) * T (t - #S) Sᶜ x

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
    (1 - x) ^ (P / x) ≤ 1 - 2 * P := by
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
    cc (Fintype.card ι - 2) * ∑ S ∈ 𝒜, p S * f S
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
