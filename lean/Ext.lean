import Base

/-!
# The multilinear extension

`ext U x f` is the expectation of `f R`, where `R ⊆ U` contains each `i ∈ U` independently with
probability `x i`.
-/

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
