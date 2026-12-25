module

public import FactorialHeights.Monomial

@[expose] public section

/-! # A finite set of inequalities for each split representation

The distinguished root is chosen before the abc parameter. This order of
quantifiers lets the argument take a limit for every fixed positive loss. -/

noncomputable section
namespace FactorialHeights
open Finset Polynomial

def ρ (n r : ℕ) :=
  if r = 0 then (0:ℝ) else n * (ℓ r + ℓ 4) + 4 * r * (1 + ℓ n)

theorem rho_nonneg (n r : ℕ) : 0 ≤ ρ n r := by
  have := ℓ_nonneg n
  have := ℓ_nonneg r
  have := ℓ_nonneg 4
  unfold ρ
  split <;> positivity

def defect (S : Finset ℕ) (x : ℕ → ℚ) (z : ℚ) := S.filter fun i => x i ≠ z
def copies (S : Finset ℕ) (x : ℕ → ℚ) (z : ℚ) := S.filter fun i => x i = z

theorem copies_add (S : Finset ℕ) (x : ℕ → ℚ) (z : ℚ) :
    (copies S x z).card + (defect S x z).card = S.card :=
  card_filter_add_card_filter_not ..

theorem copies_prod {α : Type*} [CommMonoid α] (S : Finset ℕ) (x : ℕ → ℚ) (z : ℚ) (f : ℚ → α) :
    (∏ i ∈ S, f (x i)) = f z ^ (copies S x z).card * ∏ i ∈ defect S x z, f (x i) := by
  have h : (∏ i ∈ copies S x z, f (x i)) = ∏ _i ∈ copies S x z, f z :=
    prod_congr rfl fun _ hi => congrArg f (mem_filter.mp hi).2
  rw [prod_const] at h
  rw [← h]
  exact (prod_filter_mul_prod_filter_not S (fun i => x i = z) _).symm

theorem sum_cost {n : ℕ} {S T : Finset ℕ} {c m : ℤ} {x : ℕ → ℚ} (hc : c ≠ 0)
    (he : (form c S x).eval m = n.factorial) (hs : S.card ≤ n) (hts : T ⊆ S) :
    ∑ i ∈ T, cost m (x i) ≤ μ (form c S x) + ρ n T.card := by
  have hr : ∑ i ∈ T, R (valAt m (x i)) ≤ ρ n T.card := by
    by_cases h : T.card = 0
    · simp [card_eq_zero.mp h, ρ]
    rw [ρ, ite_eq_right h]
    exact sum_R_le ((card_le_card hts).trans hs) (subset_dvd he hts)
  have hh : ∑ i ∈ T, ht (x i) ≤ μ (form c S x) :=
    (le_add_of_nonneg_left (ℓ_nonneg _)).trans (subset_ht hc x hts)
  simp only [cost, Line.cost, sum_add_distrib]
  exact add_le_add hh hr

theorem complementary {n : ℕ} {S : Finset ℕ} {c m : ℤ} {x : ℕ → ℚ} (hc : c ≠ 0)
    (he : (form c S x).eval m = n.factorial) (z : ℚ) :
    K n (copies S x z).card ≤ μ (form c S x) +
      (defect S x z).card * (ℓ 2 + ℓ (arg m)) := by
  let T := defect S x z
  have hts : T ⊆ S := filter_subset _ _
  have h := eval_form c S x m
  rw [he, Int.natAbs_natCast, copies_prod S x z (valAt m), mul_left_comm] at h
  have hval : ∀ i ∈ T, 0 < valAt m (x i) := fun i hi => valAt_pos he i (hts hi)
  have hk := ℓ_mono (Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hc) (prod_pos hval))
    (κ_dvd_complement (Nat.factorial_ne_zero n) h.symm))
  rw [ℓ_mul (Int.natAbs_pos.mpr hc) (prod_pos hval), ℓ_prod hval] at hk
  have hh := sum_le_sum (s := T) (fun i _ => valAt_le m (x i))
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh
  change _ ≤ μ _ + T.card * _
  unfold K
  linarith [subset_ht hc x hts]

theorem repeated_upper {n : ℕ} {S : Finset ℕ} {c m : ℤ} {x : ℕ → ℚ} (hc : c ≠ 0)
    (he : (form c S x).eval m = n.factorial) {z : ℚ} (hv : 0 < valAt m z) :
    (copies S x z).card * ℓ (arg m) ≤ L n + μ (form c S x) + S.card * ℓ 2 := by
  let T := copies S x z
  have hts : T ⊆ S := filter_subset _ _
  have hh := subset_ht hc x hts
  have hh' : (∑ i ∈ T, ht (x i)) = ∑ _i ∈ T, ht z :=
    sum_congr rfl fun _ hi => congrArg ht (mem_filter.mp hi).2
  rw [hh', sum_const, nsmul_eq_mul] at hh
  have hd := subset_dvd he hts
  have hd' : (∏ i ∈ T, valAt m (x i)) = ∏ _i ∈ T, valAt m z :=
    prod_congr rfl fun _ hi => congrArg (valAt m) (mem_filter.mp hi).2
  rw [hd', prod_const] at hd
  have hl := ℓ_mono (Nat.le_of_dvd (Nat.factorial_pos _) hd)
  rw [ℓ_pow] at hl
  have harg : ℓ (arg m) ≤ ℓ 2 + (ℓ (valAt m z) + ht z) := by
    apply (Line.arg_bound (lin z) m (Int.natAbs_pos.mp hv)).trans
    apply add_le_add_right
    apply max_le
    · exact (sub_le_self _ (ℓ_nonneg _)).trans (le_add_of_nonneg_right (ℓ_nonneg _))
    · exact le_add_of_nonneg_left (ℓ_nonneg _)
  have hc' : (T.card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card hts)
  change (T.card:ℝ) * _ ≤ _
  unfold L
  linarith [ℓ_nonneg c.natAbs,
    mul_le_mul_of_nonneg_right hc' (ℓ_nonneg 2),
    mul_le_mul_of_nonneg_left harg (Nat.cast_nonneg (α := ℝ) T.card)]

theorem distinct_lower {n : ℕ} {S : Finset ℕ} {c m : ℤ} {x : ℕ → ℚ} (hc : c ≠ 0)
    (he : (form c S x).eval m = n.factorial) (hs : S.card ≤ n)
    {z : ℚ} (hv : 0 < valAt m z)
    {δ C : ℝ} (hδ : 0 < δ) (hp : PairBound δ C) :
    (defect S x z).card * ℓ (arg m) ≤ (defect S x z).card * (C + (1+δ) * cost m z)
      + (1+δ) * (μ (form c S x) + ρ n (defect S x z).card) := by
  let T := defect S x z
  have hts : T ⊆ S := filter_subset _ _
  have hsum : ∑ _i ∈ T, ℓ (arg m) ≤ ∑ i ∈ T, (C + (1+δ)*cost m z + (1+δ)*cost m (x i)) := by
    apply sum_le_sum
    intro i hi
    have hne := (mem_filter.mp hi).2
    have hb := hp m (lin (x i)) (lin z) (Int.natAbs_pos.mp (valAt_pos he i (hts hi)))
      (Int.natAbs_pos.mp hv) (lin_det hne)
    unfold cost
    linarith
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  exact hsum.trans (add_le_add_right (mul_le_mul_of_nonneg_left (sum_cost hc he hs hts)
    (by linarith)) _)


/-- The properties of the distinguished root used in the limiting argument. -/
structure Budget (n d : ℕ) (P : ℤ[X]) (m : ℤ) (z : ℚ) (r : ℕ) : Prop where
  lt : r < d
  copies_eq : mult P z = d - r
  others : ∀ w : ℂ, w ≠ (z:ℂ) → mult P w ≤ r
  eval_lower : L n ≤ μ P + d * ℓ (arg m)
  eval_upper : ((d-r : ℕ):ℝ) * ℓ (arg m) ≤ L n + μ P + d * ℓ 2
  average : d * cost m z ≤ μ P + ρ n d
  power : K n (d-r) ≤ μ P + r * (ℓ 2 + ℓ (arg m))
  pair : ∀ {δ C : ℝ}, 0 < δ → PairBound δ C →
    r * ℓ (arg m) ≤ r * (C + (1+δ) * cost m z) + (1+δ) * (μ P + ρ n r)
  rigid : r = 0 → H P ≤ κ d n.factorial → Standard n d P

theorem form_budget {n : ℕ} {S : Finset ℕ} {c m : ℤ} {x : ℕ → ℚ} (hc : c ≠ 0)
    (he : (form c S x).eval m = n.factorial) (hs : S.card ≤ n) (hd : 2 ≤ S.card) :
    ∃ z r, Budget n S.card (form c S x) m z r := by
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun i => cost m (x i))
    (card_pos.mp (by omega))
  let z := x i
  let r := (defect S x z).card
  have ha : (copies S x z).card + r = S.card := copies_add S x z
  have hpos : 0 < (copies S x z).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩
  have hsub : S.card - r = (copies S x z).card := by omega
  have hv : 0 < valAt m z := valAt_pos he i hi
  refine ⟨z, r, ?_⟩
  constructor
  · omega
  · rw [mult_form hc, hsub]
    congr 1
    ext j
    simp [copies, eq_comm]
  · intro w hw
    rw [mult_form hc]
    apply card_le_card
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,fun h => hw (hj'.trans (congrArg (fun t : ℚ => (t : ℂ)) h))⟩
  · have h := eval_log_bound he
    rw [form_degree hc] at h
    unfold μ
    rw [form_degree hc]
    exact h
  · rw [hsub]
    exact repeated_upper hc he hv
  · have hm := sum_le_sum (s := S) (f := fun _ => cost m z) hmin
    rw [sum_const, nsmul_eq_mul] at hm
    exact hm.trans (sum_cost hc he hs (Finset.Subset.refl _))
  · rw [hsub]
    exact complementary hc he z
  · exact fun hδ hp => distinct_lower hc he hs hv hδ hp
  · intro hr hb
    apply pure_rigidity (c := c) (x := z) hd he _ hb
    have hT : defect S x z = ∅ := card_eq_zero.mp hr
    have hS : (copies S x z).card = S.card := by omega
    rw [form, copies_prod S x z (fun t => (lin t).poly), hT, prod_empty, mul_one, hS]

theorem split_budget {n d : ℕ} {P : ℤ[X]} {m : ℤ} (hs : Split P)
    (he : P.eval m = n.factorial) (hd : P.natDegree = d) (hdn : d ≤ n) (h2 : 2 ≤ d) :
    ∃ z r, Budget n d P m z r := by
  have hp : P ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  obtain ⟨c,x,hc,h⟩ := factor_split P hp hs
  rw [hd] at h
  rw [h] at he ⊢
  simpa only [card_range] using form_budget hc he (by simpa) (by simpa)

end FactorialHeights
