module

public import FactorialHeights.Split

@[expose] public section

/-! # The Mahler and evaluation budgets for split polynomials -/

noncomputable section
namespace FactorialHeights
open Finset Polynomial

/-- Replacing sqrt(d+1) by d+1 in the Mahler estimate is harmless and
makes all comparisons with the evaluation bound exact. -/
def μ (P : ℤ[X]) := ℓ (P.natDegree + 1) + ℓ (H P)
def M (P : ℤ[X]) := P.mapMahlerMeasure (Int.castRingHom ℂ)
def ht (z : ℚ) := ℓ (lin z).size
def valAt (m : ℤ) (z : ℚ) := ((lin z).value m).natAbs
def cost (m : ℤ) (z : ℚ) := (lin z).cost m

theorem norm_int (a : ℤ) : ‖a‖ = (a.natAbs:ℝ) := by
  rw [Int.norm_eq_abs]
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem M_le (P : ℤ[X]) : M P ≤ ((P.natDegree+1:ℕ):ℝ) * H P := by
  have hc : P.support.card ≤ P.natDegree + 1 := by
    rw [← card_range (P.natDegree+1)]
    exact card_le_card fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hi)))
  refine (P.mapMahlerMeasure_le_sum_norm_coeff (Int.castRingHom ℂ)
    Complex.isometry_intCast).trans ?_
  rw [Polynomial.sum_def]
  refine (sum_le_sum (g := fun _ => (H P:ℝ)) fun i _ => ?_).trans ?_
  · rw [norm_int]
    exact Nat.cast_le.mpr (coeff_le P i)
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)

theorem M_line (f : Line) : M f.poly = (f.size:ℝ) := by
  rw [M, mapMahlerMeasure_eq, Line.poly, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
    map_C, mahlerMeasure_C_mul_X_add_C (by simpa using f.ha), Line.size, Nat.cast_max]
  change max ‖(f.a:ℂ)‖ ‖(f.b:ℂ)‖ = _
  rw [Complex.norm_intCast, Complex.norm_intCast, ← Int.norm_eq_abs, ← Int.norm_eq_abs,
    norm_int, norm_int]

theorem M_form (c : ℤ) (S : Finset ℕ) (x : ℕ → ℚ) :
    M (form c S x) = ((c.natAbs * ∏ i ∈ S, (lin (x i)).size : ℕ) : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [form, prod_empty, mul_one, prod_empty, mul_one, M,
      mapMahlerMeasure_const _ Complex.isometry_intCast, norm_int]
  | @insert i S hi ih =>
    have he : form c (insert i S) x = form c S x * (lin (x i)).poly := by
      rw [form, form, prod_insert hi]
      ring
    rw [he, prod_insert hi, mul_left_comm, Nat.cast_mul, ← ih, ← M_line]
    exact (mapMahlerMeasure_mul _ _ _).trans (mul_comm _ _)

theorem ht_le {c : ℤ} (hc : c ≠ 0) (S : Finset ℕ) (x : ℕ → ℚ) :
    ℓ c.natAbs + ∑ i ∈ S, ht (x i) ≤ μ (form c S x) := by
  have hm := M_le (form c S x)
  rw [M_form, ← Nat.cast_mul] at hm
  have hh := Nat.cast_le (α := ℝ) |>.mp hm
  have hp : form c S x ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc)
    (prod_ne_zero_iff.mpr fun _ _ => Line.poly_ne _)
  have he := ℓ_mono hh
  rw [ℓ_mul (Int.natAbs_pos.mpr hc) (prod_pos fun _ _ => Line.size_pos _),
    ℓ_prod (fun _ _ => Line.size_pos _), ℓ_mul (Nat.succ_pos _) (H_pos hp)] at he
  exact he

theorem eval_form (c : ℤ) (S : Finset ℕ) (x : ℕ → ℚ) (m : ℤ) :
    ((form c S x).eval m).natAbs = c.natAbs * ∏ i ∈ S, valAt m (x i) := by
  simp only [form, eval_mul, eval_C, eval_prod, Line.eval_poly, Int.natAbs_mul, natAbs_prod, valAt]

theorem valAt_le (m : ℤ) (z : ℚ) :
    ℓ (valAt m z) ≤ ℓ 2 + ht z + ℓ (arg m) := by
  let f := lin z
  have h : valAt m z ≤ 2 * f.size * arg m := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, two_mul, add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
      ((le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (arg_pos _)))
  have hb := ℓ_mono h
  rw [ℓ_mul (Nat.mul_pos (by decide) f.size_pos) (arg_pos _), ℓ_mul (by decide) f.size_pos] at hb
  exact hb

theorem valAt_pos {c : ℤ} {S : Finset ℕ} {x : ℕ → ℚ} {m : ℤ} {n : ℕ}
    (he : (form c S x).eval m = n.factorial) : ∀ i ∈ S, 0 < valAt m (x i) := by
  have h := eval_form c S x m
  rw [he, Int.natAbs_natCast] at h
  have hp := mul_ne_zero_iff.mp (h ▸ Nat.factorial_ne_zero n :
    c.natAbs * (∏ i ∈ S, valAt m (x i)) ≠ 0)
  exact fun i hi => Nat.pos_of_ne_zero (prod_ne_zero_iff.mp hp.2 i hi)

theorem subset_dvd {c : ℤ} {S T : Finset ℕ} {x : ℕ → ℚ} {m : ℤ} {n : ℕ}
    (he : (form c S x).eval m = n.factorial) (hT : T ⊆ S) :
    (∏ i ∈ T, valAt m (x i)) ∣ n.factorial := by
  have h := eval_form c S x m
  rw [he, Int.natAbs_natCast] at h
  rw [h]
  exact (prod_dvd_prod_of_subset _ _ _ hT).trans (dvd_mul_left _ _)

/-- Useful for all subsets of the root indices, including all copies
of a single root and the complement of such a set. -/
theorem subset_ht {c : ℤ} (hc : c ≠ 0) {S T : Finset ℕ} (x : ℕ → ℚ) (hT : T ⊆ S) :
    ℓ c.natAbs + ∑ i ∈ T, ht (x i) ≤ μ (form c S x) :=
  (add_le_add_right (sum_le_sum_of_subset_of_nonneg hT
    (fun _ _ _ => ℓ_nonneg _)) _).trans (ht_le hc S x)

end FactorialHeights
