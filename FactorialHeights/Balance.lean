module
public import Mathlib.Data.Nat.Prime.Factorial

public import FactorialHeights.Monomial

@[expose] public section

/-! # Balancing products of prime factors -/

noncomputable section
namespace FactorialHeights
open Finset Polynomial

/-- Assign the next list entry to a currently smallest product. -/
theorem balanced_list {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (l : List ℕ) (hl : ∀ p ∈ l, 0 < p ∧ p ≤ n) :
    ∃ t : ℕ → ℕ, (∀ i, 0 < t i) ∧ (∏ i ∈ range r, t i) = l.prod ∧
      ∀ i ∈ range r, ∀ j ∈ range r, t i ≤ n * t j := by
  induction l with
  | nil => exact ⟨fun _ => 1, fun _ => Nat.one_pos, by simp, fun _ _ _ _ => by simpa⟩
  | cons p l ih =>
    obtain ⟨hp,hpn⟩ := hl p (by simp)
    obtain ⟨t,ht,he,hb⟩ := ih (fun q hq => hl q (by simp [hq]))
    obtain ⟨k,hk,hmin⟩ := (range r).exists_min_image t (nonempty_range_iff.mpr hr.ne')
    let u := fun i => (if i = k then p else 1) * t i
    have hu : ∀ i, t i ≤ u i := by
      intro i
      unfold u
      split
      · exact Nat.le_mul_of_pos_left _ hp
      · simp
    refine ⟨u, fun i => (ht i).trans_le (hu i), ?_, ?_⟩
    · unfold u
      rw [prod_mul_distrib, he]
      simp [hk]
    · intro i hi j hj
      refine le_trans ?_ (Nat.mul_le_mul_left n (hu j))
      by_cases h : i = k
      · subst i
        simpa [u] using Nat.mul_le_mul hpn (hmin j hj)
      · simpa [u,h] using hb i hi j hj

theorem balanced_kappa {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (s : ℕ) :
    ∃ t : ℕ → ℕ, (∀ i, 0 < t i) ∧ (∏ i ∈ range r, t i) = κ s n.factorial ∧
      ∀ i ∈ range r, r * ℓ (t i) ≤ K n s + r * ℓ n := by
  let k := κ s n.factorial
  have h : ∀ p ∈ k.primeFactorsList, 0 < p ∧ p ≤ n := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    exact ⟨hpp.pos, hpp.dvd_factorial.mp
      ((Nat.dvd_of_mem_primeFactorsList hp).trans (κ_dvd s (Nat.factorial_ne_zero n)))⟩
  obtain ⟨t,ht,he,hb⟩ := balanced_list hn hr _ h
  rw [Nat.prod_primeFactorsList (κ_pos _ _).ne'] at he
  refine ⟨t,ht,he,?_⟩
  intro i hi
  have hh : ∑ _j ∈ range r, ℓ (t i) ≤ ∑ j ∈ range r, (ℓ n + ℓ (t j)) := by
    apply sum_le_sum
    intro j hj
    rw [← ℓ_mul hn (ht j)]
    exact ℓ_mono (hb i hi j hj)
  rw [sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
    ← ℓ_prod (fun j _ => ht j), he, add_comm] at hh
  exact hh

/-- Use a strictly negative remainder, including when m divides t. -/
def digit (m t : ℕ) : Line where
  a := ((t / m + 1 : ℕ) : ℤ)
  b := (t % m : ℕ) - (m : ℤ)
  ha := by positivity

theorem digit_value (m t : ℕ) : (digit m t).value m = t := by
  have h : (t % m : ℕ) + m * (t / m) = t := Nat.mod_add_div _ _
  have hh := congrArg (Nat.cast : ℕ → ℤ) h
  simp only [digit, Line.value]
  push_cast at hh ⊢
  linarith

theorem digit_b {m : ℕ} (hm : 0 < m) (t : ℕ) : (digit m t).b < 0 := by
  have := Nat.mod_lt t hm
  simp only [digit]
  omega

def width (f : Line) := f.a.natAbs + f.b.natAbs

theorem width_pos (f : Line) : 0 < width f :=
  f.a_pos.trans_le (Nat.le_add_right _ _)

theorem digit_width {m : ℕ} (hm : 0 < m) (t : ℕ) :
    ℓ (width (digit m t)) ≤ ℓ 3 + max (ℓ m) (ℓ t - ℓ m) := by
  have h : width (digit m t) ≤ t / m + 1 + m := by
    have := Nat.mod_lt t hm
    simp only [width, digit, Int.natAbs_natCast]
    omega
  by_cases hq : t / m ≤ m
  · have hh := ℓ_mono (show width (digit m t) ≤ 3*m by omega)
    rw [ℓ_mul (by decide) hm] at hh
    exact hh.trans (add_le_add_right (le_max_left _ _) _)
  · have hq' : 0 < t / m := by omega
    have hh := ℓ_mono (show width (digit m t) ≤ 3*(t/m) by omega)
    rw [ℓ_mul (by decide) hq'] at hh
    have hv := ℓ_mono (Nat.div_mul_le_self t m)
    rw [ℓ_mul hq' hm] at hv
    exact hh.trans (add_le_add_right ((le_sub_iff_add_le.mpr hv).trans (le_max_right _ _)) _)

theorem H_prod_line (S : Finset ℕ) (f : ℕ → Line) :
    H (∏ i ∈ S, (f i).poly) ≤ ∏ i ∈ S, width (f i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    simpa using (H_monomial 1 0).le
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, mul_comm, mul_comm (width (f i))]
    exact (Line.mul_bound _ _).trans (Nat.mul_le_mul_right _ ih)

theorem product_width {n r : ℕ} (hr : 0 < r) (s : ℕ) (t : ℕ → ℕ)
    (hb : ∀ i ∈ range r, r * ℓ (t i) ≤ K n s + r * ℓ n)
    {m : ℕ} (hm : 0 < m) :
    ℓ (∏ i ∈ range r, width (digit m (t i))) ≤
      r * ℓ 3 + max (r * ℓ m) (K n s - r * ℓ m + r * ℓ n) := by
  rw [ℓ_prod (fun _ _ => width_pos _)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
  rw [mul_sum]
  have h : ∀ i ∈ range r, r * ℓ (width (digit m (t i))) ≤
      r * ℓ 3 + max (r * ℓ m) (K n s - r * ℓ m + r * ℓ n) := by
    intro i hi
    have hw := mul_le_mul_of_nonneg_left (digit_width hm (t i)) (Nat.cast_nonneg (α := ℝ) r)
    rw [mul_add, mul_max_of_nonneg _ _ (by positivity), mul_sub] at hw
    exact hw.trans (add_le_add_right (max_le_max le_rfl (by linarith [hb i hi])) _)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum h


def prescribed (d r : ℕ) (P : ℤ[X]) : Prop :=
  Split P ∧ ∃ z : ℂ, mult P z = d-r

def U (n d r : ℕ) : ℝ :=
  let b := ℓ (core (d-r) n.factorial)
  r * ℓ 3 + max (r*b) (K n (d-r) - r*b + r * ℓ n)

theorem product_zero_mult (S : Finset ℕ) (f : ℕ → Line)
    (hb : ∀ i ∈ S, (f i).b ≠ 0) (s : ℕ) :
    mult ((∏ i ∈ S, (f i).poly) * X^s) 0 = s := by
  let Q := ∏ i ∈ S, (f i).poly
  have he : (Q.map (Int.castRingHom ℂ)).eval 0 ≠ 0 := by
    simp only [Q, Polynomial.map_prod, eval_prod, Line.poly, Polynomial.map_add,
      Polynomial.map_mul, map_C, map_X, eval_add, eval_mul, eval_C, eval_X, mul_zero,
      zero_add, Int.coe_castRingHom]
    exact prod_ne_zero_iff.mpr fun i hi => by exact_mod_cast hb i hi
  have hq : Q.map (Int.castRingHom ℂ) ≠ 0 := by
    intro hz
    exact he (by rw [hz, eval_zero])
  have hr := rootMultiplicity_eq_zero (x := (0:ℂ)) (p := Q.map (Int.castRingHom ℂ)) he
  rw [mult, Polynomial.map_mul, Polynomial.map_pow, map_X]
  simpa only [map_zero, sub_zero, hr, zero_add] using
    (rootMultiplicity_mul_X_sub_C_pow (a := (0:ℂ)) (n := s) hq)

theorem construct {n d r : ℕ} (hn : 0 < n) (hrd : r < d) :
    ∃ P : ℤ[X], Split P ∧ Represents n d P ∧ mult P 0 = d-r ∧ ℓ (H P) ≤ U n d r := by
  obtain rfl | hr := Nat.eq_zero_or_pos r
  · refine ⟨mono n d, mono_split n d, mono_rep n d, mono_mult n d, ?_⟩
    simp only [U, Nat.sub_zero, Nat.cast_zero, zero_mul, zero_add, sub_zero, add_zero, mono_H]
    exact le_max_right _ _
  let s := d-r
  let m := core s n.factorial
  have hm : 0 < m := core_pos _ _
  obtain ⟨t,_,he,hb⟩ := balanced_kappa hn hr s
  let f := fun i => digit m (t i)
  let Q := ∏ i ∈ range r, (f i).poly
  have hq : Q ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => Line.poly_ne _
  refine ⟨Q * X ^ s, ?_, ⟨?_, (m:ℤ), ?_⟩, ?_, ?_⟩
  · rw [Split, Polynomial.map_mul, Polynomial.map_pow, map_X]
    unfold Q
    rw [Polynomial.map_prod]
    exact (Splits.prod (fun _ _ => Line.split _)).mul (Splits.X_pow _)
  · rw [natDegree_mul hq (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    unfold Q
    rw [natDegree_prod _ _ (fun _ _ => Line.poly_ne _)]
    simp [s, Nat.add_sub_of_le hrd.le]
  · rw [eval_mul, eval_pow, eval_X]
    unfold Q
    rw [eval_prod]
    simp only [Line.eval_poly, f, digit_value]
    rw [← Nat.cast_prod, he]
    exact_mod_cast κ_mul_core_pow s (Nat.factorial_ne_zero n)
  · exact product_zero_mult (range r) f (fun i _ => (digit_b hm (t i)).ne) s
  · exact (ℓ_mono ((H_mul_X_pow_le Q s).trans (H_prod_line (range r) f))).trans
      (product_width hr s t hb hm)

theorem prescribed_min_exists {n d r : ℕ} (hn : 0 < n) (hrd : r < d) :
    ∃ P, IsMin (prescribed d r) n d P := by
  obtain ⟨P,hs,hr,hm,_⟩ := construct hn hrd
  exact min_exists ⟨P,⟨hs,0,hm⟩,hr⟩

theorem split_min_exists (n d : ℕ) : ∃ P, IsMin Split n d P :=
  min_exists ⟨_,mono_split n d,mono_rep n d⟩

end FactorialHeights
