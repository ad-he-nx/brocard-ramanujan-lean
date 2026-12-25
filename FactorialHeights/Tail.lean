module

public import FactorialHeights.Center

@[expose] public section

/-! # The uniform error after cancelling two coefficients
The dependence on the leading coefficient saves two powers of the height. -/
noncomputable section
namespace FactorialHeights.Near
open Polynomial Finset
variable {d n N : ℕ} {a b m : ℤ} {P : ℤ[X]}

lemma binomial_coeff (a b : ℤ) (d i : ℕ) (hi : i ≤ d) :
    ((C a * X + C b)^d).coeff i =
      a^i * b^(d-i) * (d.choose i:ℤ) := by
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, mul_pow, ← C_eq_natCast, ← C_pow, coeff_mul_C, coeff_C_mul]
  rw [Finset.sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
  · rw [coeff_X_pow_self,mul_one]
  · intro j _ hj
    simp [coeff_X_pow, hj.symm]

def size (P : ℤ[X]) (m : ℤ) := max (H P) (arg m)
def F (d : ℕ) := (d-2+1) * (d^d + d^d * 2^d)

lemma F_pos (hd : 2 ≤ d) : 0 < F d := by
  unfold F
  have : 0 < d := by omega
  positivity
lemma size_pos (P : ℤ[X]) (m : ℤ) : 0 < size P m := (arg_pos m).trans_le (le_max_right _ _)
lemma deg_abs_pos (hd : 2 ≤ d) (hp : P.natDegree = d) : 0 < P.leadingCoeff.natAbs :=
  Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)))

lemma scale_abs (hd : 2 ≤ d) (a : ℤ) :
    (scale d a).natAbs = d^d*a.natAbs^(d-1) := by
  rw [scale,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,
    mul_pow,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]

lemma centered_abs (hd : 2 ≤ d) (hp : P.natDegree = d) (m : ℤ) :
    (center d P.leadingCoeff (P.coeff (d-1)) m).natAbs ≤
      (d+1)*(P.leadingCoeff.natAbs*size P m) := by
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,add_mul,one_mul,mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((le_max_right 1 _).trans (le_max_right _ _))))
    ((coeff_le _ _).trans ((le_max_left _ _).trans
      (Nat.le_mul_of_pos_left _ (deg_abs_pos hd hp))))

lemma coefficient_power_bound {i h u v t : ℕ} (hi : i ≤ d-2) (hd : 2 ≤ d)
    (hu : 0 < u) (hv : v ≤ t) (ht : h ≤ t) :
    (d*u)^i * h^(d-i) * d.choose i * v^i ≤
      d^d * 2^d * (h^2 * (u*t)^(d-2)) := by
  have hd' : 0 < d := by omega
  have hh : h^(d-i)*v^i ≤ h^2*t^(d-2) := by
    conv_lhs => rw [show d-i = 2+(d-2-i) by omega, pow_add, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul (Nat.pow_le_pow_left ht _)
      (Nat.pow_le_pow_left hv _)).trans_eq (by rw [← pow_add,Nat.sub_add_cancel hi]))
  rw [mul_pow,mul_pow]
  calc
    _ = d^i * u^i * d.choose i * (h^(d-i)*v^i) := by ring
    _ ≤ d^d * u^(d-2) * 2^d * (h^2*t^(d-2)) := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hd' (by omega))
        (Nat.pow_le_pow_right hu hi)) (Nat.choose_le_two_pow _ _)) hh
    _ = _ := by ring

lemma tail_bound (hd : 2 ≤ d) (hp : P.natDegree = d) (m : ℤ) :
    (scale d P.leadingCoeff * P.eval m -
      center d P.leadingCoeff (P.coeff (d-1)) m ^ d).natAbs ≤
      F d * (H P ^ 2 * (P.leadingCoeff.natAbs * size P m) ^ (d-2)) := by
  let a := P.leadingCoeff
  let b := P.coeff (d-1)
  let Q := C (scale d a)*P - (C ((d:ℤ)*a)*X+C b)^d
  have hQ : Q.natDegree ≤ d-2 := (cancel_two hd hp).1
  have he : Q.eval m = scale d P.leadingCoeff * P.eval m -
      center d P.leadingCoeff (P.coeff (d-1)) m ^ d := by simp [Q,a,b,center]
  have ha : 0 < a.natAbs := deg_abs_pos hd hp
  have ha' : a.natAbs ≤ H P := coeff_le P _
  have hb : b.natAbs ≤ H P := coeff_le P _
  have hm : m.natAbs ≤ size P m := (le_max_right _ _).trans (le_max_right _ _)
  rw [← he,eval_eq_sum_range' (lt_of_le_of_lt hQ (Nat.lt_succ_self _))]
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [F,mul_assoc]
  refine le_trans (sum_le_sum (g := fun _ => (d^d + d^d*2^d) *
      (H P ^ 2 * (a.natAbs * size P m) ^ (d-2))) ?_) (by simp [a])
  intro i hi
  have hh := Nat.lt_succ_iff.mp (mem_range.mp hi)
  unfold Q
  rw [Int.natAbs_mul,Int.natAbs_pow,coeff_sub,coeff_C_mul,
    binomial_coeff _ _ _ _ (by omega)]
  apply (Nat.mul_le_mul_right _ (Int.natAbs_sub_le _ _)).trans
  rw [add_mul,add_mul,Int.natAbs_mul,scale_abs hd]
  refine Nat.add_le_add ?_ ?_
  · have hs : a.natAbs^(d-1) = a.natAbs^(d-2) * a.natAbs := by
      rw [← pow_succ,show d-2+1=d-1 by omega]
    rw [hs,mul_pow]
    calc
      _ ≤ d^d * (a.natAbs^(d-2) * H P) * H P * (size P m)^(d-2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha'))
          (coeff_le _ _)) ((Nat.pow_le_pow_left hm _).trans
          (Nat.pow_le_pow_right (size_pos P m) hh))
      _ = _ := by ring
  · simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)))).trans
        (coefficient_power_bound hh hd ha hm (le_max_left _ _))

theorem leading_dominates_strong {P : ℤ[X]} (hp : P ≠ 0) {m : ℤ} (hm : 2*H P < m.natAbs) :
    P.leadingCoeff.natAbs * arg m ^ P.natDegree < 2 * (P.eval m).natAbs := by
  let d := P.natDegree
  let T := ∑ i ∈ range d, P.coeff i * m^i
  have ht : 2 * T.natAbs < m.natAbs ^ d := by
    have hu : T.natAbs ≤ (∑ i ∈ range d, m.natAbs^i) * H P := by
      apply (Int.natAbs_sum_le _ _).trans
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [Int.natAbs_mul, Int.natAbs_pow, mul_comm]
      exact Nat.mul_le_mul_left _ (coeff_le P i)
    have h₁ := geom_sum_mul_add (m.natAbs - 1) d
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m.natAbs)] at h₁
    have h₂ := Nat.mul_le_mul_left (∑ i ∈ range d, m.natAbs^i)
      (show 2*H P ≤ m.natAbs - 1 by omega)
    rw [mul_left_comm _ 2] at h₂
    omega
  have he : P.eval m = T + P.leadingCoeff * m ^ d := by
    rw [eval_eq_sum_range, sum_range_succ]; rfl
  have hh := Int.natAbs_sub_le (P.eval m) T
  have hsub : P.eval m - T = P.leadingCoeff * m ^ d := by rw [he]; ring
  rw [hsub,Int.natAbs_mul,Int.natAbs_pow] at hh
  have h₁ : m.natAbs ^ d ≤ _ := Nat.le_mul_of_pos_left (m.natAbs ^ d)
    (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp))
  rw [arg,max_eq_right (by omega : 1 ≤ m.natAbs)]
  change P.leadingCoeff.natAbs * m.natAbs ^ d < _
  omega

end FactorialHeights.Near
