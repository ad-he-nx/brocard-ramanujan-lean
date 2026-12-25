module

public import FactorialHeights.Monomial
public import FactorialHeights.FixedTools

@[expose] public section

/-! # Cancelling the first two terms of an integer polynomial

This is Luca's change of variable, with bounds uniform in all coefficients.
We retain the leading coefficient, which determines the exceptional case. -/

noncomputable section
namespace FactorialHeights.Near
open Polynomial Finset
variable {d n N : ℕ} {a b m : ℤ} {P : ℤ[X]}

def scale (d : ℕ) (a : ℤ) := (d:ℤ)*((d:ℤ)*a)^(d-1)
def center (d : ℕ) (a b m : ℤ) := (d:ℤ)*a*m+b
def W (d : ℕ) (P : ℤ[X]) := (d+1)*H P
def error (N : ℕ) (P : ℤ[X]) (m : ℤ) := ((N:ℤ)-P.eval m).natAbs

lemma scale_mul (hd : 1 ≤ d) (a : ℤ) : scale d a * a = ((d:ℤ)*a)^d := by
  unfold scale
  rw [mul_right_comm, ← pow_succ', Nat.sub_add_cancel hd]

lemma scale_ne (hd : 1 ≤ d) (ha : a ≠ 0) : scale d a ≠ 0 :=
  mul_ne_zero (by positivity) (pow_ne_zero _ (mul_ne_zero (by positivity) ha))

lemma W_pos (hd : 2 ≤ d) (hp : P.natDegree = d) : 0 < W d P :=
  Nat.mul_pos (Nat.succ_pos d) (H_pos (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)))

lemma two_le_W (hd : 2 ≤ d) (hp : P.natDegree = d) : 2 ≤ W d P :=
  (show 2 ≤ d+1 by omega).trans
    (Nat.le_mul_of_pos_right _ (H_pos (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree))))

lemma scale_size (hd : 2 ≤ d) (hp : P.natDegree = d) :
    (scale d P.leadingCoeff).natAbs * H P ≤ W d P ^ d := by
  have ha : P.leadingCoeff.natAbs ≤ H P := coeff_le P _
  have hx : d * P.leadingCoeff.natAbs ≤ W d P :=
    Nat.mul_le_mul (Nat.le_succ _) ha
  unfold scale
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, mul_right_comm]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ d))
    (Nat.pow_le_pow_left hx (d-1))).trans_eq (by
      change W d P * W d P ^ (d-1) = _
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)])

lemma scale_bound (hd : 2 ≤ d) (hp : P.natDegree = d) :
    (scale d P.leadingCoeff).natAbs ≤ W d P ^ d :=
  (Nat.le_mul_of_pos_right _ (H_pos (ne_zero_of_natDegree_gt
    (by omega : 0 < P.natDegree)))).trans (scale_size hd hp)

lemma line_head (f : Line) (k : ℕ) : (f.poly^k).coeff k = f.a ^ k := by
  have ht : (f.poly^k).natDegree = k := by rw [natDegree_pow,f.degree_poly,mul_one]
  have hh : f.poly.leadingCoeff = f.a := by
    rw [Line.poly, leadingCoeff_add_of_degree_lt',leadingCoeff_C_mul_X]
    exact degree_C_le.trans_lt (by rw [degree_C_mul_X f.ha]; exact zero_lt_one)
  exact (congrArg (f.poly^k).coeff ht.symm).trans
    (coeff_natDegree.trans (by rw [leadingCoeff_pow,hh]))

lemma line_second (f : Line) (k : ℕ) :
    (f.poly^(k+1)).coeff k = (k+1:ℕ) * f.a^k * f.b := by
  induction k with
  | zero => simp [Line.poly]
  | succ k ih =>
    rw [pow_succ (n := k+1)]
    have hh := line_head f (k+1)
    unfold Line.poly at ih hh ⊢
    rw [mul_add, ← mul_assoc, coeff_add,coeff_mul_X,coeff_mul_C,coeff_mul_C,
      ih,hh]
    push_cast
    ring

lemma line_height (f : Line) (d : ℕ) :
    H (f.poly^d) ≤ (f.a.natAbs+f.b.natAbs)^d := by
  induction d with
  | zero =>
    rw [pow_zero,pow_zero]
    simpa using (H_monomial 1 0).le
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (f.mul_bound _).trans (Nat.mul_le_mul_right _ ih)

lemma cancel_two (hd : 2 ≤ d) (hp : P.natDegree = d) :
    let a := P.leadingCoeff
    let b := P.coeff (d-1)
    let Q := C (scale d a)*P - (C ((d:ℤ)*a)*X+C b)^d
    Q.natDegree ≤ d-2 ∧ H Q ≤ 2 * W d P ^ d := by
  have ha := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree))
  let f : Line := ⟨(d:ℤ)*P.leadingCoeff,P.coeff (d-1),mul_ne_zero (by positivity) ha⟩
  let Q := C (scale d P.leadingCoeff)*P - f.poly^d
  change Q.natDegree ≤ _ ∧ H Q ≤ _
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    unfold Q
    rw [coeff_sub,coeff_C_mul,sub_eq_zero]
    rcases (show i = d ∨ i = d-1 ∨ d < i by omega) with rfl | hh | h
    · rw [line_head, ← hp,coeff_natDegree,scale_mul (by omega)]
      rw [hp]
    · subst i
      have h := line_second f (d-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
      rw [h]
      rfl
    · rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega),
        coeff_eq_zero_of_natDegree_lt (p := f.poly ^ d) (by
          rw [natDegree_pow,f.degree_poly,mul_one]; exact h),mul_zero]
  · have hs : f.a.natAbs + f.b.natAbs ≤ W d P := by
      change ((d:ℤ)*P.leadingCoeff).natAbs + (P.coeff _).natAbs ≤ _
      rw [Int.natAbs_mul,Int.natAbs_natCast,W,add_mul,one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (coeff_le P _)) (coeff_le P _)
    apply H_le
    intro i
    unfold Q
    rw [coeff_sub,coeff_C_mul,two_mul]
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul]
    exact Nat.add_le_add ((Nat.mul_le_mul_left _ (coeff_le P i)).trans (scale_size hd hp))
      ((coeff_le _ _).trans ((line_height f d).trans (Nat.pow_le_pow_left hs _)))

lemma residual_bound (hd : 2 ≤ d) (hp : P.natDegree = d) (m : ℤ) :
    (scale d P.leadingCoeff * P.eval m -
      center d P.leadingCoeff (P.coeff (d-1)) m ^ d).natAbs ≤
      (d+1) * (2 * W d P ^ d) * arg m ^ (d-2) := by
  let Q := C (scale d P.leadingCoeff)*P -
    (C ((d:ℤ)*P.leadingCoeff)*X+C (P.coeff (d-1)))^d
  have h : Q.natDegree ≤ d-2 ∧ H Q ≤ 2 * W d P ^ d := cancel_two hd hp
  have he : Q.eval m = scale d P.leadingCoeff * P.eval m -
      center d P.leadingCoeff (P.coeff (d-1)) m ^ d := by simp [Q,center]
  rw [← he]
  exact (eval_bound _ _).trans (Nat.mul_le_mul
    (Nat.mul_le_mul (by omega) h.2) (Nat.pow_le_pow_right (arg_pos m) h.1))

end FactorialHeights.Near
