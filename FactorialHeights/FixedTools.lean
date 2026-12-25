module
public import Mathlib.Data.Nat.Prime.Factorial

public import FactorialHeights.Weights
public import FactorialHeights.Belyi

@[expose] public section

/-! # Evaluation and prime support estimates for fixed polynomials -/

noncomputable section
namespace FactorialHeights
open Polynomial Finset OAI.NumberTheory.ABC

/-- The leading term dominates when the absolute value of the argument exceeds twice the coefficient height. -/
theorem leading_dominates {P : ℤ[X]} (hp : P ≠ 0) {m : ℤ} (hm : 2*H P < m.natAbs) :
    arg m ^ P.natDegree < 2 * (P.eval m).natAbs := by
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
  change m.natAbs ^ d < _
  omega

theorem leading_log {P : ℤ[X]} (hp : P ≠ 0) {m : ℤ} (hm : 2*H P < m.natAbs) :
    P.eval m ≠ 0 ∧ P.natDegree * ℓ (arg m) ≤ ℓ 2 + ℓ (P.eval m).natAbs := by
  have ht := leading_dominates hp hm
  have hn : 0 < (P.eval m).natAbs := by omega
  have hl := ℓ_mono ht.le
  rw [ℓ_pow, ℓ_mul (by decide) hn] at hl
  exact ⟨Int.natAbs_pos.mp hn,hl⟩

theorem eval_log {P : ℤ[X]} (hp : P ≠ 0) (m : ℤ) :
    ℓ (P.eval m).natAbs ≤ μ P + P.natDegree * ℓ (arg m) := by
  have h := ℓ_mono (eval_bound P m)
  rw [ℓ_mul (Nat.mul_pos (Nat.succ_pos _) (H_pos hp)) (pow_pos (arg_pos _) _),
    ℓ_mul (Nat.succ_pos _) (H_pos hp), ℓ_pow] at h
  exact h

theorem R_pow_le (x k : ℕ) : R (x^k) ≤ R x := by
  by_cases hk : k = 0
  · rw [hk,pow_zero]
    have := R_le (Nat.one_pos)
    exact this.trans (by rw [ℓ_one]; exact ℓ_nonneg _)
  · rw [R, radical, Nat.primeFactors_pow _ hk]; exact le_rfl

theorem R_factorial (n : ℕ) : R n.factorial ≤ n * ℓ 4 := by
  rw [← ℓ_pow]
  apply ℓ_mono
  apply le_trans _ (primorial_le_four_pow n)
  apply Nat.le_of_dvd (primorial_pos _)
  apply rad_primorial
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)

theorem joint_R {x y : ℤ} (hx : x ≠ 0) (hxy : x ≠ y) :
    R x.natAbs + R y.natAbs ≤ ℓ (x-y).natAbs + R (x*y).natAbs := by
  have hd : Nat.gcd x.natAbs y.natAbs ∣ (x-y).natAbs := by
    rw [← Int.natCast_dvd]
    exact dvd_sub (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
      (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
  have hg := Nat.gcd_pos_of_pos_left y.natAbs (Int.natAbs_pos.mpr hx)
  have he : radical (x.natAbs.gcd y.natAbs) * radical (x.natAbs * y.natAbs) =
      radical x.natAbs * radical y.natAbs :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul _ _ _
  have ht := congrArg ℓ he
  rw [ℓ_mul (rad_pos _) (rad_pos _), ℓ_mul (rad_pos _) (rad_pos _)] at ht
  rw [Int.natAbs_mul]
  change R (x.natAbs.gcd y.natAbs) + R (x.natAbs*y.natAbs) = R x.natAbs + R y.natAbs at ht
  rw [← ht]
  exact add_le_add_left ((R_le hg).trans
    (ℓ_mono (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)) hd))) _

theorem model_R {P A Q : ℤ[X]} {m b c : ℤ} {k n : ℕ}
    (hd : A * (A - C b) ∣ C c * (P * Q)^k)
    (hc : c ≠ 0) (hq : Q.eval m ≠ 0) (he : P.eval m = n.factorial) :
    R (A.eval m * (A.eval m - b)).natAbs ≤ ℓ c.natAbs + (n * ℓ 4 + ℓ (Q.eval m).natAbs) := by
  have hv := _root_.map_dvd (evalRingHom m) hd
  simp only [coe_evalRingHom,eval_mul,eval_sub,eval_C,eval_pow,he] at hv
  have hnat : (A.eval m * (A.eval m - b)).natAbs ∣
      c.natAbs * (n.factorial * (Q.eval m).natAbs)^k := by
    obtain ⟨w,hw⟩ := hv
    have hw' := congrArg Int.natAbs hw
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hw'
    rw [Int.natAbs_mul]
    exact ⟨w.natAbs,hw'⟩
  have hc' := Int.natAbs_pos.mpr hc
  have hq' := Int.natAbs_pos.mpr hq
  have ht := Nat.factorial_pos n
  have hpow := pow_pos (Nat.mul_pos ht hq') k
  apply (R_dvd hnat (Nat.mul_pos hc' hpow)).trans
  apply (R_mul hc' hpow).trans
  exact add_le_add (R_le hc') ((R_pow_le _ _).trans
    ((R_mul ht hq').trans (add_le_add (R_factorial n) (R_le hq'))))

end FactorialHeights
