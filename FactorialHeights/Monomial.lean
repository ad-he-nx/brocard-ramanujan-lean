module

public import FactorialHeights.Weights

@[expose] public section

/-! # Exact monomial rigidity, including parity -/

noncomputable section
namespace FactorialHeights
open Polynomial Finset

def mono (n d : ℕ) := C (κ d n.factorial : ℤ) * X ^ d

def Standard (n d : ℕ) (P : ℤ[X]) : Prop :=
  P = mono n d ∨ (Odd d ∧ P = -mono n d)

theorem mono_split (n d : ℕ) : Split (mono n d) := by
  rw [Split, mono, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  exact Splits.C_mul_X_pow _ _

theorem mono_eval (n d : ℕ) :
    (mono n d).eval (core d n.factorial : ℤ) = n.factorial := by
  rw [mono, eval_mul, eval_C, eval_pow, eval_X]
  exact_mod_cast κ_mul_core_pow d (Nat.factorial_ne_zero n)

theorem mono_rep (n d : ℕ) : Represents n d (mono n d) :=
  ⟨natDegree_C_mul_X_pow _ _ (by exact_mod_cast (κ_pos _ _).ne'), _, mono_eval n d⟩

theorem mono_H (n d : ℕ) : H (mono n d) = κ d n.factorial := by
  rw [mono, H_monomial, Int.natAbs_natCast]

theorem mono_mult (n d : ℕ) : mult (mono n d) 0 = d := by
  have hc : (C (((κ d n.factorial : ℤ) : ℂ)) : ℂ[X]) ≠ 0 :=
    C_ne_zero.mpr (by exact_mod_cast (κ_pos _ _).ne')
  rw [mult, mono, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  simpa only [map_zero, sub_zero, rootMultiplicity_C, zero_add, Int.coe_castRingHom] using
    (rootMultiplicity_mul_X_sub_C_pow (a := (0:ℂ)) (n := d) hc)

theorem standard_spec {P : ℤ[X]} {n d : ℕ} (h : Standard n d P) :
    Split P ∧ Represents n d P ∧ H P = κ d n.factorial := by
  rcases h with rfl | ⟨ho,rfl⟩
  · exact ⟨mono_split _ _, mono_rep _ _, mono_H _ _⟩
  have he : -mono n d = C (-(κ d n.factorial : ℤ)) * X ^ d := by
    rw [mono, map_neg, neg_mul]
  rw [he]
  refine ⟨?_, ⟨?_, -(core d n.factorial : ℤ), ?_⟩, ?_⟩
  · rw [Split, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
    exact Splits.C_mul_X_pow _ _
  · exact natDegree_C_mul_X_pow _ _ (neg_ne_zero.mpr (by exact_mod_cast (κ_pos _ _).ne'))
  · rw [eval_mul, eval_C, eval_pow, eval_X, ho.neg_pow, neg_mul_neg]
    exact_mod_cast κ_mul_core_pow d (Nat.factorial_ne_zero n)
  · rw [H_monomial, Int.natAbs_neg, Int.natAbs_natCast]

theorem lin_lead (x : ℚ) : (lin x).poly.leadingCoeff = x.den := by
  rw [Line.poly, leadingCoeff_add_of_degree_lt', leadingCoeff_C_mul_X]
  · rfl
  · exact degree_C_le.trans_lt (by rw [degree_C_mul_X (lin x).ha]; exact zero_lt_one)

theorem pure_rigidity {P : ℤ[X]} {n d : ℕ} {m c : ℤ} {x : ℚ} (hd : 2 ≤ d)
    (he : P.eval m = n.factorial) (hP : P = C c * (lin x).poly ^ d)
    (hb : H P ≤ κ d n.factorial) : Standard n d P := by
  have hu : (valAt m x)^d * c.natAbs = n.factorial := by
    rw [hP, eval_mul, eval_C, eval_pow, Line.eval_poly] at he
    rw [valAt, mul_comm, ← Int.natAbs_pow, ← Int.natAbs_mul, he, Int.natAbs_natCast]
  have hc : 0 < c.natAbs := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, mul_zero] at hu
    exact Nat.factorial_ne_zero n hu.symm)
  have hlo := Nat.le_of_dvd hc (κ_dvd_complement (Nat.factorial_ne_zero n) hu)
  have hl : c.natAbs * x.den^d ≤ H P := by
    have h : P.leadingCoeff.natAbs ≤ H P := coeff_le P P.natDegree
    rw [hP, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, lin_lead, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_natCast] at h
    exact hP.symm ▸ h
  have hd1 : x.den = 1 := by
    have hdn := Nat.le_of_mul_le_mul_left (show c.natAbs * x.den^d ≤ c.natAbs * 1 by
      rw [mul_one]; exact hl.trans (hb.trans hlo)) hc
    exact Nat.le_antisymm ((Nat.le_self_pow (by omega : d ≠ 0) _).trans hdn) x.den_pos
  rw [hd1, one_pow, mul_one] at hl
  have hce : c.natAbs = κ d n.factorial := le_antisymm (hl.trans hb) hlo
  have hp' : P = C c * (X + C (-x.num)) ^ d := by
    rw [hP, Line.poly, lin]
    simp only [hd1, Nat.cast_one, map_one, one_mul]
  have hco := coeff_le P (d-1)
  nth_rw 1 [hp'] at hco
  rw [coeff_C_mul, coeff_X_add_C_pow, show d-(d-1) = 1 by omega, pow_one,
    Nat.choose_symm (show 1 ≤ d by omega), Nat.choose_one_right, Int.natAbs_mul,
    Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at hco
  have hz : x.num = 0 := by
    have hsmall := Nat.le_of_mul_le_mul_left
      (show c.natAbs * (x.num.natAbs * d) ≤ c.natAbs * 1 by
        rw [mul_one]; exact hco.trans (hb.trans hlo)) hc
    by_contra hn
    have := Nat.le_mul_of_pos_left d (Int.natAbs_pos.mpr hn)
    omega
  rw [hz, neg_zero, map_zero, add_zero] at hp'
  rcases Int.natAbs_eq_iff.mp hce with hc' | hc'
  · exact Or.inl (by rw [hp',hc',mono])
  refine Or.inr ⟨Nat.not_even_iff_odd.mp ?_, by rw [hp',hc',map_neg,neg_mul,mono]⟩
  intro hev
  rw [hp',eval_mul,eval_C,eval_pow,eval_X,hc'] at he
  have hnon := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg (α := ℤ) (κ d n.factorial))) (hev.pow_nonneg m)
  exact (not_le_of_gt (show (0:ℤ) < n.factorial by positivity)) (he ▸ hnon)

end FactorialHeights
