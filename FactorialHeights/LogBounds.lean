module

public import FactorialHeights.PowerFree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # Finite, uniform bounds for the power-free part of a factorial

The elementary bounds below avoid any asymptotic assumption on a variable degree.
All logarithms are natural. -/

noncomputable section
namespace FactorialHeights
open Finset

def ℓ (n : ℕ) : ℝ := Real.log n
def L (n : ℕ) := ℓ n.factorial
def K (n s : ℕ) := ℓ (κ s n.factorial)

@[simp] theorem ℓ_one : ℓ 1 = 0 := by simp [ℓ]
@[simp] theorem ℓ_zero : ℓ 0 = 0 := by simp [ℓ]

theorem ℓ_nonneg (n : ℕ) : 0 ≤ ℓ n := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  exact Real.log_nonneg (Nat.one_le_cast.mpr hn)

theorem ℓ_mono {a b : ℕ} (h : a ≤ b) : ℓ a ≤ ℓ b := by
  obtain rfl | ha := Nat.eq_zero_or_pos a
  · simpa using ℓ_nonneg b
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h)

theorem ℓ_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : ℓ (a*b) = ℓ a + ℓ b := by
  unfold ℓ
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

theorem ℓ_pow (a b : ℕ) : ℓ (a^b) = b * ℓ a := by
  unfold ℓ
  rw [Nat.cast_pow, Real.log_pow]

theorem ℓ_prod {ι : Type*} {S : Finset ι} {f : ι → ℕ} (hf : ∀ i ∈ S, 0 < f i) :
    ℓ (∏ i ∈ S, f i) = ∑ i ∈ S, ℓ (f i) := by
  unfold ℓ
  rw [Nat.cast_prod, Real.log_prod (fun i hi => (Nat.cast_pos.mpr (hf i hi)).ne')]

theorem K_add_core (n s : ℕ) :
    K n s + s * ℓ (core s n.factorial) = L n := by
  rw [K, ← ℓ_pow, ← ℓ_mul (κ_pos _ _) (pow_pos (core_pos _ _) _),
    κ_mul_core_pow s (Nat.factorial_ne_zero _), L]

theorem ℓ_gap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a : ℝ) * (ℓ b - ℓ a) ≤ b - (a : ℝ) := by
  unfold ℓ
  rw [← Real.log_div (by positivity) (by positivity)]
  have h := Real.log_le_sub_one_of_pos (show 0 < (b : ℝ) / a by positivity)
  have ha' : (0 : ℝ) < a := by positivity
  rw [mul_comm, ← le_div_iff₀ ha', sub_div, div_self ha'.ne']
  exact h

theorem factorial_log_bounds (n : ℕ) (hn : 0 < n) :
    n * ℓ n - n ≤ L n ∧ L n ≤ n * ℓ n - n + 1 + ℓ n := by
  induction n, hn using Nat.le_induction with
  | base => simp [L]
  | succ n hn ih =>
    have h : L (n+1) = ℓ (n+1) + L n := by
      rw [L, Nat.factorial_succ, ℓ_mul (by omega) (Nat.factorial_pos n), L]
    have h1 := ℓ_gap hn (Nat.succ_pos n)
    have h2 := ℓ_gap (Nat.succ_pos n) hn
    rw [h]
    push_cast at h1 h2 ⊢
    constructor <;> linarith

theorem factorial_ratio_bounds {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n) :
    |L n - s * L (n / s) - n * ℓ s| ≤ 4 * s * (1 + ℓ n) := by
  let q := n / s
  have hn := hs.trans_le hsn
  have hq : 0 < q := Nat.div_pos hsn hs
  have h₁ : s * q ≤ n := Nat.mul_div_le n s
  have h₂ : n < s * (q+1) := Nat.lt_mul_div_succ n hs
  have h₃ : (s:ℝ) * q ≤ n := by exact_mod_cast h₁
  have h₄ : (n:ℝ) < s * ((q:ℝ)+1) := by exact_mod_cast h₂
  have h₅ := ℓ_mono h₁
  have h₆ := ℓ_gap (Nat.mul_pos hs hq) hn
  rw [ℓ_mul hs hq] at h₅ h₆
  push_cast at h₆
  have h₇ := ℓ_mono (Nat.div_le_self n s)
  change ℓ q ≤ ℓ n at h₇
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h₈ : (n:ℝ) ≤ 2 * (s * (q:ℝ)) := by nlinarith
  obtain ⟨hl,hu⟩ := factorial_log_bounds n hn
  obtain ⟨hl',hu'⟩ := factorial_log_bounds q hq
  change |L n - s * L q - n * ℓ s| ≤ _
  rw [abs_le]
  have h₉ := mul_le_mul_of_nonneg_right h₈ (sub_nonneg.mpr h₅)
  have h₁₀ := mul_nonneg (sub_nonneg.mpr h₃) (ℓ_nonneg q)
  have h₁₁ := mul_le_mul_of_nonneg_right
    (show (n:ℝ) - s*q ≤ s by linarith) (ℓ_nonneg q)
  have h₁₂ := mul_le_mul_of_nonneg_left h₇ (show 0 ≤ (s:ℝ) by positivity)
  have h₁₃ := mul_le_mul_of_nonneg_right hs' (ℓ_nonneg n)
  constructor
  · linarith [mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr h₅),
      mul_le_mul_of_nonneg_left hu' (show (0:ℝ) ≤ s by positivity), ℓ_nonneg n]
  · linarith [mul_le_mul_of_nonneg_left hl' (show (0:ℝ) ≤ s by positivity), ℓ_nonneg n]

/-- Estimate for log κ with an explicit error involving the integer square root of n. -/
theorem K_bounds {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n) :
    |K n s - n * ℓ s| ≤ 4 * s * (1 + ℓ n) + s * (n.sqrt : ℝ) * ℓ n := by
  have h := abs_le.mp (factorial_ratio_bounds hs hsn)
  have lo : L (n / s) ≤ ℓ (core s n.factorial) :=
    ℓ_mono (Nat.le_of_dvd (core_pos _ _) (factorial_div_dvd_core n hs))
  have hi := ℓ_mono (core_factorial_le (hs.trans_le hsn) hs)
  rw [ℓ_mul (Nat.factorial_pos _) (pow_pos (hs.trans_le hsn) _), ℓ_pow] at hi
  change ℓ _ ≤ L (n / s) + _ at hi
  have hs' : (0:ℝ) ≤ s := by positivity
  rw [abs_le]
  constructor
  · linarith [K_add_core n s, mul_le_mul_of_nonneg_left hi hs']
  · linarith [K_add_core n s, mul_le_mul_of_nonneg_left lo hs',
      mul_nonneg (show (0:ℝ) ≤ s * (n.sqrt:ℝ) by positivity) (ℓ_nonneg n)]

end FactorialHeights
