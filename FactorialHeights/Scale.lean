module

public import FactorialHeights.Budget
public import FactorialHeights.Balance
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Growth regime and uniform estimates

We assume that 2 ≤ d ≤ (log n)^(1+o(1)) for all sufficiently large n.
The logarithmic cost estimate is uniform in the defect. -/

noncomputable section
namespace FactorialHeights
open Filter Real

def A (n d : ℕ) := n * ℓ d
def B (n d : ℕ) := L n / d
def lam (n d : ℕ) := A n d / B n d
def V (n d r : ℕ) := max (r * B n d) (A n d - r * B n d)

structure Growth (d : ℕ → ℕ) : Prop where
  degree : ∀ᶠ n in atTop, 2 ≤ d n
  rate : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ℓ (d n) ≤ (1+ε) * log (ℓ n)

theorem ℓ_two : 1/2 ≤ ℓ 2 := by
  have h := ℓ_gap (by decide : 0 < 2) (by decide : 0 < 1)
  rw [ℓ_one] at h
  push_cast at h
  linarith

theorem ℓ_le (n : ℕ) : ℓ n ≤ n := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  unfold ℓ
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < n by positivity)]

theorem tendsto_ℓ : Tendsto ℓ atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem dB (n : ℕ) {d : ℕ} (hd : 0 < d) : (d:ℝ) * B n d = L n :=
  mul_div_cancel₀ _ (by positivity)

theorem A_half (n : ℕ) {d : ℕ} (hd : 2 ≤ d) : (n:ℝ)/2 ≤ A n d := by
  unfold A
  linarith [mul_le_mul_of_nonneg_left (ℓ_two.trans (ℓ_mono hd)) (Nat.cast_nonneg (α := ℝ) n)]

theorem Growth.square {d : ℕ → ℕ} (h : Growth d) :
    ∀ᶠ n in atTop, (d n:ℝ) ≤ (ℓ n)^2 := by
  filter_upwards [h.degree, h.rate 1 one_pos, tendsto_ℓ.eventually_gt_atTop 0] with n hd hr hn
  have hd' : (0:ℝ) < d n := by exact_mod_cast (show 0 < d n by omega)
  rw [← log_le_log_iff hd' (by positivity), log_pow]
  norm_num
  unfold ℓ at hr ⊢
  linarith

/-- All the explicit errors from removing a power are negligible even on
the smaller scale n. -/
theorem Growth.tiny {d : ℕ → ℕ} (h : Growth d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (d n:ℝ) * (1 + ℓ n) * (1 + (n.sqrt:ℝ)) ≤ ε * n := by
  have hp := (isLittleO_log_rpow_rpow_atTop 3 (show (0:ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < ε / 4 by positivity)
  filter_upwards [h.square, tendsto_ℓ.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hp]
    with n hd hl hn ht
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl' : 0 ≤ ℓ n := by linarith
  have hpow : ℓ n ^ 3 ≤ ε / 4 * √(n:ℝ) := by
    change ‖log (n:ℝ) ^ (3:ℝ)‖ ≤ _ * ‖(n:ℝ) ^ ((1:ℝ)/2)‖ at ht
    unfold ℓ at hl'
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity : 0 ≤ √(n:ℝ)),
      show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg hl' 3)] at ht
    exact ht
  have hs : (n.sqrt:ℝ) ≤ √(n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le n
  calc
    _ ≤ (ℓ n)^2 * (2 * ℓ n) * (2 * √(n:ℝ)) := by
      have hh := Real.one_le_sqrt.mpr hn'
      gcongr <;> linarith
    _ = 4 * (ℓ n)^3 * √(n:ℝ) := by ring
    _ ≤ 4 * (ε/4 * √(n:ℝ)) * √(n:ℝ) := by gcongr
    _ = _ := by rw [mul_assoc, mul_assoc, Real.mul_self_sqrt (by positivity)]; ring

theorem Growth.a_small {d : ℕ → ℕ} (h : Growth d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, A n (d n) ≤ ε * L n := by
  have hp := Real.isLittleO_log_id_atTop.bound (show 0 < ε/4 by positivity)
  filter_upwards [h.rate 1 one_pos, tendsto_ℓ.eventually_ge_atTop 2, tendsto_ℓ.eventually hp,
    eventually_ge_atTop (1:ℕ)] with n hr hn ht hpos
  have hl : 0 ≤ log (ℓ n) := log_nonneg (by linarith)
  simp only [id_eq, norm_of_nonneg hl, norm_of_nonneg (ℓ_nonneg n)] at ht
  have he : ℓ (d n) ≤ ε * (ℓ n - 1) := by nlinarith
  unfold A
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left (factorial_log_bounds n hpos).1 hε.le]

theorem Growth.degree_le {d : ℕ → ℕ} (h : Growth d) :
    ∀ᶠ n in atTop, d n ≤ n := by
  filter_upwards [h.tiny one_pos] with n ht
  have h₁ := ℓ_nonneg n
  have h₂ : (d n:ℝ) ≤ d n * (1+ℓ n) * (1+(n.sqrt:ℝ)) := by
    exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 1+ℓ n)).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  rw [one_mul] at ht
  exact_mod_cast h₂.trans ht

theorem eventually_n_le_L : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ L n ∧ n * ℓ n ≤ 2 * L n := by
  filter_upwards [tendsto_ℓ.eventually_ge_atTop 2, eventually_ge_atTop (1:ℕ)] with n h hn
  have := (factorial_log_bounds n hn).1
  constructor <;> nlinarith


theorem Growth.tiny' {d : ℕ → ℕ} (h : Growth d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (d n:ℝ) * (1 + ℓ n) ≤ ε * n := by
  filter_upwards [h.tiny hε] with n ht
  have := ℓ_nonneg n
  exact (le_mul_of_one_le_right (by positivity) (by simp : (1:ℝ) ≤ 1 + (n.sqrt:ℝ))).trans ht

theorem Growth.log_small {d : ℕ → ℕ} (h : Growth d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 + ℓ n ≤ ε * B n (d n) := by
  filter_upwards [h.tiny' hε, h.degree, eventually_n_le_L] with n ht hd hL
  have hd' : 0 < d n := by omega
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hd')
  rw [mul_left_comm _ ε, dB _ hd']
  exact ht.trans (mul_le_mul_of_nonneg_left hL.1 hε.le)

theorem Growth.B_top {d : ℕ → ℕ} (h : Growth d) :
    Tendsto (fun n => B n (d n)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_ℓ
  filter_upwards [h.log_small one_pos] with n ht
  simpa only [one_mul] using (le_add_of_nonneg_left zero_le_one).trans ht

theorem Growth.K_error {d : ℕ → ℕ} (h : Growth d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s, 0 < s → s ≤ d n →
      |K n s - n * ℓ s| ≤ ε * A n (d n) := by
  filter_upwards [h.tiny (show 0 < ε / 8 by positivity), h.degree, h.degree_le]
    with n ht hd hdn
  intro s hs hsd
  have h₀ := ℓ_nonneg n
  refine (K_bounds hs (hsd.trans hdn)).trans ?_
  calc
    _ ≤ 4 * (d n:ℝ) * (1+ℓ n) + (d n:ℝ) * n.sqrt * ℓ n := by gcongr
    _ ≤ 4 * ((d n:ℝ) * (1+ℓ n) * (1+(n.sqrt:ℝ))) := by
      linarith [show 0 ≤ (d n:ℝ) * n.sqrt * ℓ n by positivity,
        show 0 ≤ (d n:ℝ) * n.sqrt by positivity]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (A_half n hd) hε.le]

/-- An upper bound for log(4r), uniform over positive r. -/
theorem Growth.log_r {d : ℕ → ℕ} (h : Growth d) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    ∀ᶠ n in atTop, ∀ r : ℕ, 0 < r →
      ℓ r + ℓ 4 ≤ ε * ℓ (d n) + (ε / 4 * ℓ n * r) / d n := by
  have htt : Tendsto (fun n : ℕ => log (ℓ n)) atTop atTop := tendsto_log_atTop.comp tendsto_ℓ
  filter_upwards [h.rate (ε / 2) (by positivity), h.degree, tendsto_ℓ.eventually_gt_atTop 1,
    htt.eventually_ge_atTop ((ℓ 4 - log (ε / 4)) / (ε / 2))] with n hrate hd hn hg
  have ht := (div_le_iff₀ (by positivity : 0 < ε / 2)).mp hg
  have hr' := mul_le_mul_of_nonneg_left hrate (sub_nonneg.mpr he)
  have hl := log_nonneg hn.le
  have hsmall : ℓ 4 + ℓ (d n) - log (ε / 4) - log (ℓ n) ≤ ε * ℓ (d n) := by
    linarith [mul_nonneg (sq_nonneg ε) hl]
  intro r hr
  have hdn : (0:ℝ) < d n := Nat.cast_pos.mpr (by omega)
  have hln : 0 < ℓ n := by linarith
  have ht' := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (ε / 4 * ℓ n * (r:ℝ)) / d n)
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at ht'
  change ℓ r + ℓ 4 ≤ _
  change log (ε / 4) + log (ℓ n) + ℓ r - ℓ (d n) ≤ _ at ht'
  linarith

theorem Growth.rho_small {d : ℕ → ℕ} (h : Growth d) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    ∀ᶠ n in atTop, ∀ r, ρ n r ≤ ε * (A n (d n) + r * B n (d n)) := by
  filter_upwards [h.log_r hε he, h.degree, h.log_small (show 0 < ε / 8 by positivity),
    eventually_n_le_L] with n hr hd ht hL
  intro r
  have hd' : 0 < d n := by omega
  obtain rfl | hpos := Nat.eq_zero_or_pos r
  · have := ℓ_nonneg (d n)
    simp only [ρ, ite_true, Nat.cast_zero, zero_mul, add_zero, A]
    positivity
  have hm := mul_le_mul_of_nonneg_left (hr r hpos) (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_add, mul_add, ← mul_div_assoc] at hm
  have h₁ : (n:ℝ) * (ε/4 * ℓ n * r) / d n ≤ ε/2 * r * B n (d n) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < d n), mul_assoc _ (B n _) _, mul_comm (B n _), dB _ hd']
    linarith [mul_le_mul_of_nonneg_left hL.2 (by positivity : 0 ≤ ε * (r:ℝ))]
  rw [ρ, ite_eq_right hpos.ne', A]
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) r)]


/-- A common set of finite estimates for a chosen tolerance ε. -/
structure Regular (n d : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/1000
  degree : 2 ≤ d
  le : d ≤ n
  Ap : 0 < A n d
  Bp : 0 < B n d
  smallA : A n d ≤ ε * L n
  smallN : (n:ℝ) ≤ ε * L n
  smallLog : 1 + ℓ n ≤ ε * B n d
  corr : ℓ (d+1) ≤ ε * A n d
  k : ∀ s, 0 < s → s ≤ d → |K n s - n * ℓ s| ≤ ε * A n d
  rho : ∀ r, ρ n r ≤ ε * (A n d + r * B n d)

theorem Growth.regular {d : ℕ → ℕ} (h : Growth d) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/1000) :
    ∀ᶠ n in atTop, Regular n (d n) ε := by
  filter_upwards [h.degree, h.degree_le, h.a_small (half_pos hε), h.log_small hε,
    h.tiny' (show 0 < ε/4 by positivity), h.B_top.eventually_gt_atTop 0,
    h.K_error hε, h.rho_small hε (by linarith)] with n hd hdn ha hl ht hb hk hr
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have han := A_half n hd
  refine ⟨hε, he, hd, hdn, by linarith, hb, by linarith, by linarith, hl, ?_, hk, hr⟩
  have hd' : (2:ℝ) ≤ d n := by exact_mod_cast hd
  have htt := ℓ_le (d n + 1)
  push_cast at htt
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (d n)) (ℓ_nonneg n),
    mul_le_mul_of_nonneg_left han hε.le]

namespace Regular
variable {n d : ℕ} {ε : ℝ} (h : Regular n d ε)
include h

theorem dp : 0 < d := by have := h.degree; omega
theorem np : 0 < n := h.dp.trans_le h.le
theorem lpos : 0 < L n := by
  rw [← dB n h.dp]
  exact mul_pos (Nat.cast_pos.mpr h.dp) h.Bp
theorem A_le_L : A n d ≤ L n :=
  h.smallA.trans (mul_le_of_le_one_left h.lpos.le (by linarith [h.small]))

theorem K_upper {s : ℕ} (hs : 0 < s) (hsd : s ≤ d) :
    K n s ≤ (1+ε) * A n d := by
  have h₁ : n * ℓ s ≤ A n d :=
    mul_le_mul_of_nonneg_left (ℓ_mono hsd) (Nat.cast_nonneg n)
  linarith [(abs_le.mp (h.k s hs hsd)).2]

theorem K_lower {r : ℕ} (hr : 2*r ≤ d) :
    A n d - ε * A n d - 2*ε*r*B n d ≤ K n (d-r) := by
  have hd := h.degree
  have hs : 0 < d-r := by omega
  have hg := ℓ_gap hs h.dp
  rw [Nat.cast_sub (by omega : r ≤ d)] at hg
  have hl := sub_nonneg.mpr (ℓ_mono (Nat.sub_le d r))
  have hr' : 2*(r:ℝ) ≤ d := by exact_mod_cast hr
  have hgap : (d:ℝ) * (ℓ d - ℓ (d-r)) ≤ 2*r := by
    linarith [mul_le_mul_of_nonneg_right hr' hl]
  have haux : n * (ℓ d - ℓ (d-r)) ≤ 2*ε*r*B n d := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr h.dp)
    have h₁ := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_right h.smallN (Nat.cast_nonneg (α := ℝ) r)
    rw [← dB n h.dp] at h₂
    linarith
  have ha := (abs_le.mp (h.k (d-r) hs (Nat.sub_le d r))).1
  unfold A at *
  linarith

end Regular

end FactorialHeights
