module

public import FactorialHeights.Scale

@[expose] public section

/-! # The two competing costs and the uniform error

Write V = max(r B, A − r B). All statements are finite inequalities. In
particular, no division by a quantity tending to zero is needed at λ = 0. -/

noncomputable section
namespace FactorialHeights
open Filter

variable {n d r : ℕ} {ε : ℝ}

theorem V₁ (n d r : ℕ) : r * B n d ≤ V n d r := le_max_left _ _
theorem V₂ (n d r : ℕ) : A n d - r * B n d ≤ V n d r := le_max_right _ _
theorem A_le_V (n d r : ℕ) : A n d ≤ 2 * V n d r := by
  linarith [V₁ n d r, V₂ n d r]

namespace Regular
variable (h : Regular n d ε)
include h

theorem Vpos (r : ℕ) : 0 < V n d r := by linarith [h.Ap, A_le_V n d r]

theorem Vsmall (hr : (r:ℝ) ≤ ε * d) : V n d r ≤ ε * L n := by
  rw [V, max_le_iff]
  constructor
  · rw [← dB n h.dp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr h.Bp.le
  · exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) h.Bp.le)).trans h.smallA

theorem lt_of_small (hr : (r:ℝ) ≤ ε * d) : r < d := by
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr h.dp
  exact_mod_cast hr.trans_lt (mul_lt_of_lt_one_left hd (by linarith [h.small]))

theorem log_core (hr : (r:ℝ) ≤ ε * d) :
    (1-2*ε)*B n d ≤ ℓ (core (d-r) n.factorial) ∧
    ℓ (core (d-r) n.factorial) ≤ (1+2*ε)*B n d := by
  have hrd := h.lt_of_small hr
  have hc := K_add_core n (d-r)
  rw [Nat.cast_sub hrd.le] at hc
  have hk := h.K_upper (Nat.sub_pos_of_lt hrd) (Nat.sub_le _ _)
  have hk' : 0 ≤ K n (d-r) := ℓ_nonneg _
  have he := h.pos
  have hs := h.small
  have hl := h.lpos
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr h.dp
  have ha := mul_le_of_le_one_left h.Ap.le (by linarith : ε ≤ 1)
  have hL := dB n h.dp
  constructor
  · apply le_of_mul_le_mul_left _ hd
    rw [mul_left_comm _ (1-2*ε), hL]
    linarith [h.smallA, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (ℓ_nonneg (core (d-r) n.factorial))]
  · have hh : (1-ε) * d ≤ (d:ℝ)-r := by linarith
    have hh' := mul_le_mul_of_nonneg_right hh (ℓ_nonneg (core (d-r) n.factorial))
    apply le_of_mul_le_mul_left _ (show 0 < (1-ε) * (d:ℝ) from mul_pos (by linarith) hd)
    rw [mul_mul_mul_comm, hL]
    have hx : 1 ≤ (1-ε)*(1+2*ε) := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hx hl.le]

theorem upper (hr : (r:ℝ) ≤ ε * d) : U n d r ≤ (1+8*ε) * V n d r := by
  obtain ⟨hl,hu⟩ := h.log_core hr
  have hk := h.K_upper (Nat.sub_pos_of_lt (h.lt_of_small hr)) (Nat.sub_le _ _)
  have he := h.pos
  have hr' := Nat.cast_nonneg (α := ℝ) r
  have hrB := mul_le_mul_of_nonneg_left (V₁ n d r) he.le
  have ha := mul_le_mul_of_nonneg_left (A_le_V n d r) he.le
  have hn := mul_le_mul_of_nonneg_left h.smallLog hr'
  have h₃ : ℓ 3 ≤ 3 := by simpa using ℓ_le 3
  have ht := mul_le_mul_of_nonneg_left h₃ hr'
  have hn' := mul_nonneg hr' (ℓ_nonneg n)
  have hv := mul_pos he (h.Vpos r)
  unfold U
  dsimp only
  rw [← le_sub_iff_add_le', max_le_iff]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu hr', V₁ n d r]
  · linarith [mul_le_mul_of_nonneg_left hl hr', V₂ n d r]

theorem small_of_upper {P : Polynomial ℤ} (hd : P.natDegree = d)
    (hr : (r:ℝ) ≤ ε * d) (hu : ℓ (H P) ≤ U n d r) :
    μ P ≤ 5 * ε * L n := by
  have h₁ := h.Vsmall hr
  have h₂ : ε * V n d r ≤ (1/1000) * V n d r :=
    mul_le_mul_of_nonneg_right h.small (h.Vpos r).le
  have h₃ := mul_le_mul_of_nonneg_left h.A_le_L h.pos.le
  rw [μ,hd]
  linarith [h.corr, h.upper hr, h.Vpos r]

end Regular

namespace Budget
variable {P : Polynomial ℤ} {m : ℤ} {z : ℚ} (b : Budget n d P m z r)
    (h : Regular n d ε) (hm : μ P ≤ 5 * ε * L n)
include b h hm

theorem large_argument : (1-5*ε)*B n d ≤ ℓ (arg m) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr h.dp)
  rw [mul_left_comm _ (1-5*ε), dB n h.dp]
  linarith [b.eval_lower]

theorem cheap : cost m z ≤ 7 * ε * B n d := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr h.dp)
  have hρ := h.rho d
  rw [dB n h.dp] at hρ
  rw [mul_left_comm _ (7*ε), dB n h.dp]
  linarith [b.average, mul_le_mul_of_nonneg_left h.A_le_L h.pos.le]

variable {C : ℝ} (hp : PairBound ε C) (hC : C ≤ ε * B n d)
include hp hC

theorem cost_bound :
    r * B n d ≤ (1+ε) * μ P + 2*ε*A n d + 23*ε*r*B n d := by
  have he := h.pos
  have hr := Nat.cast_nonneg (α := ℝ) r
  have h₁ := b.pair he hp
  have h₂ : C + (1+ε)*cost m z ≤ 15*ε*B n d := by
    have hx := mul_le_of_le_one_left (Line.cost_nonneg m (lin z)) (show ε ≤ 1 by linarith [h.small])
    change ε * cost m z ≤ cost m z at hx
    linarith [b.cheap h hm]
  have h₃ := mul_le_of_le_one_left (rho_nonneg n r) (show ε ≤ 1 by linarith [h.small])
  linarith [h.rho r, mul_le_mul_of_nonneg_left h₂ hr,
    mul_le_mul_of_nonneg_left (b.large_argument h hm) hr, mul_nonneg h.pos.le (mul_nonneg hr h.Bp.le)]

end Budget

/-- All arithmetic information needed for the two lower bounds, at fixed loss ε.
The same structure is used for split and discriminant-controlled representations. -/
structure Projection (n d : ℕ) (P : Polynomial ℤ) (m : ℤ) (z : ℚ) (r : ℕ) (ε : ℝ) : Prop where
  lt : r < d
  copies_eq : mult P z = d - r
  others : ∀ w : ℂ, w ≠ (z:ℂ) → mult P w ≤ r
  eval_upper : ((d-r : ℕ):ℝ) * ℓ (arg m) ≤ L n + μ P + d * ℓ 2
  power : K n (d-r) ≤ μ P + r * (ℓ 2 + ℓ (arg m))
  rigid : r = 0 → H P ≤ κ d n.factorial → Standard n d P
  cost_bound : r * B n d ≤ (1+ε) * μ P + 2*ε*A n d + 23*ε*r*B n d

namespace Projection
variable {P : Polynomial ℤ} {m : ℤ} {z : ℚ} (b : Projection n d P m z r ε)
    (h : Regular n d ε) (hm : μ P ≤ 5 * ε * L n)
include b h hm

theorem defect_small : (r:ℝ) ≤ 20*ε*d := by
  have h₁ := b.cost_bound
  have h₂ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+ε by linarith [h.pos])
  have h₃ := mul_le_mul_of_nonneg_right h.small (mul_nonneg h.pos.le h.lpos.le)
  have h₄ := mul_le_mul_of_nonneg_right h.small
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) h.Bp.le)
  apply le_of_mul_le_mul_right _ h.Bp
  rw [mul_assoc (20*ε), dB n h.dp]
  linarith [mul_le_mul_of_nonneg_left h.A_le_L h.pos.le, mul_pos h.pos h.lpos]

theorem under_half : 2*r < d := by
  have hr := b.defect_small h hm
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr h.dp
  have hh : 2*(r:ℝ) < d := by linarith [mul_le_mul_of_nonneg_right h.small hd.le]
  exact_mod_cast hh

theorem upper_argument : ℓ (arg m) ≤ (1+35*ε)*B n d := by
  have he := h.pos
  have hs := h.small
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr h.dp
  have hr := b.defect_small h hm
  have ha := b.eval_upper
  rw [Nat.cast_sub b.lt.le] at ha
  have h₂ : ℓ 2 ≤ 2 * ε * B n d := by
    linarith [ℓ_le 2, h.smallLog, ℓ_nonneg n, show ((2:ℕ):ℝ) = 2 by simp]
  have h₂' := mul_le_mul_of_nonneg_left h₂ hd.le
  rw [mul_left_comm _ (2*ε), dB n h.dp] at h₂'
  have hg := mul_le_mul_of_nonneg_right
    (show (1-20*ε) * d ≤ (d:ℝ) - r by linarith) (ℓ_nonneg (arg m))
  apply le_of_mul_le_mul_left _ (show 0 < (1-20*ε)*(d:ℝ) from mul_pos (by linarith) hd)
  rw [mul_mul_mul_comm, dB n h.dp]
  have hq : 1 + 7*ε ≤ (1-20*ε)*(1+35*ε) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hq h.lpos.le]

/-- Lower bound for the logarithmic height with an explicit constant. -/
theorem lower (hd : P.natDegree = d) : (1-60*ε) * V n d r ≤ ℓ (H P) := by
  have he := h.pos
  have hpv := h.Vpos r
  have hV := mul_pos he hpv
  have hA := mul_le_mul_of_nonneg_left (A_le_V n d r) he.le
  have hR := mul_le_mul_of_nonneg_left (V₁ n d r) he.le
  have hu : μ P ≤ ℓ (H P) + ε * A n d := by rw [μ,hd]; linarith [h.corr]
  suffices hh : V n d r ≤ μ P + 50*ε*V n d r by linarith
  by_cases ht : μ P ≤ V n d r
  · apply max_le
    · linarith [b.cost_bound, mul_le_mul_of_nonneg_left ht he.le]
    · have h₂ : ℓ 2 ≤ 2 * ε * B n d := by
        have hle : ℓ 2 ≤ 2 := by simpa using ℓ_le 2
        linarith [h.smallLog, ℓ_nonneg n]
      have h₃ := b.upper_argument h hm
      have h₄ := h.K_lower (b.under_half h hm).le
      linarith [b.power, mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (Nat.cast_nonneg (α := ℝ) r)]
  · linarith

end Projection

end FactorialHeights
