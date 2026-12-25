module

public import FactorialHeights.Radical

@[expose] public section

/-! # The rational pair estimate

The proof takes OpenAI's exact integer abc proposition as an argument. The
instantiation from its proof (with all imports) is isolated in OpenAI.lean.
No number-field abc hypothesis is used here. -/

noncomputable section
namespace FactorialHeights
open OAI.NumberTheory.ABC

/-- A logarithmic bound on the larger of two positive integers differing by D.
The third logarithm is untruncated, to absorb their gcd. -/
def DifferenceBound (ε C : ℝ) : Prop :=
  ∀ x y D : ℕ, 0 < x → 0 < y → 0 < D → x + D = y →
    ℓ y ≤ C + (1+ε) * (R x + R y + ℓ D)

/-- The version with a fixed multiplier is used for varying degrees. -/
theorem difference_at {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (h : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a+b=c → a.Coprime b →
      (c:ℝ) ≤ k * (radical (a*b*c):ℝ)^(1+ε)) :
    DifferenceBound ε (max 0 (Real.log k)) := by
  intro x y D hx hy hD he
  let g := x.gcd D
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have gx : g ∣ x := Nat.gcd_dvd_left _ _
  have gD : g ∣ D := Nat.gcd_dvd_right _ _
  have gy : g ∣ y := he ▸ dvd_add gx gD
  have hx' := Nat.div_pos (Nat.le_of_dvd hx gx) hg
  have hD' := Nat.div_pos (Nat.le_of_dvd hD gD) hg
  have hy' := Nat.div_pos (Nat.le_of_dvd hy gy) hg
  have hadd : x / g + D / g = y / g := by rw [← Nat.add_div_of_dvd_right gx, he]
  have hb := h _ _ _ hx' hD' hy' hadd (Nat.coprime_div_gcd_div_gcd hg)
  have hr : (0:ℝ) < radical (x/g * (D/g) * (y/g)) := Nat.cast_pos.mpr (rad_pos _)
  have hl := Real.log_le_log (Nat.cast_pos.mpr hy') hb
  rw [Real.log_mul hk.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr] at hl
  change ℓ (y/g) ≤ Real.log k + (1 + ε) * R _ at hl
  have hr' : R (x/g * (D/g) * (y/g)) ≤ R x + R y + ℓ (D/g) := by
    linarith [R_mul (Nat.mul_pos hx' hD') hy', R_mul hx' hD',
      R_dvd (Nat.div_dvd_of_dvd gx) hx, R_dvd (Nat.div_dvd_of_dvd gy) hy, R_le hD']
  have hlogD := ℓ_mul hD' hg
  have hlogY := ℓ_mul hy' hg
  rw [Nat.div_mul_cancel gD] at hlogD
  rw [Nat.div_mul_cancel gy] at hlogY
  linarith [le_max_right (0:ℝ) (Real.log k), mul_nonneg hε.le (ℓ_nonneg g),
    mul_le_mul_of_nonneg_left hr' (show 0 ≤ 1 + ε by linarith), congrArg (ε * ·) hlogD]

theorem difference_bound (abc : Conjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ DifferenceBound ε C := by
  obtain ⟨k,hk,h⟩ := abc ε hε
  exact ⟨_,le_max_left _ _,difference_at hε hk h⟩

theorem signed_bound {ε C : ℝ} (hε : 0 < ε) (hc : 0 ≤ C) (h : DifferenceBound ε C)
    {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hd : x ≠ y) :
    ℓ x.natAbs ≤ C + (1+ε) * (R x.natAbs + R y.natAbs + ℓ (x-y).natAbs) := by
  have hx' := Int.natAbs_pos.mpr hx
  have hy' := Int.natAbs_pos.mpr hy
  have hd' := Int.natAbs_pos.mpr (sub_ne_zero.mpr hd)
  rcases (show x.natAbs ≤ (x-y).natAbs ∨
      y.natAbs + (x-y).natAbs = x.natAbs ∨ x.natAbs + (x-y).natAbs = y.natAbs by omega) with
    h₁ | h₂ | h₃
  · have hR : 0 ≤ R x.natAbs + R y.natAbs := add_nonneg (ℓ_nonneg _) (ℓ_nonneg _)
    linarith [ℓ_mono h₁, mul_nonneg hε.le (add_nonneg hR (ℓ_nonneg (x-y).natAbs))]
  · rw [add_comm (R x.natAbs)]
    exact h _ _ _ hy' hx' hd' h₂
  · exact (ℓ_mono (by omega : x.natAbs ≤ y.natAbs)).trans (h _ _ _ hx' hy' hd' h₃)

/-- A linear factor over the integers. No primitivity or sign convention needed. -/
structure Line where
  a : ℤ
  b : ℤ
  ha : a ≠ 0

namespace Line

def size (f : Line) := max f.a.natAbs f.b.natAbs
def value (f : Line) (m : ℤ) := f.a * m + f.b
def det (f g : Line) := g.a * f.b - f.a * g.b
def cost (m : ℤ) (f : Line) := ℓ f.size + R (f.value m).natAbs

theorem a_pos (f : Line) : 0 < f.a.natAbs := Int.natAbs_pos.mpr f.ha
theorem size_pos (f : Line) : 0 < f.size := f.a_pos.trans_le (le_max_left _ _)
theorem cost_nonneg (m : ℤ) (f : Line) : 0 ≤ cost m f := add_nonneg (ℓ_nonneg _) (ℓ_nonneg _)

theorem det_identity (f g : Line) (m : ℤ) :
    g.a * f.value m - f.a * g.value m = f.det g := by
  unfold value det
  ring

theorem det_bound (f g : Line) : (f.det g).natAbs ≤ 2 * f.size * g.size := by
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul, mul_comm g.a.natAbs, two_mul, add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))
    (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))

/-- The factor |ac| cleared from the left cancels the leading-coefficient
part of the radicals, apart from the ε loss. -/
theorem value_pair {ε C : ℝ} (hε : 0 < ε) (hc : 0 ≤ C) (h : DifferenceBound ε C)
    {m : ℤ} {f g : Line} (hf : f.value m ≠ 0) (hg : g.value m ≠ 0)
    (hne : f.det g ≠ 0) :
    ℓ (f.value m).natAbs - ℓ f.a.natAbs ≤ C + (1+ε) * ℓ 2 +
      (1+2*ε) * (cost m f + cost m g) := by
  have hf' := Int.natAbs_pos.mpr hf
  have hg' := Int.natAbs_pos.mpr hg
  have hb := signed_bound hε hc h (mul_ne_zero g.ha hf) (mul_ne_zero f.ha hg)
    (sub_ne_zero.mp (by rw [det_identity]; exact hne))
  rw [det_identity, Int.natAbs_mul, Int.natAbs_mul, ℓ_mul g.a_pos hf'] at hb
  have hd := ℓ_mono (det_bound f g)
  rw [ℓ_mul (Nat.mul_pos (by decide) f.size_pos) g.size_pos,
    ℓ_mul (by decide) f.size_pos] at hd
  have h₁ := R_mul g.a_pos hf'
  have h₂ := R_mul f.a_pos hg'
  have h₃ := R_le f.a_pos
  have h₄ := R_le g.a_pos
  have h₅ := ℓ_mono (show f.a.natAbs ≤ f.size from le_max_left _ _)
  have h₆ := ℓ_mono (show g.a.natAbs ≤ g.size from le_max_left _ _)
  have h₇ : 0 ≤ R (f.value m).natAbs + R (g.value m).natAbs :=
    add_nonneg (ℓ_nonneg _) (ℓ_nonneg _)
  unfold cost
  linarith [mul_le_mul_of_nonneg_left h₁ hε.le, mul_le_mul_of_nonneg_left h₂ hε.le,
    mul_le_mul_of_nonneg_left h₃ hε.le, mul_le_mul_of_nonneg_left h₄ hε.le,
    mul_le_mul_of_nonneg_left h₅ hε.le, mul_le_mul_of_nonneg_left h₆ hε.le,
    mul_le_mul_of_nonneg_left hd hε.le, mul_nonneg hε.le h₇]

end Line


/-- The magnitude used for evaluating polys, also at 0 and ±1. -/
def arg (m : ℤ) := max 1 m.natAbs

theorem arg_pos (m : ℤ) : 0 < arg m := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

namespace Line

theorem arg_bound (f : Line) (m : ℤ) (hf : f.value m ≠ 0) :
    ℓ (arg m) ≤ ℓ 2 + max (ℓ (f.value m).natAbs - ℓ f.a.natAbs) (ℓ f.size) := by
  have ha := f.a_pos
  have h₁ : f.a.natAbs * m.natAbs ≤ (f.value m).natAbs + f.b.natAbs := by
    simpa [value, Int.natAbs_mul] using Int.natAbs_sub_le (f.value m) f.b
  have h₂ : f.a.natAbs * arg m ≤ 2 * max (f.value m).natAbs (f.a.natAbs * f.size) := by
    have h₃ : f.size ≤ f.a.natAbs * f.size := Nat.le_mul_of_pos_left _ ha
    have h₄ : f.a.natAbs ≤ f.size := le_max_left _ _
    have h₅ : f.b.natAbs ≤ f.size := le_max_right _ _
    unfold arg
    rw [mul_max_of_nonneg _ _ (by omega : 0 ≤ f.a.natAbs), mul_one]
    omega
  have h₃ := ℓ_mono h₂
  rw [ℓ_mul ha (arg_pos _), ℓ_mul (by decide)
    ((Int.natAbs_pos.mpr hf).trans_le (le_max_left _ _))] at h₃
  rcases le_total (f.a.natAbs * f.size) (f.value m).natAbs with h | h
  · rw [max_eq_left h] at h₃
    exact le_trans (by linarith : ℓ (arg m) ≤ ℓ 2 + (ℓ (f.value m).natAbs - ℓ f.a.natAbs))
      (add_le_add_right (le_max_left _ _) _)
  · rw [max_eq_right h, ℓ_mul ha f.size_pos] at h₃
    exact le_trans (by linarith : ℓ (arg m) ≤ ℓ 2 + ℓ f.size)
      (add_le_add_right (le_max_right _ _) _)

end Line

/-- Slope one in the split case. The one additive constant works for all
integer arguments, degrees, coefficients, and pairs of distinct roots. -/
def PairBound (δ C : ℝ) : Prop :=
  ∀ (m : ℤ) (f g : Line), f.value m ≠ 0 → g.value m ≠ 0 → f.det g ≠ 0 →
    ℓ (arg m) ≤ C + (1+δ) * (f.cost m + g.cost m)

theorem pair_of_abc (abc : Conjecture) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ PairBound δ C := by
  have hε := half_pos hδ
  obtain ⟨C,hC,h⟩ := difference_bound abc hε
  have h₂ := ℓ_nonneg 2
  have h₀ : 0 ≤ (1 + δ / 2) * ℓ 2 := by positivity
  refine ⟨ℓ 2 + (C + (1 + δ/2) * ℓ 2), by positivity, ?_⟩
  intro m f g hf hg hd
  refine (Line.arg_bound f m hf).trans ?_
  rw [add_assoc (ℓ 2)]
  apply add_le_add_right
  apply max_le
  · simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),
      show 2 * (δ/2) = δ by ring] using Line.value_pair hε hC h hf hg hd
  · have hh : ℓ f.size ≤ f.cost m := le_add_of_nonneg_right (ℓ_nonneg _)
    linarith [Line.cost_nonneg m g, mul_nonneg hδ.le
      (add_nonneg (Line.cost_nonneg m f) (Line.cost_nonneg m g))]

end FactorialHeights
