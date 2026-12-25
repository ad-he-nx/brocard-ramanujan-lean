module

public import FactorialHeights.FixedTools
public import FactorialHeights.OpenAI

@[expose] public section

/-! # Separation of integers with small radicals

All the arguments in this file use only the integer abc theorem. The
lemma is stated symmetrically for signed integers. -/

noncomputable section
namespace FactorialHeights
open Real

def Separated (η C : ℝ) : Prop :=
  ∀ x y : ℤ, x ≠ y →
      (1-η) * max (ℓ x.natAbs) (ℓ y.natAbs) ≤
        C + R x.natAbs + R y.natAbs + ℓ (x-y).natAbs

theorem separated_of_difference {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    (h : DifferenceBound η C) : Separated η C := by
  have one : ∀ x y : ℤ, x ≠ y → (1-η) * ℓ x.natAbs ≤
      C + R x.natAbs + R y.natAbs + ℓ (x-y).natAbs := by
    intro x y he
    have hrx : 0 ≤ R x.natAbs := ℓ_nonneg _
    have hry : 0 ≤ R y.natAbs := ℓ_nonneg _
    by_cases hx : x = 0
    · simp only [hx,Int.natAbs_zero,ℓ_zero,mul_zero]
      subst x
      exact add_nonneg (add_nonneg (add_nonneg hC hrx) hry) (ℓ_nonneg _)
    by_cases hy : y = 0
    · rw [hy,sub_zero]
      subst y
      linarith [mul_nonneg hη.le (ℓ_nonneg x.natAbs)]
    have hb := signed_bound hη hC h hx hy he
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1+η by positivity)
    linarith [mul_nonneg (sq_nonneg η) (ℓ_nonneg x.natAbs),mul_nonneg hη.le hC]
  intro x y he
  rcases le_total (ℓ y.natAbs) (ℓ x.natAbs) with h₁ | h₁
  · rw [max_eq_left h₁]
    exact one x y he
  · rw [max_eq_right h₁]
    have h₂ := one y x (Ne.symm he)
    rw [← Int.natAbs_neg (y-x),neg_sub] at h₂
    linarith

/-- A logarithmic form with equal losses on either side. The convention
ℓ 0 = 0 allows one operand to vanish. -/
theorem radical_separation {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℤ, x ≠ y →
      (1-η) * max (ℓ x.natAbs) (ℓ y.natAbs) ≤
        C + R x.natAbs + R y.natAbs + ℓ (x-y).natAbs := by
  obtain ⟨C,hC,h⟩ := difference_bound integer_abc hη
  exact ⟨C,hC,separated_of_difference hη hC h⟩

end FactorialHeights
