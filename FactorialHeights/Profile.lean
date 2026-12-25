module

public import FactorialHeights.Estimates

@[expose] public section

/-! # Minimizing max(r, x − r) over the nonnegative integers -/

noncomputable section
namespace FactorialHeights
open Filter

def G (x : ℝ) (r : ℕ) := max (r:ℝ) (x-r)
/-- Ties round upward. Both choices are analyzed below. -/
def nearest (x : ℝ) := ⌊(x+1)/2⌋₊
def F (x : ℝ) := G x (nearest x)

theorem nearest_bounds {x : ℝ} (hx : 0 ≤ x) :
    2*(nearest x:ℝ) - 1 ≤ x ∧ x < 2*(nearest x:ℝ)+1 := by
  unfold nearest
  constructor
  · linarith [Nat.floor_le (by positivity : 0 ≤ (x+1)/2)]
  · linarith [Nat.lt_floor_add_one ((x+1)/2)]

theorem nearest_le {x : ℝ} (hx : 0 ≤ x) : (nearest x:ℝ) ≤ x := by
  by_cases h : nearest x = 0
  · simpa [h]
  have h₁ : (1:ℝ) ≤ nearest x := Nat.one_le_cast.mpr (by omega)
  linarith [(nearest_bounds hx).1]

theorem G_left (x : ℝ) (r : ℕ) : (r:ℝ) ≤ G x r := le_max_left _ _
theorem G_right (x : ℝ) (r : ℕ) : x - r ≤ G x r := le_max_right _ _
theorem F_le {x : ℝ} (hx : 0 ≤ x) (r : ℕ) : F x ≤ G x r := by
  obtain ⟨hl,hu⟩ := nearest_bounds hx
  rcases lt_trichotomy r (nearest x) with h | h | h
  · have hh : (r:ℝ)+1 ≤ nearest x := by exact_mod_cast h
    exact max_le (by linarith [G_right x r]) (by linarith [G_right x r])
  · rw [h]; exact le_rfl
  · have hh : (nearest x:ℝ)+1 ≤ r := by exact_mod_cast h
    exact max_le (by linarith [G_left x r]) (by linarith [G_left x r])

theorem F_isLeast {x : ℝ} (hx : 0 ≤ x) : IsLeast (Set.range (G x)) (F x) :=
  ⟨⟨nearest x,rfl⟩, by rintro _ ⟨r,rfl⟩; exact F_le hx r⟩

theorem G_abs (x : ℝ) (r : ℕ) : G x r = x/2 + |x/2 - r| := by
  rw [G, abs_eq_max_neg, add_max]
  rw [max_comm]
  congr 1 <;> ring

theorem F_bounds {x : ℝ} (hx : 0 ≤ x) :
    x/2 ≤ F x ∧ F x ≤ x/2 + 1/2 ∧ F x ≤ x := by
  obtain ⟨hl,hu⟩ := nearest_bounds hx
  refine ⟨?_, max_le (by linarith) (by linarith), ?_⟩
  · rw [F,G_abs]; exact le_add_of_nonneg_right (abs_nonneg _)
  · simpa [G,hx] using (F_le hx 0)

def optimum (n d : ℕ) := B n d * F (lam n d)

namespace Regular
variable {n d : ℕ} {ε : ℝ} (h : Regular n d ε)
include h

theorem Blam : B n d * lam n d = A n d := mul_div_cancel₀ _ h.Bp.ne'

theorem lp : 0 < lam n d := div_pos h.Ap h.Bp

theorem V_eq (r : ℕ) : V n d r = B n d * G (lam n d) r := by
  rw [V, G, mul_max_of_nonneg _ _ h.Bp.le, mul_sub, h.Blam, mul_comm (B n d)]

theorem opt_eq : optimum n d = V n d (nearest (lam n d)) :=
  (h.V_eq _).symm

theorem opt_pos : 0 < optimum n d := by rw [h.opt_eq]; exact h.Vpos _

theorem opt_le (r : ℕ) : optimum n d ≤ V n d r := by
  rw [optimum,h.V_eq]
  exact mul_le_mul_of_nonneg_left (F_le h.lp.le _) h.Bp.le

theorem lam_small : lam n d ≤ ε * d := by
  apply le_of_mul_le_mul_left _ h.Bp
  rw [h.Blam, mul_left_comm, mul_comm (B n d), dB n h.dp]
  exact h.smallA

theorem nearest_small : (nearest (lam n d):ℝ) ≤ ε * d :=
  (nearest_le h.lp.le).trans h.lam_small

end Regular

/-- Uniform closeness to the discrete optimum. -/
def Near (x : ℝ) (r : ℕ) (u : ℝ) := G x r ≤ F x + u

theorem near_interior {x u : ℝ} {k r : ℕ} (h : Near x r u) (hx : 0 ≤ x) (hu : u < 1)
    (hl : 2*(k:ℝ) - 1 + u < x) (hh : x < 2*(k:ℝ) + 1 - u) : r = k := by
  have hb := h.trans (add_le_add_left (F_le hx k) _)
  unfold G at hb
  rcases lt_trichotomy r k with hr | hr | hr
  · have he : (r:ℝ) + 1 ≤ k := by exact_mod_cast hr
    rw [max_le_iff] at hb
    rcases le_total (k:ℝ) (x-k) with ha | ha <;>
      linarith [max_eq_left ha, max_eq_right ha]
  · exact hr
  · have he : (k:ℝ) + 1 ≤ r := by exact_mod_cast hr
    rw [max_le_iff] at hb
    rcases le_total (k:ℝ) (x-k) with ha | ha <;>
      linarith [max_eq_left ha, max_eq_right ha]

theorem near_boundary {x u : ℝ} {k r : ℕ} (h : Near x r u) (hx : 0 ≤ x) (hu : u < 1/2)
    (hl : 2*(k:ℝ) + 1/2 < x) (hh : x < 2*(k:ℝ) + 3/2) : r = k ∨ r = k+1 := by
  have hb := h.trans (add_le_add_left (F_bounds hx).2.1 _)
  by_contra! hne
  rcases (show r+1 ≤ k ∨ k+2 ≤ r by omega) with hr | hr
  · have he : (r:ℝ)+1 ≤ k := by exact_mod_cast hr
    linarith [G_right x r]
  · have he : (k:ℝ)+2 ≤ r := by exact_mod_cast hr
    linarith [G_left x r]

end FactorialHeights
