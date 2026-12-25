module

public import FactorialHeights.Profile
public import FactorialHeights.OpenAI

@[expose] public section

/-! # Uniform estimates at actual minima

The only external theorem used in the split proof enters in Growth.control. -/

noncomputable section
namespace FactorialHeights
open Polynomial Filter

/-- A fixed choice of the distinguished root and its defect. This choice
does not depend on ε. -/
def pick (_n d : ℕ) (P : ℤ[X]) : ℚ × ℕ :=
  Classical.epsilon (fun q => mult P q.1 = d - q.2 ∧ 2 * q.2 < d)
def root (n d : ℕ) (P : ℤ[X]) := (pick n d P).1
def gap (n d : ℕ) (P : ℤ[X]) := (pick n d P).2

def specify (cls : ℤ[X] → Prop) (d r : ℕ) (P : ℤ[X]) : Prop :=
  cls P ∧ ∃ z : ℂ, mult P z = d-r

structure Control (cls : ℤ[X] → Prop) (n d : ℕ) (ε : ℝ) : Prop extends Regular n d ε where
  admits : ∀ {P}, Split P → Represents n d P → cls P
  offer : ∀ {P}, cls P → Represents n d P → μ P ≤ 5*ε*L n →
    ∃ m z r, Projection n d P m z r ε

/-- Uniform arithmetic control along a sequence of possibly varying classes. -/
structure Regime (d : ℕ → ℕ) (cls : ℕ → ℤ[X] → Prop) : Prop extends Growth d where
  control : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/1000 →
    ∀ᶠ n in atTop, Control (cls n) n (d n) ε

theorem Growth.split_regime {d : ℕ → ℕ} (h : Growth d) : Regime d (fun _ => Split) := by
  refine ⟨h,fun {ε} hε he => ?_⟩
  obtain ⟨C,_,hp⟩ := split_pair_bound hε
  filter_upwards [h.regular hε he, h.B_top.eventually_ge_atTop (C/ε)] with n hr hb
  refine ⟨hr,fun hs _ => hs,?_⟩
  intro P hs hP hm
  obtain ⟨m,he'⟩ := hP.2
  obtain ⟨z,r,b⟩ := split_budget hs he' hP.1 hr.le hr.degree
  exact ⟨m,z,r,b.lt,b.copies_eq,b.others,b.eval_upper,b.power,b.rigid,
    b.cost_bound hr hm hp ((div_le_iff₀' hε).mp hb)⟩

namespace Control
variable {n d r : ℕ} {P : ℤ[X]} {ε : ℝ} {cls : ℤ[X] → Prop} (h : Control cls n d ε)
include h

theorem exists_min : ∃ P, IsMin cls n d P :=
  min_exists ⟨_,h.admits (mono_split n d) (mono_rep n d),mono_rep n d⟩

theorem exists_spec (hr : r < d) : ∃ P, IsMin (specify cls d r) n d P := by
  obtain ⟨P,hs,hP,hm,_⟩ := construct h.toRegular.np hr
  exact min_exists ⟨_,⟨h.admits hs hP,0,hm⟩,hP⟩

theorem budget (hs : cls P) (hr : Represents n d P) (hm : μ P ≤ 5*ε*L n) :
    ∃ m, Projection n d P m (root n d P) (gap n d P) ε := by
  obtain ⟨m,z,r,b⟩ := h.offer hs hr hm
  have hh := b.under_half h.toRegular hm
  have hg : mult P (root n d P) = d-gap n d P ∧ 2*gap n d P < d :=
    Classical.epsilon_spec (p := fun q : ℚ × ℕ => mult P q.1 = d - q.2 ∧ 2 * q.2 < d)
      ⟨(z,r),b.copies_eq,hh⟩
  have he : root n d P = z := by
    by_contra hn
    have := b.others _ (Rat.cast_injective.ne hn)
    omega
  rw [he,b.copies_eq] at hg
  rw [he,show gap n d P = r by omega]
  exact ⟨m,b⟩

theorem prescribed_estimate (hr : (r:ℝ) ≤ ε * d) (hp : IsMin (specify cls d r) n d P) :
    (1-60*ε) * V n d r ≤ ℓ (H P) ∧ ℓ (H P) ≤ (1+8*ε) * V n d r ∧
    ∀ z : ℂ, mult P z = d-r → z = (root n d P:ℂ) := by
  have g := h.toRegular
  obtain ⟨Q,hq,hqr,hqm,hqu⟩ := construct g.np (g.lt_of_small hr)
  have hu := (ℓ_mono (hp.2.2 Q ⟨h.admits hq hqr,0,hqm⟩ hqr)).trans hqu
  have hm := g.small_of_upper hp.2.1.1 hr hu
  obtain ⟨m,b⟩ := h.budget hp.1.1 hp.2.1 hm
  have ht := b.under_half g hm
  have hrd : 2*r < d := by
    have hd : (0:ℝ) < d := Nat.cast_pos.mpr g.dp
    have he : 2*(r:ℝ) < d := by linarith [mul_le_mul_of_nonneg_right g.small hd.le]
    exact_mod_cast he
  have hroot : ∀ z : ℂ, mult P z = d-r → z = (root n d P:ℂ) := by
    intro z hz
    by_contra hne
    have := b.others z hne
    omega
  obtain ⟨z,hz⟩ := hp.1.2
  rw [hroot z hz, b.copies_eq] at hz
  have he : gap n d P = r := by omega
  have hl := b.lower g hm hp.2.1.1
  rw [he] at hl
  exact ⟨hl,hu.trans (g.upper hr),hroot⟩

theorem class_small (hp : IsMin cls n d P) : μ P ≤ 5*ε*L n := by
  have g := h.toRegular
  obtain ⟨Q,hq,hqr,_,hqu⟩ := construct g.np (g.lt_of_small g.nearest_small)
  exact g.small_of_upper hp.2.1.1 g.nearest_small ((ℓ_mono (hp.2.2 Q (h.admits hq hqr) hqr)).trans hqu)

theorem class_upper (hp : IsMin cls n d P) : ℓ (H P) ≤ (1+8*ε)*optimum n d := by
  have g := h.toRegular
  obtain ⟨Q,hq,hqr,_,hqu⟩ := construct g.np (g.lt_of_small g.nearest_small)
  rw [g.opt_eq]
  exact ((ℓ_mono (hp.2.2 Q (h.admits hq hqr) hqr)).trans hqu).trans (g.upper g.nearest_small)

theorem class_lower (hp : IsMin cls n d P) :
    (1-60*ε) * V n d (gap n d P) ≤ ℓ (H P) := by
  obtain ⟨m,b⟩ := h.budget hp.1 hp.2.1 (h.class_small hp)
  exact b.lower h.toRegular (h.class_small hp) hp.2.1.1

theorem class_estimate (hp : IsMin cls n d P) :
    (1-60*ε)*optimum n d ≤ ℓ (H P) ∧ ℓ (H P) ≤ (1+8*ε)*optimum n d := by
  have g := h.toRegular
  exact ⟨(mul_le_mul_of_nonneg_left (g.opt_le _) (by linarith [h.small])).trans
    (h.class_lower hp), h.class_upper hp⟩

theorem class_gap (hp : IsMin cls n d P) :
    (gap n d P:ℝ) ≤ 20*ε*d ∧ mult P (root n d P) = d-gap n d P ∧
    2*gap n d P < d ∧ ∀ z : ℂ, z ≠ (root n d P:ℂ) → mult P z ≤ gap n d P := by
  obtain ⟨m,b⟩ := h.budget hp.1 hp.2.1 (h.class_small hp)
  exact ⟨b.defect_small h.toRegular (h.class_small hp), b.copies_eq,
    b.under_half h.toRegular (h.class_small hp), b.others⟩

theorem class_near (hp : IsMin cls n d P) :
    Near (lam n d) (gap n d P) (100 * ε * lam n d) := by
  have g := h.toRegular
  have h₁ := (h.class_lower hp).trans (h.class_upper hp)
  rw [g.V_eq, optimum, mul_left_comm, mul_left_comm (1+8*ε)] at h₁
  have h₂ := le_of_mul_le_mul_left h₁ g.Bp
  have h₃ := (F_bounds g.lp.le).2.2
  have hl : 0 < 1-60*ε := by linarith [g.small]
  apply le_of_mul_le_mul_left _ hl
  have he := mul_le_mul_of_nonneg_left h₃ g.pos.le
  have ht := mul_le_mul_of_nonneg_right g.small (mul_pos g.pos g.lp).le
  linarith [mul_pos g.pos g.lp]

theorem exact_of_gap_zero (hp : IsMin cls n d P) (hz : gap n d P = 0) : Standard n d P := by
  obtain ⟨m,b⟩ := h.budget hp.1 hp.2.1 (h.class_small hp)
  exact b.rigid hz ((hp.2.2 _ (h.admits (mono_split n d) (mono_rep n d)) (mono_rep n d)).trans_eq (mono_H n d))

end Control

end FactorialHeights
