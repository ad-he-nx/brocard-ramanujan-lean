module

public import FactorialHeights.Minima

@[expose] public section

/-! # Least heights and prescribed multiplicities for split polynomials

The Regime theorems use uniform arithmetic control. The split corollaries
need no additional hypotheses. The sequence d may oscillate or stay bounded. -/

noncomputable section
namespace FactorialHeights
open Filter Asymptotics Polynomial
open scoped Topology

/-- A relative-error estimate convenient for both minima. -/
theorem equivalent_of_bounds {u v : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1/1000 →
      ∀ᶠ n in atTop, 0 < v n ∧ (1-60*ε)*v n ≤ u n ∧ u n ≤ (1+8*ε)*v n) :
    u ~[atTop] v := by
  apply isEquivalent_of_tendsto_one
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := min (η/100) (1/1000)
  filter_upwards [h ε (by unfold ε; positivity) (min_le_right _ _)] with n hn
  obtain ⟨hv,hl,hu⟩ := hn
  rw [Pi.div_apply, Real.dist_eq, abs_lt]
  have ht : ε ≤ η / 100 := min_le_left _ _
  constructor <;> linarith [(le_div_iff₀ hv).mpr hl, (div_le_iff₀ hv).mpr hu]

variable {d r : ℕ → ℕ}

/-- The asymptotic condition r = o(d). -/
def SmallDefect (d r : ℕ → ℕ) :=
  (fun n => (r n:ℝ)) =o[atTop] (fun n => (d n:ℝ))

theorem SmallDefect.bound (h : SmallDefect d r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (r n:ℝ) ≤ ε * d n := by
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using Asymptotics.IsLittleO.bound h hε

namespace Regime
variable {cls : ℕ → ℤ[X] → Prop}

/-- The prescribed root may be complex. -/
theorem spectrum (hd : Regime d cls) (hr : SmallDefect d r) :
    (fun n => ℓ (minimum (specify (cls n) (d n) (r n)) n (d n))) ~[atTop]
      (fun n => B n (d n) * max (r n:ℝ) (lam n (d n) - r n)) := by
  apply equivalent_of_bounds
  intro ε hε he
  filter_upwards [hd.control hε he, hr.bound hε] with n h hn
  have g := h.toRegular
  obtain ⟨P,hp⟩ := h.exists_spec (g.lt_of_small hn)
  have heq : B n (d n) * max (r n:ℝ) (lam n (d n) - r n) = V n (d n) (r n) :=
    (g.V_eq _).symm
  obtain ⟨hl,hu,_⟩ := h.prescribed_estimate hn hp
  rw [heq, ← hp.height_eq]
  exact ⟨g.Vpos _,hl,hu⟩

theorem prescribed_roots (hd : Regime d cls) (hr : SmallDefect d r) :
    ∀ᶠ n in atTop, (∃ P, IsMin (specify (cls n) (d n) (r n)) n (d n) P) ∧
      ∀ P, IsMin (specify (cls n) (d n) (r n)) n (d n) P →
      ∀ z : ℂ, mult P z = d n - r n → ∃ q : ℚ, z = (q:ℂ) := by
  have hε : (0:ℝ) < 1/1000 := by norm_num
  filter_upwards [hd.control hε le_rfl, hr.bound hε] with n h hn
  exact ⟨h.exists_spec (h.toRegular.lt_of_small hn),
    fun _ hp z hz => ⟨_,(h.prescribed_estimate hn hp).2.2 z hz⟩⟩

/-- Asymptotic minimum in a class satisfying uniform control. -/
theorem asymptotic (hd : Regime d cls) :
    (fun n => ℓ (minimum (cls n) n (d n))) ~[atTop]
      (fun n => B n (d n) * F (lam n (d n))) := by
  apply equivalent_of_bounds
  intro ε hε he
  filter_upwards [hd.control hε he] with n h
  obtain ⟨P,hp⟩ := h.exists_min
  rw [← hp.height_eq]
  exact ⟨h.toRegular.opt_pos, h.class_estimate hp⟩

/-- The distinguished rational root is the unique root of multiplicity
greater than half the degree. This holds simultaneously for all minimizers. -/
theorem multiplicity (hd : Regime d cls) :
    ∀ᶠ n in atTop, ∀ P, IsMin (cls n) n (d n) P →
      mult P (root n (d n) P) = d n - gap n (d n) P ∧
      2 * gap n (d n) P < d n ∧
      ∀ z : ℂ, z ≠ (root n (d n) P:ℂ) → mult P z ≤ gap n (d n) P := by
  filter_upwards [hd.control (show (0:ℝ) < 1/1000 by norm_num) le_rfl]
    with n h P hp
  exact (h.class_gap hp).2

theorem small_defect (hd : Regime d cls) (P : ℕ → ℤ[X])
    (hp : ∀ᶠ n in atTop, IsMin (cls n) n (d n) (P n)) :
    SmallDefect d (fun n => gap n (d n) (P n)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro η hη
  let ε := min (η/20) (1/1000)
  filter_upwards [hd.control (show 0 < ε by unfold ε; positivity) (min_le_right _ _), hp]
    with n h hn
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (h.class_gap hn).1.trans (mul_le_mul_of_nonneg_right
    (by linarith [show ε ≤ η/20 from min_le_left _ _]) (Nat.cast_nonneg _))

/-- The exact equality statement with a uniform margin below 1. -/
theorem exact (hd : Regime d cls)
    (hsub : ∃ c : ℝ, c < 1 ∧ ∀ᶠ n in atTop, lam n (d n) ≤ c) :
    ∀ᶠ n in atTop, minimum (cls n) n (d n) = κ (d n) n.factorial ∧
      ∀ P, IsMin (cls n) n (d n) P ↔ Standard n (d n) P := by
  obtain ⟨c,hc,hl⟩ := hsub
  let ε := min ((1-c)/200) (1/1000)
  have he : 0 < ε := lt_min (by linarith) (by norm_num)
  filter_upwards [hd.control he (min_le_right _ _),hl] with n h hn
  have hs : ∀ P, IsMin (cls n) n (d n) P → Standard n (d n) P := by
    intro P hp
    apply h.exact_of_gap_zero hp
    have hu : 100*ε*lam n (d n) ≤ (1-c)/2 := by
      have := mul_le_of_le_one_right (by positivity : 0 ≤ 100*ε) (hn.trans hc.le)
      linarith [show ε ≤ (1-c)/200 from min_le_left _ _]
    have hne := h.class_near hp
    have h₁ := hne.trans (add_le_add (F_bounds h.toRegular.lp.le).2.2 hu)
    have h₂ : (gap n (d n) P:ℝ) < 1 := by linarith [G_left (lam n (d n)) (gap n (d n) P)]
    exact Nat.eq_zero_of_le_zero (by have := Nat.cast_lt_one.mp h₂; omega)
  obtain ⟨P,hp⟩ := h.exists_min
  have hH := (standard_spec (hs P hp)).2.2
  refine ⟨hp.height_eq.symm.trans hH, fun Q => ⟨hs Q,fun hQ => ?_⟩⟩
  obtain ⟨hq,hr,hqH⟩ := standard_spec hQ
  exact ⟨h.admits hq hr,hr,fun T hT ht => (hqH.trans hH.symm).le.trans (hp.2.2 T hT ht)⟩


/-- At every finite limit the error in the discrete optimization tends
to zero uniformly over all minimizing polynomials. -/
theorem near_of_finite_limit (hd : Regime d cls) {x : ℝ}
    (hx : Tendsto (fun n => lam n (d n)) atTop (𝓝 x)) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n in atTop, 0 < lam n (d n) ∧ ∀ P, IsMin (cls n) n (d n) P →
      Near (lam n (d n)) (gap n (d n) P) u := by
  let M := |x|+1
  have hm : 0 < M := by unfold M; positivity
  let ε := min (u/(100*M)) (1/1000)
  have he : 0 < ε := by unfold ε; positivity
  have hb : 100*ε*M ≤ u := by
    linarith [(le_div_iff₀ (by positivity : 0 < 100*M)).mp
      (show ε ≤ u/(100*M) from min_le_left _ _)]
  filter_upwards [hd.control he (min_le_right _ _),
    hx.eventually_lt_const (show x < M by unfold M; linarith [le_abs_self x])] with n h hn
  refine ⟨h.toRegular.lp, fun P hp => ?_⟩
  have ht := (mul_le_mul_of_nonneg_left hn.le (show 0 ≤ 100*ε by positivity)).trans hb
  exact (h.class_near hp).trans (add_le_add_right ht _)

theorem finite_limit (hd : Regime d cls) {x : ℝ}
    (hx : Tendsto (fun n => lam n (d n)) atTop (𝓝 x))
    (hodd : ∀ k : ℕ, x ≠ 2*(k:ℝ)+1) :
    ∀ᶠ n in atTop, ∀ P, IsMin (cls n) n (d n) P → gap n (d n) P = nearest x := by
  have hx' : 0 ≤ x := ge_of_tendsto hx (by
    filter_upwards [hd.toGrowth.regular (show (0:ℝ) < 1/1000 by norm_num) le_rfl] with n h
    exact h.lp.le)
  obtain ⟨hl,hh⟩ := nearest_bounds hx'
  have hl' : 2*(nearest x:ℝ)-1 < x := by
    refine hl.lt_of_ne ?_
    intro h
    cases he : nearest x with
    | zero => rw [he] at h; norm_num at h; linarith
    | succ k =>
      rw [he] at h
      push_cast at h
      exact hodd k (by linarith)
  let a := 2*(nearest x:ℝ)-1
  let b := 2*(nearest x:ℝ)+1
  let u := min (1/2) (min ((x-a)/2) ((b-x)/2))
  change a < x at hl'
  change x < b at hh
  have hu : 0 < u := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hu' : u < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h₁ : a + u < x := by
    linarith [show u ≤ (x-a)/2 from (min_le_right _ _).trans (min_le_left _ _)]
  have h₂ : x < b - u := by
    linarith [show u ≤ (b-x)/2 from (min_le_right _ _).trans (min_le_right _ _)]
  filter_upwards [near_of_finite_limit hd hx hu, hx.eventually_const_lt h₁,
    hx.eventually_lt_const h₂] with n hn hlo hup P hp
  exact near_interior (hn.2 _ hp) hn.1.le hu' hlo hup

theorem odd_limit (hd : Regime d cls) {k : ℕ}
    (hx : Tendsto (fun n => lam n (d n)) atTop (𝓝 (2*(k:ℝ)+1))) :
    ∀ᶠ n in atTop, ∀ P, IsMin (cls n) n (d n) P → gap n (d n) P = k ∨ gap n (d n) P = k+1 := by
  filter_upwards [near_of_finite_limit hd hx (show (0:ℝ) < 1/4 by norm_num),
    hx.eventually_const_lt (show 2*(k:ℝ)+1/2 < 2*(k:ℝ)+1 by linarith),
    hx.eventually_lt_const (show 2*(k:ℝ)+1 < 2*(k:ℝ)+3/2 by linarith)] with n hn hl hh P hp
  exact near_boundary (hn.2 _ hp) hn.1.le (by norm_num) hl hh

theorem infinite_limit (hd : Regime d cls)
    (hx : Tendsto (fun n => lam n (d n)) atTop atTop)
    (P : ℕ → ℤ[X]) (hp : ∀ᶠ n in atTop, IsMin (cls n) n (d n) (P n)) :
    (fun n => (gap n (d n) (P n):ℝ)) ~[atTop] (fun n => lam n (d n)/2) := by
  apply isEquivalent_of_tendsto_one
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := min (η/500) (1/1000)
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [hd.control he (min_le_right _ _), hx.eventually_gt_atTop (2/η), hp]
    with n h hx' hn
  have hl := h.toRegular.lp
  have ht := (div_lt_iff₀ hη).mp hx'
  have hq := mul_le_mul_of_nonneg_right (show ε ≤ η/500 from min_le_left _ _) hl.le
  have hv := (h.class_near hn).trans (add_le_add_left (F_bounds hl.le).2.1 _)
  rw [Pi.div_apply, Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ (half_pos hl)]
    linarith [G_right (lam n (d n)) (gap n (d n) (P n))]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ (half_pos hl)]
    linarith [G_left (lam n (d n)) (gap n (d n) (P n))]

end Regime

/-! ## Split case via OpenAI's classical abc theorem -/

theorem split_spectrum (hd : Growth d) (hr : SmallDefect d r) :
    (fun n => ℓ (minimum (prescribed (d n) (r n)) n (d n))) ~[atTop]
      (fun n => B n (d n) * max (r n:ℝ) (lam n (d n) - r n)) :=
  Regime.spectrum hd.split_regime hr

theorem prescribed_roots (hd : Growth d) (hr : SmallDefect d r) :
    ∀ᶠ n in atTop, (∃ P, IsMin (prescribed (d n) (r n)) n (d n) P) ∧
      ∀ P, IsMin (prescribed (d n) (r n)) n (d n) P →
      ∀ z : ℂ, mult P z = d n - r n → ∃ q : ℚ, z = (q:ℂ) :=
  Regime.prescribed_roots hd.split_regime hr

theorem split_asymptotic (hd : Growth d) :
    (fun n => ℓ (minimum Split n (d n))) ~[atTop]
      (fun n => B n (d n) * F (lam n (d n))) :=
  Regime.asymptotic hd.split_regime

theorem split_multiplicity (hd : Growth d) :
    ∀ᶠ n in atTop, ∀ P, IsMin Split n (d n) P →
      mult P (root n (d n) P) = d n - gap n (d n) P ∧
      2 * gap n (d n) P < d n ∧
      ∀ z : ℂ, z ≠ (root n (d n) P:ℂ) → mult P z ≤ gap n (d n) P :=
  Regime.multiplicity hd.split_regime

theorem split_small_defect (hd : Growth d) (P : ℕ → ℤ[X])
    (hp : ∀ᶠ n in atTop, IsMin Split n (d n) (P n)) :
    SmallDefect d (fun n => gap n (d n) (P n)) :=
  Regime.small_defect hd.split_regime P hp

theorem split_exact (hd : Growth d)
    (hsub : ∃ c : ℝ, c < 1 ∧ ∀ᶠ n in atTop, lam n (d n) ≤ c) :
    ∀ᶠ n in atTop, minimum Split n (d n) = κ (d n) n.factorial ∧
      ∀ P, IsMin Split n (d n) P ↔ Standard n (d n) P :=
  Regime.exact hd.split_regime hsub

theorem near_of_finite_limit (hd : Growth d) {x : ℝ}
    (hx : Tendsto (fun n => lam n (d n)) atTop (𝓝 x)) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n in atTop, 0 < lam n (d n) ∧ ∀ P, IsMin Split n (d n) P →
      Near (lam n (d n)) (gap n (d n) P) u :=
  Regime.near_of_finite_limit hd.split_regime hx hu

theorem split_finite_limit (hd : Growth d) {x : ℝ}
    (hx : Tendsto (fun n => lam n (d n)) atTop (𝓝 x))
    (hodd : ∀ k : ℕ, x ≠ 2*(k:ℝ)+1) :
    ∀ᶠ n in atTop, ∀ P, IsMin Split n (d n) P → gap n (d n) P = nearest x :=
  Regime.finite_limit hd.split_regime hx hodd

theorem split_odd_limit (hd : Growth d) {k : ℕ}
    (hx : Tendsto (fun n => lam n (d n)) atTop (𝓝 (2*(k:ℝ)+1))) :
    ∀ᶠ n in atTop, ∀ P, IsMin Split n (d n) P → gap n (d n) P = k ∨ gap n (d n) P = k+1 :=
  Regime.odd_limit hd.split_regime hx

theorem split_infinite_limit (hd : Growth d)
    (hx : Tendsto (fun n => lam n (d n)) atTop atTop)
    (P : ℕ → ℤ[X]) (hp : ∀ᶠ n in atTop, IsMin Split n (d n) (P n)) :
    (fun n => (gap n (d n) (P n):ℝ)) ~[atTop] (fun n => lam n (d n)/2) :=
  Regime.infinite_limit hd.split_regime hx P hp

end FactorialHeights
