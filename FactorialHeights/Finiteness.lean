module

public import FactorialHeights.FixedTools
public import FactorialHeights.SplitTheorems

@[expose] public section

/-! # Finiteness for every fixed polynomial

For fixed nonsplit P the two coprime-after-scaling values come from the
Belyi construction. Integer abc forces log |m| = O(n), whereas P(m)=n!
forces log |m| / n to tend to infinity. For split P the height estimate
already proves finiteness. -/

noncomputable section
namespace FactorialHeights
open Polynomial Filter Finset

/-- At fixed degree, evaluation at n! forces the argument to escape every
fixed exponential bound. -/
theorem argument_escape (P : ℤ[X]) (_hd : 0 < P.natDegree) (D E : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, P.eval m = n.factorial → D + E*n < ℓ (arg m) := by
  filter_upwards [tendsto_ℓ.eventually_ge_atTop (2 + P.natDegree * E),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (μ P + P.natDegree * D),
    eventually_ge_atTop (1:ℕ)] with n ht hn hp m he
  have hu := eval_log_bound he
  change L n ≤ μ P + P.natDegree * ℓ (arg m) at hu
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) P.natDegree)
  linarith [(factorial_log_bounds n hp).1, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) n)]

theorem argument_large (P : ℤ[X]) (hd : 0 < P.natDegree) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, P.eval m = n.factorial → M < m.natAbs := by
  filter_upwards [argument_escape P hd (ℓ (M+1)) 0] with n hn m he
  by_contra! h
  have := ℓ_mono (show arg m ≤ M+1 by unfold arg; omega)
  linarith [hn m he]

theorem nonsplit_exclusion {P : ℤ[X]} (hd : 2 ≤ P.natDegree) (hs : ¬ Split P) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, P.eval m ≠ n.factorial := by
  obtain ⟨T,Q,b,c,k,hb,hc,hq,hdeg,hdvd⟩ := belyi_model hs
  have htp : 0 < T.natDegree := by omega
  have ht := ne_zero_of_natDegree_gt htp
  have ht' : T - C b ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [he,natDegree_C] at htp
    omega)
  let ε := 1 / (2 * ((Q.natDegree:ℝ) + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have heps : ε * (2 * ((Q.natDegree:ℝ)+1)) = 1 := by
    unfold ε
    exact one_div_mul_cancel (by positivity)
  have hdeg' : (1+ε) * Q.natDegree + 1/2 ≤ T.natDegree := by
    have hh : (Q.natDegree:ℝ)+1 ≤ T.natDegree := by exact_mod_cast hdeg
    linarith
  obtain ⟨C,hC,h⟩ := difference_bound integer_abc hε
  let D := ℓ 2 + C + (1+ε)*(2*ℓ b.natAbs + ℓ c.natAbs + μ Q)
  let E := (1+ε)*ℓ 4
  have hp : 0 < P.natDegree := by omega
  filter_upwards [argument_escape P hp (2*D) (2*E), argument_large P hp (2*H T),
    argument_large P hp (2*H (T - Polynomial.C b)), argument_large P hp (2*H Q)]
    with n hesc h₁ h₂ h₃ m he
  obtain ⟨hu,hl⟩ := leading_log ht (h₁ m he)
  have hv := (leading_log ht' (h₂ m he)).1
  rw [eval_sub,eval_C] at hv
  have hqv := (leading_log hq (h₃ m he)).1
  have hne : T.eval m ≠ T.eval m - b := by omega
  have ha := signed_bound hε hC h hu hv hne
  have hj := joint_R hu hne
  rw [sub_sub_cancel] at ha hj
  have hrad := model_R hdvd hc hqv he
  have heval := eval_log hq m
  have hlin : R (T.eval m).natAbs + R (T.eval m - b).natAbs + ℓ b.natAbs ≤
      2*ℓ b.natAbs + ℓ c.natAbs + μ Q + n*ℓ 4 + Q.natDegree * ℓ (arg m) := by
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 1+ε by linarith)
  have he' := hesc m he
  unfold D E at he'
  linarith [mul_le_mul_of_nonneg_right hdeg' (ℓ_nonneg (arg m))]

theorem growth_const {d : ℕ} (hd : 2 ≤ d) : Growth (fun _ => d) := by
  refine ⟨Eventually.of_forall (fun _ => hd), ?_⟩
  intro ε hε
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_ℓ).eventually_ge_atTop (ℓ d)]
    with n hn
  change ℓ d ≤ Real.log (ℓ n) at hn
  exact hn.trans (le_mul_of_one_le_left ((ℓ_nonneg d).trans hn) (by linarith))

theorem split_exclusion {P : ℤ[X]} (hd : 2 ≤ P.natDegree) (hs : Split P) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, P.eval m ≠ n.factorial := by
  let d := P.natDegree
  have hg := growth_const hd
  let ε : ℝ := min (1/1000) (1/(2*((d:ℝ)+1)))
  have he : 0 < ε := by unfold ε; positivity
  have hr := hg.regular he (min_le_left _ _)
  have hs' : ∃ c : ℝ, c < 1 ∧ ∀ᶠ n in atTop, lam n d ≤ c := by
    refine ⟨1/2, by norm_num, ?_⟩
    filter_upwards [hr] with n h
    have hh := (le_div_iff₀ (by positivity : 0 < 2*((d:ℝ)+1))).mp
      (show ε ≤ 1/(2*((d:ℝ)+1)) from min_le_right _ _)
    exact h.lam_small.trans (by change ε * (d:ℝ) ≤ _; linarith)
  filter_upwards [split_exact hg hs', hr,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (4*ℓ (H P))]
    with n h hreg hn m heval
  obtain ⟨Q,hq⟩ := split_min_exists n d
  have hH := hq.2.2 P hs ⟨rfl,m,heval⟩
  have hmin : minimum Split n d = κ d n.factorial := h.1
  rw [hq.height_eq,hmin] at hH
  have hb : K n d ≤ ℓ (H P) := ℓ_mono hH
  have ht := hreg.K_lower (r := 0) (by simp)
  simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, zero_mul, sub_zero] at ht
  change A n d - ε * A n d ≤ K n d at ht
  have hu : ε * A n d ≤ (1/1000) * A n d :=
    mul_le_mul_of_nonneg_right hreg.small hreg.Ap.le
  linarith [A_half n (show 2 ≤ d from hd), hreg.Ap]

/-- Finiteness for all integer polynomials of degree at least two. -/
theorem factorial_finiteness (P : ℤ[X]) (hd : 2 ≤ P.natDegree) :
    {t : ℕ × ℤ | P.eval t.2 = t.1.factorial}.Finite := by
  classical
  have hb : ∀ᶠ n : ℕ in atTop, ∀ m : ℤ, P.eval m ≠ n.factorial := by
    by_cases h : Split P
    · exact split_exclusion hd h
    · exact nonsplit_exclusion hd h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  let S := (range N).biUnion fun n =>
    (P - C (n.factorial:ℤ)).roots.toFinset.image (fun m => (n,m))
  apply S.finite_toSet.subset
  rintro ⟨n,m⟩ (he : P.eval m = n.factorial)
  have hne : P - C (n.factorial:ℤ) ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [h,natDegree_C] at hd
    omega)
  exact mem_biUnion.mpr ⟨n, mem_range.mpr (lt_of_not_ge (fun h => hN n h m he)),
    mem_image.mpr ⟨m, Multiset.mem_toFinset.mpr ((mem_roots hne).mpr
      (by rw [IsRoot,eval_sub,eval_C,he,sub_self])),rfl⟩⟩

end FactorialHeights
