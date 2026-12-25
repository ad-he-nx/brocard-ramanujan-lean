module

public import FactorialHeights.QuadBounds

@[expose] public section

/-! # The least monic quadratic height at a factorial -/

noncomputable section
namespace FactorialHeights.Near.Quad
open Filter Polynomial
variable {N a : ℕ} {Y c : ℤ} {ε : ℝ}

def MonicHeights (N : ℕ) : Set ℕ :=
  {u | ∃ (P : ℤ[X]) (m : ℤ), P.natDegree = 2 ∧ P.Monic ∧ P.eval m = N ∧ H P = u}

lemma squarefree_monic (hN : 1 < κ 2 N) (hn : 0 < N)
    (P : ℤ[X]) (m : ℤ) (hp : P.natDegree = 2) (ha : P.Monic) (hv : P.eval m = N) :
    P.coeff 1 ^ 2 ≠ 4*1*P.coeff 0 := by
  intro hd
  have hh : P.coeff 2 = 1 := by rw [← hp,coeff_natDegree,ha.leadingCoeff]
  have hc : Centered N 2 P m := by
    rw [Centered,scale,center,ha.leadingCoeff,← hv,eval_eq_sum_range,hp]
    norm_num [Finset.sum_range_succ,hh]
    linarith
  obtain ⟨t,h,f⟩ := hc.frame (by decide) hp hn
  have h₁ := f.first
  rw [ha.leadingCoeff] at h₁
  have h₂ := congrArg Int.natAbs h₁
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h₂
  have h₃ := Nat.le_mul_of_pos_right (κ 2 N) (pow_pos (Int.natAbs_pos.mpr f.nz) 2)
  omega

lemma compare_monic (hN : 1 < κ 2 N) (hn : 0 < N) (u : ℕ) :
    Feasible 1 N u ↔ ∃ z ∈ MonicHeights N, z ≤ u := by
  constructor
  · rintro ⟨P,m,hp,ha,hv,_,hu⟩
    exact ⟨H P,⟨P,m,hp,ha,hv,rfl⟩,Int.ofNat_le.mp hu⟩
  · rintro ⟨z,⟨P,m,hp,ha,hv,rfl⟩,hu⟩
    exact ⟨P,m,hp,ha,hv,squarefree_monic hN hn P m hp ha hv, Int.ofNat_le.mpr hu⟩

lemma monic_minimum (hN : 1 < κ 2 N) (hn : 0 < N)
    (hY : IsLeast {y : ℤ | Feasible 1 N y} Y) :
    IsLeast (MonicHeights N) Y.natAbs := by
  have hy : 1 ≤ Y := (to_point hY.1).1
  have he : (Y.natAbs:ℤ)=Y := Int.natAbs_of_nonneg (by omega)
  obtain ⟨z,hz,hz'⟩ := (compare_monic hN hn Y.natAbs).mp (by rw [he]; exact hY.1)
  have hc : ∀ u ∈ MonicHeights N, Y.natAbs ≤ u := by
    intro u hu
    apply Int.ofNat_le.mp
    rw [he]
    exact hY.2 ((compare_monic hN hn u).mpr ⟨u,hu,le_rfl⟩)
  exact ⟨le_antisymm hz' (hc _ hz) ▸ hz,hc⟩

lemma monic_lower (he : 0 < ε) :
    ∀ᶠ N : ℕ in targets, ∀ Y : ℤ, Feasible 1 N Y → (1-ε)*ℓ N ≤ 4*ℓ Y.natAbs := by
  filter_upwards [target_pos,disc_gap (half_pos he),
    target_log.eventually_ge_atTop (4*ℓ 5/ε)] with N hn hg h₁ Y hf
  obtain ⟨hy,c,_,hc,h⟩ := (feasible_iff (by decide : (0:ℤ)<1)).mp hf
  have hb := hg 1 c (by decide) hn (by simpa using hc)
  rw [ℓ_one,zero_add,Nat.cast_one,mul_one] at hb
  obtain ⟨b,_,h₃,h₄⟩ := h
  have hq := sq_le_sq.mpr (h₃.trans (le_abs_self Y))
  have hd : (c^2-4*(N:ℤ)).natAbs ≤ 5*Y.natAbs^2 := by
    rw [← Int.ofNat_le,Int.natCast_natAbs]
    push_cast
    rw [sq_abs]
    obtain ⟨h₅,h₆⟩ := abs_le.mp h₄
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg b]
  have hl := ℓ_mono hd
  rw [ℓ_mul (by decide) (pow_pos (Int.natAbs_pos.mpr (by omega : Y ≠ 0)) _),
    ℓ_pow,Nat.cast_ofNat] at hl
  linarith only [hb,hl,(div_le_iff₀ he).mp h₁]

lemma monic_upper (hn : 0 < N) (hy : IsLeast {y : ℤ | Feasible 1 N y} Y) :
    4*ℓ Y.natAbs ≤ ℓ 576 + ℓ N := by
  have hh : 1 ≤ Y := (to_point hy.1).1
  have hd := disc_pos (by decide : 0 < 1) hn
  let D := discPlus 1 N
  obtain ⟨h₀,h₁,h₂⟩ := above_enc hd
  have h₃ : Y ≤ above D := hy.2 (upper_test (by decide : 0 < 1) hn
    (by change (1:ℤ) ≤ above (discPlus 1 N); omega) h₂.le)
  have h₄ : (above D)^2 ≤ 4*D := by
    change 0 < D at hd
    change (above D-1)^2 ≤ D at h₁
    nlinarith [sq_nonneg (above D-2)]
  have he : Y.natAbs^4 ≤ 576*N := by
    rw [← Int.ofNat_le]
    push_cast
    rw [abs_of_pos (by omega : 0 < Y),show (4:ℕ)=2*2 by rfl,pow_mul]
    have h₅ := pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ (by omega : 0 ≤ Y) h₃ 2).trans h₄) 2
    have hu := disc_sq (by decide : 0 < 1) hn
    change D^2 ≤ _ at hu
    norm_num at hu
    linarith only [h₅,hu]
  have h := ℓ_mono he
  rw [ℓ_pow,Nat.cast_ofNat,ℓ_mul (by decide) hn] at h
  exact h

theorem factorial_monic_quadratic (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ Y : ℕ, IsLeast (MonicHeights n.factorial) Y ∧
      (n.factorial:ℝ)^((1:ℝ)/4-ε) ≤ Y ∧ (Y:ℝ) ≤ (n.factorial:ℝ)^((1:ℝ)/4+ε) ∧
      |(Y:ℝ)-Real.sqrt (discPlus 1 n.factorial:ℝ)| ≤ 2 := by
  filter_upwards [kappa_grows (by decide : 2 ≤ 2) 1,tendsto_fact.eventually (monic_lower he),
    tendsto_fact.eventually (quadratic_estimate (show (0:ℝ)<1/7 by norm_num)),
    tendsto_fact.eventually (target_log.eventually_ge_atTop (ℓ 576/ε))]
    with n hk h₁ h₂ h₃
  have hn := Nat.factorial_pos n
  obtain ⟨Y,hY,h₄⟩ := h₂ 1 (by decide) (by simp)
  have hY' : IsLeast {y : ℤ | Feasible 1 n.factorial y} Y := by simpa using hY
  have hy : 1 ≤ Y := (to_point hY'.1).1
  have hp : 0 < Y.natAbs := by omega
  have h₅ := monic_upper hn hY'
  have h₆ := h₁ Y hY'.1
  refine ⟨Y.natAbs,monic_minimum hk hn hY',?_,?_,?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow (by positivity)]
    change _ * ℓ n.factorial ≤ ℓ Y.natAbs
    linarith [mul_nonneg he.le (ℓ_nonneg n.factorial)]
  · rw [log_to_rpow hn hp]
    linarith [(div_le_iff₀ he).mp h₃,mul_nonneg he.le (ℓ_nonneg n.factorial)]
  · rw [← Int.cast_natCast (R := ℝ) Y.natAbs,Int.natAbs_of_nonneg (by omega : 0 ≤ Y)]
    simpa using h₄

end FactorialHeights.Near.Quad
