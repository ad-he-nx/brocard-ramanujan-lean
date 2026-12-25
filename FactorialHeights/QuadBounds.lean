module

public import FactorialHeights.Quadratic
public import FactorialHeights.Distance

@[expose] public section

/-! # The size of the two discriminants

The lower bound holds for every nonzero discriminant, with a threshold
uniform over the coefficient a. -/
noncomputable section
namespace FactorialHeights.Near.Quad
open Filter Polynomial
variable {N a : ℕ} {Y c : ℤ} {ε : ℝ}

def discPlus (a N : ℕ) : ℤ := above (4*a*N)^2 - (4:ℤ)*a*N

lemma disc_pos (ha : 0 < a) (hn : 0 < N) : 0 < discPlus a N :=
  sub_pos.mpr (above_enc (by positivity : 0 < (4:ℤ)*a*N)).2.2

lemma disc_sq (ha : 0 < a) (hn : 0 < N) : discPlus a N ^ 2 ≤ 36*(a:ℤ)*N := by
  let S := (4:ℤ)*a*N
  have hs : 0 < S := by unfold S; positivity
  obtain ⟨hu,h₁,h₂⟩ := above_enc hs
  have h₃ : 2 ≤ above S := by
    by_contra! h
    have hh : above S = 1 := by omega
    rw [hh] at h₂
    norm_num at h₂
    omega
  have h₄ : above S ^ 2 - S ≤ 3*(above S-1) := by linarith
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr h₂.le) h₄ 2
  change (above S ^ 2 - S)^2 ≤ _
  have : 9*S=36*(a:ℤ)*N := by unfold S; ring
  linarith only [hh,h₁,this]

theorem disc_gap (he : 0 < ε) :
    ∀ᶠ N : ℕ in targets, ∀ (a : ℕ) (c : ℤ), 0 < a → a ≤ N → c^2 ≠ (4:ℤ)*a*N →
      (1-ε)*ℓ N ≤ ℓ a + 2*ℓ (c^2-(4:ℤ)*a*N).natAbs := by
  let η := min (ε/16) (1/4)
  have he' : 0 < η := by unfold η; positivity
  have he₁ : η ≤ ε/16 := min_le_left _ _
  have he₂ : η ≤ 1/4 := min_le_right _ _
  obtain ⟨C,hC,h⟩ := radical_separation he'
  filter_upwards [target_pos,target_large,target_radical he',
    target_log.eventually_ge_atTop ((C+ℓ 4)/η)] with N hn hl hr hB a c ha hna hc
  have hb := h _ _ hc
  have hs : ((4:ℤ)*a*N).natAbs = 4*a*N := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    rfl
  rw [Int.natAbs_pow,hs,ℓ_pow,Nat.cast_ofNat] at hb
  let M := max (2*ℓ c.natAbs) (ℓ (4*a*N))
  have hm : ℓ (4*a*N) ≤ M := le_max_right _ _
  have hm' : 2 * R (c.natAbs^2) ≤ M := (mul_le_mul_of_nonneg_left
    ((R_pow_le _ _).trans (R_le_log _)) (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_left _ _)
  have h₁ : R (4*a*N) ≤ ℓ 4 + ℓ a + R N :=
    (R_mul (by positivity) hn).trans (add_le_add
      ((R_mul (by decide) ha).trans (add_le_add (R_le_log _) (R_le_log _))) le_rfl)
  have h₂ : (1/2-η)*ℓ (4*a*N) ≤ C + ℓ 4 + ℓ a + R N + ℓ (c^2-(4:ℤ)*a*N).natAbs := by
    change (1-η)*M ≤ _ at hb
    linarith only [hb,h₁,hm', mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 1/2-η)]
  rw [ℓ_mul (by positivity) hn,ℓ_mul (by decide) ha] at h₂
  linarith only [h₂,hr,(div_le_iff₀ he').mp hB, mul_le_mul_of_nonneg_left (ℓ_mono hna) he'.le,
    mul_le_mul_of_nonneg_right he₁ hl.le, mul_nonneg (by linarith : 0 ≤ 1/2-η) (ℓ_nonneg 4),
    mul_pos he' hl]

/-- At the first discriminant above 4aN one can always reach the target. -/
lemma upper_test (ha : 0 < a) (hn : 0 < N) (hy : (a:ℤ) ≤ Y) (hd : discPlus a N ≤ Y^2) :
    Feasible a N Y :=
  (exact_quadratic (by positivity) (by positivity) _).mpr
    ⟨hy,Or.inr (near_square (by positivity) hy (above_enc (by positivity)).2.2 hd)⟩

lemma least_exists (ha : 0 < a) (hn : 0 < N) :
    ∃ Y : ℤ, IsLeast {y : ℤ | Feasible a N y} Y ∧ Y ≤ max (a:ℤ) (above (discPlus a N)) := by
  let B := max (a:ℤ) (above (discPlus a N))
  have hB : Feasible a N B := upper_test ha hn (le_max_left _ _)
    ((above_enc (disc_pos ha hn)).2.2.le.trans
      (pow_le_pow_left₀ (above_enc (disc_pos ha hn)).1.le (le_max_right _ _) _))
  obtain ⟨y,hf,hl⟩ := Int.exists_least_of_bdd (P := Feasible a N)
    ⟨a,fun _ h => (to_point h).1⟩ ⟨B,hB⟩
  exact ⟨y,⟨hf,fun _ h => hl _ h⟩,hl B hB⟩


lemma lower_log (ha : 0 < a) (hy : (a:ℤ) ≤ Y)
    (ht : Test a ((4:ℤ)*a*N) Y c) (hc : c^2 < 4*(a:ℤ)*N)
    (hg : (1-ε)*ℓ N ≤ ℓ a + 2*ℓ (c^2-(4:ℤ)*a*N).natAbs) :
    (1-ε)*ℓ N ≤ 3*ℓ a + 2*ℓ Y.natAbs + 2*ℓ 4 := by
  obtain ⟨_,b,_,_,hb⟩ := ht
  have hh : (c^2-(4:ℤ)*a*N).natAbs ≤ 4*a*Y.natAbs := by
    have hh := (abs_le.mp hb).2
    rw [← Int.ofNat_le,Int.natCast_natAbs,abs_of_neg (sub_neg.mpr hc)]
    push_cast
    rw [abs_of_pos (by omega : 0 < Y)]
    linarith [sq_nonneg b]
  have hl := ℓ_mono hh
  rw [ℓ_mul (by positivity) (Int.natAbs_pos.mpr (by omega : Y ≠ 0)),
      ℓ_mul (by decide) ha] at hl
  linarith only [hg,hl]

lemma log_fourth (ha : 0 < a) (hn : 0 < N) (hy : (a:ℤ) ≤ Y) (hd : Y^2 ≤ discPlus a N) :
    4*ℓ Y.natAbs ≤ ℓ 36 + ℓ a + ℓ N := by
  have hu : Y.natAbs^4 ≤ 36*a*N := by
    rw [← Int.ofNat_le]
    push_cast
    rw [abs_of_pos (by omega : 0 < Y),show (4:ℕ)=2*2 by rfl,pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hd 2).trans (disc_sq ha hn)
  have hl := ℓ_mono hu
  rw [ℓ_pow,Nat.cast_ofNat,ℓ_mul (by positivity) hn,ℓ_mul (by decide) ha] at hl
  exact hl

lemma lower_test (he : 0 < ε) :
    ∀ᶠ N : ℕ in targets, ∀ (a : ℕ) (Y : ℤ), 0 < a → (a:ℝ) ≤ (N:ℝ)^((1:ℝ)/7-ε) →
      Feasible a N Y → discPlus a N ≤ (Y+2*(a:ℤ))^2 := by
  filter_upwards [target_pos,target_large,disc_gap he,
    target_log.eventually_gt_atTop ((ℓ 36+4*ℓ 4)/(5*ε))] with N hn hl hg hB a Y ha ha' hf
  have hla := (log_to_rpow hn ha _).mp ha'
  have han : a ≤ N := le_of_log_le hn (by linarith [mul_pos he hl])
  have hs : 0 < (4:ℤ)*a*N := by positivity
  obtain ⟨hy,h|h⟩ := (exact_quadratic (by positivity) (by positivity) _).mp hf
  · by_contra! h'
    have h₁ := lower_log ha hy h (below_enc hs).2.1 (hg a _ ha han h.1)
    have h₂ := log_fourth ha hn hy ((pow_le_pow_left₀ (by omega : 0 ≤ Y)
      (by omega : Y ≤ Y+2*(a:ℤ)) 2).trans h'.le)
    linarith only [h₁,h₂,hla,(div_lt_iff₀ (by positivity : 0 < 5*ε)).mp hB]
  · obtain ⟨_,b,_,hb,ht⟩ := h
    have h₁ := sq_le_sq.mpr (hb.trans (le_abs_self Y))
    unfold discPlus
    linarith only [(abs_le.mp ht).1,h₁,sq_nonneg (a:ℤ)]

/-- The uniform estimate with an explicit additive error. -/
theorem quadratic_estimate (he : 0 < ε) :
    ∀ᶠ N : ℕ in targets, ∀ a : ℕ, 0 < a → (a:ℝ) ≤ (N:ℝ)^((1:ℝ)/7-ε) →
      ∃ Y : ℤ, IsLeast {y : ℤ | Feasible a N y} Y ∧
        |(Y:ℝ) - Real.sqrt (discPlus a N:ℝ)| ≤ 2*(a:ℝ) := by
  filter_upwards [target_pos,lower_test he] with N hn h a ha ha'
  obtain ⟨Y,hy,hu⟩ := least_exists ha hn
  have hf : Feasible a N Y := hy.1
  have hh := (to_point hf).1
  have hl : discPlus a N ≤ (Y+2*(a:ℤ))^2 := h a Y ha ha' hf
  refine ⟨Y,hy,abs_le.mpr ⟨?_,?_⟩⟩
  · have hb : Real.sqrt (discPlus a N:ℝ) ≤ (Y:ℝ)+2*a := by
      rw [Real.sqrt_le_iff]
      exact ⟨by exact_mod_cast (show 0 ≤ Y+2*(a:ℤ) by omega),by exact_mod_cast hl⟩
    linarith
  · have h₁ := (above_enc (disc_pos ha hn)).2.1
    have hs : (above (discPlus a N):ℝ)-1 ≤ Real.sqrt (discPlus a N:ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast h₁)
    rcases le_max_iff.mp hu with hY|hY
    · have hY' : (Y:ℝ) ≤ a := by exact_mod_cast hY
      linarith [Real.sqrt_nonneg (discPlus a N:ℝ), Nat.cast_nonneg (α := ℝ) a]
    · have hY' : (Y:ℝ) ≤ above (discPlus a N) := by exact_mod_cast hY
      linarith [show (1:ℝ) ≤ a by exact_mod_cast ha]
end FactorialHeights.Near.Quad
