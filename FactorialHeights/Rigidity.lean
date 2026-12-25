module

public import FactorialHeights.NoCarry

@[expose] public section

/-! # Exact and shifted representations in the larger height range -/
noncomputable section
namespace FactorialHeights.Near
open Polynomial Filter
variable {d n N : ℕ} {m t h r : ℤ} {P Q : ℤ[X]} {δ : ℝ}

def denom (d : ℕ) : ℝ := 2*(d:ℝ)+1
def heightLimit (N d : ℕ) (δ : ℝ) : ℝ := (N:ℝ)^((1-δ)/denom d)
def shiftLimit (N d : ℕ) (δ : ℝ) : ℝ :=
  if d = 2 then heightLimit N d δ else (N:ℝ)^((2-δ)/denom d)

lemma denom_pos (d : ℕ) : 0 < denom d := by unfold denom; positivity

lemma height_log {x : ℕ} (hn : 0 < N) (hx : 0 < x)
    (hu : (x:ℝ) ≤ heightLimit N d δ) : denom d * ℓ x ≤ (1-δ) * ℓ N := by
  have hh := (log_to_rpow hn hx _).mp hu
  have := denom_pos d
  exact (mul_le_mul_of_nonneg_left hh this.le).trans_eq (by field_simp)

lemma shift_log (hn : 0 < N) (hδ : δ < 1)
    (hr : (r.natAbs:ℝ) ≤ shiftLimit N d δ) :
    denom d * ℓ r.natAbs ≤ ((if d=2 then (1:ℝ) else 2)-δ) * ℓ N := by
  have h := denom_pos d
  have he : 0 ≤ ((if d=2 then (1:ℝ) else 2)-δ)/denom d := by
    apply div_nonneg _ h.le
    split <;> linarith
  have hh : (r.natAbs:ℝ) ≤ (N:ℝ)^(((if d=2 then (1:ℝ) else 2)-δ)/denom d) := by
    unfold shiftLimit heightLimit at hr
    split_ifs at * <;> exact hr
  exact (mul_le_mul_of_nonneg_left (log_le_of_rpow hn he hh) h.le).trans_eq (by field_simp)

def inputCost (d : ℕ) : ℝ :=
  denom d * (ℓ 2 + ℓ (d+1) + d*(ℓ 2 + ℓ (cost d)))

lemma input_at (hd : 2 ≤ d) (hδ : 0 < δ) (hl : 0 < ℓ N) (hs : inputCost d < δ * ℓ N) :
    ∀ (P : ℤ[X]) (m r : ℤ), P.natDegree = d → P.eval m = (N:ℤ)+r →
      denom d * ℓ (H P) ≤ (1-δ)*ℓ N → denom d * ℓ r.natAbs ≤ (2-δ)*ℓ N →
      cost d * H P^2 < m.natAbs ∧ 2*r.natAbs < m.natAbs := by
  let c := ℓ 2 + ℓ (cost d)
  have hc : ℓ 2 ≤ c := le_add_of_nonneg_right (ℓ_nonneg _)
  have hc' : ℓ (cost d) ≤ c := le_add_of_nonneg_left (ℓ_nonneg _)
  have hc0 := (ℓ_nonneg _).trans hc
  have hd0 : (0:ℝ) ≤ d := by positivity
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd' := denom_pos d
  intro P m r hp hv hu hr
  have hC : denom d * (ℓ 2 + ℓ (d+1) + d*c) < δ * ℓ N := hs
  have hP := ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
  have he : ℓ N ≤ ℓ 2 + max (ℓ (d+1)+ℓ (H P)+d*ℓ (arg m)) (ℓ r.natAbs) := by
    have hh := Int.natAbs_sub_le (P.eval m) r
    rw [hv,add_sub_cancel_right,Int.natAbs_natCast,← hv] at hh
    have hv' := eval_log hP m
    unfold μ at hv'
    rw [hp] at hv'
    exact (ℓ_mono hh).trans (log_add.trans (add_le_add le_rfl (max_le_max hv' le_rfl)))
  have ht : denom d*c+(2-δ)*ℓ N < denom d * ℓ (arg m) := by
    by_contra! h
    rcases le_total (ℓ r.natAbs) (ℓ (d+1)+ℓ (H P)+d*ℓ (arg m)) with h₁|h₁
    · rw [max_eq_left h₁] at he
      have hh := mul_le_mul_of_nonneg_left he hd'.le
      have hi := mul_le_mul_of_nonneg_left h hd0
      unfold denom at hh hi hC hu
      linarith only [hh,hi,hC,hu,mul_nonneg hd0 (mul_pos hδ hl).le]
    · rw [max_eq_right h₁] at he
      have hh := mul_le_mul_of_nonneg_left he hd'.le
      have hi := mul_nonneg hd'.le (add_nonneg (ℓ_nonneg (d+1)) (mul_nonneg hd0 hc0))
      unfold denom at hh hi hC hr
      linarith only [hh,hr,hC,hi,mul_le_mul_of_nonneg_right hd2 hl.le,hl]
  have larger (x : ℕ) (hx : denom d*ℓ x ≤ denom d*c+(2-δ)*ℓ N) :
      x < m.natAbs := by
    have hx' : x < arg m := by
      by_contra! h
      exact (not_le_of_gt (hx.trans_lt ht)) (mul_le_mul_of_nonneg_left (ℓ_mono h) hd'.le)
    by_cases hz : 1 ≤ m.natAbs
    · rwa [arg,max_eq_right hz] at hx'
    have h₀ : arg m = 1 := by unfold arg; omega
    rw [h₀,ℓ_one,mul_zero] at ht
    have h₁ := mul_nonneg hd'.le (ℓ_nonneg r.natAbs)
    linarith only [hr,ht,h₁,mul_nonneg hd'.le hc0]
  constructor
  · apply larger
    have hx := log_mul_le (cost d) (H P^2)
    rw [ℓ_pow,Nat.cast_ofNat] at hx
    linarith only [mul_le_mul_of_nonneg_left hx hd'.le,hu,mul_pos hδ hl,
      mul_le_mul_of_nonneg_left hc' hd'.le]
  · apply larger
    linarith only [mul_le_mul_of_nonneg_left (log_mul_le 2 r.natAbs) hd'.le,
      mul_le_mul_of_nonneg_left hc hd'.le,hr]


lemma input_large (hd : 2 ≤ d) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in targets, ∀ (P : ℤ[X]) (m r : ℤ), P.natDegree = d → P.eval m = (N:ℤ)+r →
      denom d * ℓ (H P) ≤ (1-δ)*ℓ N → denom d * ℓ r.natAbs ≤ (2-δ)*ℓ N →
      cost d * H P^2 < m.natAbs ∧ 2*r.natAbs < m.natAbs := by
  filter_upwards [target_large,target_log.eventually_gt_atTop (inputCost d/δ)] with N hl hs
  exact input_at hd hδ hl (((div_lt_iff₀ hδ).mp hs).trans_eq (mul_comm _ _))

lemma frame_of_shift (hd : 2 ≤ d) (hp : P.natDegree = d)
    (ht : t ≠ 0) (hm : t*m+h=core d N) (he : P = base N d t h + C r) :
    Frame N d P m t h := by
  refine ⟨ht,hm,?_,?_⟩
  · have htop : P.coeff d = P.leadingCoeff := by rw [← hp,coeff_natDegree]
    rw [← htop,he,coeff_add,coeff_C,ite_eq_right (by omega),add_zero,
      base,coeff_C_mul,binomial_coeff _ _ _ _ le_rfl]
    simp
  · have hc : d.choose (d-1) = d := by
      rw [Nat.choose_symm (by omega : 1 ≤ d),Nat.choose_one_right]
    rw [he,coeff_add,coeff_C,ite_eq_right (by omega),add_zero,base,coeff_C_mul,
      binomial_coeff _ _ _ _ (by omega),hc,show d-(d-1)=1 by omega,pow_one]
    ring

private lemma enough (hd : 2 ≤ d) (hδ : 0 < δ) (hl : 0 < ℓ N)
    (hu : denom d*ℓ (H P) ≤ (1-δ)*ℓ N)
    (hr : denom d*ℓ r.natAbs ≤ ((if d=2 then (1:ℝ) else 2)-δ) * ℓ N) :
    d*ℓ r.natAbs+(2*(d:ℝ)-1)*ℓ (H P) ≤ ((d:ℝ)-1-δ)*ℓ N := by
  by_cases h : d=2
  · subst d
    norm_num [denom] at hu hr ⊢
    linarith
  have hd3 : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
  rw [ite_eq_right h] at hr
  apply le_of_mul_le_mul_left _ (denom_pos d)
  have he := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (d:ℝ))
  have hu' := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 2*(d:ℝ)-1)
  unfold denom at he hu' ⊢
  linarith only [he,hu',
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ (d:ℝ))
      (by linarith : 0 ≤ 2*(d:ℝ)-5)) hl.le,
    mul_nonneg (by linarith : 0 ≤ (d:ℝ)-2) (mul_pos hδ hl).le]

def RigidAt (N d : ℕ) (δ : ℝ) : Prop :=
  ∀ (P : ℤ[X]) (m r : ℤ), P.natDegree = d →
      (H P:ℝ) ≤ heightLimit N d δ → (r.natAbs:ℝ) ≤ shiftLimit N d δ →
      (P.eval m = (N:ℤ)+r ↔ ∃! z : ℤ × ℤ,
        z.1 ≠ 0 ∧ z.1*m + z.2 = core d N ∧ P = base N d z.1 z.2 + C r)

def CenterAt (N d : ℕ) (δ : ℝ) : Prop :=
  ∀ (P : ℤ[X]) (m : ℤ), P.natDegree = d →
      (2*(d:ℝ)+1)*ℓ (H P) ≤ (1-δ)*ℓ N →
      d*ℓ (error N P m)+(2*(d:ℝ)-1)*ℓ (H P) ≤ ((d:ℝ)-1-δ)*ℓ N →
      Centered N d P m

lemma rigid_at (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ < 1)
    (hn : 0 < N) (hl : 0 < ℓ N) (hc : CenterAt N d δ) (hs : inputCost d < δ*ℓ N) :
    RigidAt N d δ := by
  have hm := input_at hd hδ hl hs
  intro P m r hp hh hr
  constructor
  · intro hv
    have hu := height_log hn (H_pos (ne_zero_of_natDegree_gt
      (by omega : 0 < P.natDegree))) hh
    have he := shift_log hn hδ' hr
    have h₁ : denom d * ℓ r.natAbs ≤ (2-δ)*ℓ N := by
      split_ifs at he <;> linarith
    have hk := enough hd hδ hl hu he
    have he' : error N P m = r.natAbs := by simp [error,hv]
    rw [← he'] at hk
    obtain ⟨t,h,f⟩ := (hc P m hp hu hk).frame hd hp hn
    obtain ⟨h₂,h₃⟩ := hm P m r hp hv hu h₁
    refine ⟨(t,h),⟨f.nz,f.arg_eq,f.rigid hd hp hn hv h₂ h₃⟩,?_⟩
    rintro ⟨s,k⟩ ⟨hs,hk',hs'⟩
    have g : Frame N d P m s k := frame_of_shift hd hp hs hk' hs'
    exact Prod.ext (g.unique f hd).1 (g.unique f hd).2
  · rintro ⟨z,⟨_,hz,he⟩,_⟩
    rw [he,eval_add,eval_C,base_eval hn hz]

/-- Every solution in the larger box is a translated power plus the shift.
The sign is incorporated into the nonzero integer z.1. -/
theorem rigidity (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ N : ℕ in targets, ∀ (P : ℤ[X]) (m r : ℤ), P.natDegree = d →
      (H P:ℝ) ≤ heightLimit N d δ → (r.natAbs:ℝ) ≤ shiftLimit N d δ →
      (P.eval m = (N:ℤ)+r ↔ ∃! z : ℤ × ℤ,
        z.1 ≠ 0 ∧ z.1*m + z.2 = core d N ∧ P = base N d z.1 z.2 + C r) := by
  filter_upwards [target_pos,target_large,centered_of_bounds hd hδ,
    target_log.eventually_gt_atTop (inputCost d/δ)] with N hn hl hc hs
  exact rigid_at hd hδ hδ' hn hl hc (((div_lt_iff₀ hδ).mp hs).trans_eq (mul_comm _ _))

theorem factorial_rigidity (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : ℤ[X]) (m r : ℤ), P.natDegree = d →
      (H P:ℝ) ≤ heightLimit n.factorial d δ → (r.natAbs:ℝ) ≤ shiftLimit n.factorial d δ →
      (P.eval m = (n.factorial:ℤ)+r ↔ ∃! z : ℤ × ℤ,
        z.1 ≠ 0 ∧ z.1*m + z.2 = core d n.factorial ∧
        P = C (κ d n.factorial:ℤ)*(C z.1*X+C z.2)^d + C r) :=
  tendsto_fact.eventually (rigidity hd hδ hδ')
end FactorialHeights.Near
