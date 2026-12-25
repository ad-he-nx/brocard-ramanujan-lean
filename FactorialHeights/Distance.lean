module

public import FactorialHeights.Window
public import FactorialHeights.Finiteness

@[expose] public section

/-! # The nearest value on each side
The upper estimate uses a crossing by adjacent integers, even without
monotonicity. The uniform lower bound comes from the minimum-height theorem. -/
noncomputable section
namespace FactorialHeights.Near
open Polynomial Filter Finset
variable {d n N : ℕ} {m s : ℤ} {P : ℤ[X]} {ε : ℝ}

def Above (P : ℤ[X]) : Prop := ∀ b : ℤ, ∃ m : ℤ, b < P.eval m
def step (P : ℤ[X]) (s : ℤ) := P.comp (X+C s) - P
def radius (d : ℕ) (ε : ℝ) (N : ℕ) : ℝ := (N:ℝ)^(1-1/(d:ℝ)+ε)

lemma kappa_grows (hd : 2 ≤ d) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, B < κ d n.factorial := by
  filter_upwards [(growth_const hd).K_error (show (0:ℝ) < 1/2 by norm_num),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (4*ℓ B)]
    with n hk hn
  by_contra! h
  have hh : K n d ≤ ℓ B := ℓ_mono h
  have ht := (abs_le.mp (hk d (by omega) le_rfl)).1
  change -(1/2*A n d) ≤ K n d - A n d at ht
  linarith only [hn,hh,ht,A_half n hd]

/-- Every polynomial below κ misses the whole window, simultaneously. -/
theorem below_minimum (hd : 2 ≤ d) (he : 0 < ε) :
    ∀ᶠ N : ℕ in targets, ∀ P : ℤ[X], P.natDegree = d → H P < κ d N →
      ∀ m : ℤ, radius d (-ε) N < (error N P m:ℝ) := by
  filter_upwards [minimum_window hd he] with N h P hp hh m
  unfold radius
  rw [← sub_eq_add_neg]
  by_contra! ha
  exact (not_le_of_gt hh) ((h _ (by positivity) le_rfl).2 ⟨P,m,hp,ha,rfl⟩)

theorem fixed_lower (hd : 2 ≤ d) (hp : P.natDegree = d) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℤ,
      radius d (-ε) n.factorial < (error n.factorial P m:ℝ) := by
  filter_upwards [tendsto_fact.eventually (below_minimum hd he),kappa_grows hd (H P)]
    with n hb hh
  exact hb P hp hh

lemma crossing (hu : Above P) (h₀ : P.eval 0 ≤ (N:ℤ)) :
    ∃ (m s : ℤ), (s=1 ∨ s= -1) ∧ P.eval m ≤ (N:ℤ) ∧ (N:ℤ) < P.eval (m+s) := by
  classical
  have hx : ∃ k : ℕ, ∃ x : ℤ, x.natAbs=k ∧ (N:ℤ) < P.eval x := by
    obtain ⟨x,h⟩ := hu N
    exact ⟨_,x,rfl,h⟩
  obtain ⟨x,hx',ht⟩ := Nat.find_spec hx
  have hne : x ≠ 0 := by rintro rfl; omega
  obtain ⟨s,hs,hsm⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ (x-s).natAbs < x.natAbs := by
    by_cases h : 0 < x
    · exact ⟨1,Or.inl rfl,by omega⟩
    · exact ⟨-1,Or.inr rfl,by omega⟩
  refine ⟨x-s,s,hs,?_,by rwa [sub_add_cancel]⟩
  by_contra! h
  exact Nat.find_min hx (hsm.trans_eq hx') ⟨x-s,rfl,h⟩

lemma step_degree (hd : 2 ≤ d) (hp : P.natDegree = d) (s : ℤ) :
    (step P s).natDegree ≤ d-1 := by
  let Q := P.comp (X+C s)
  have he : Q.natDegree = d := by rw [show Q = _ from rfl,natDegree_comp,natDegree_X_add_C,mul_one,hp]
  have hl : Q.leadingCoeff = P.leadingCoeff := by
    rw [show Q = _ from rfl,leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),leadingCoeff_X_add_C,one_pow,mul_one]
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  change (Q-P).coeff i = _
  rw [coeff_sub,sub_eq_zero]
  by_cases h : i=d
  · have h₁ : Q.coeff d = Q.leadingCoeff := by rw [← he,coeff_natDegree]
    have h₂ : P.coeff d = P.leadingCoeff := by rw [← hp,coeff_natDegree]
    rw [h,h₁,h₂,hl]
  rw [coeff_eq_zero_of_natDegree_lt (p := Q) (by omega : Q.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (p := P) (by omega : P.natDegree < i)]

def stepBound (P : ℤ[X]) (d : ℕ) (s : ℤ) := d*H (step P s) + 1

lemma step_le (hd : 2 ≤ d) (hp : P.natDegree = d) (m s : ℤ) :
    (P.eval (m+s)-P.eval m).natAbs ≤ stepBound P d s * arg m^(d-1) := by
  have he : (step P s).eval m = P.eval (m+s)-P.eval m := by simp [step,eval_comp]
  have hh := step_degree hd hp s
  rw [← he]
  exact (eval_bound _ _).trans (Nat.mul_le_mul
    ((Nat.mul_le_mul_right _ (show (step P s).natDegree+1 ≤ d by omega)).trans (Nat.le_succ _))
    (Nat.pow_le_pow_right (arg_pos m) hh))

lemma crossing_bound (hd : 2 ≤ d) (hp : P.natDegree = d)
    (hN : (4*stepBound P d s + 2*H P + 1)^d ≤ N)
    (h₁ : P.eval m ≤ (N:ℤ)) (h₂ : (N:ℤ) < P.eval (m+s)) :
    arg m ^ d ≤ 4*N := by
  let B := stepBound P d s
  by_cases hm : m.natAbs ≤ 4*B+2*H P+1
  · have harg : arg m ≤ 4*B+2*H P+1 := by unfold arg; omega
    exact (Nat.pow_le_pow_left harg _).trans (hN.trans (by omega))
  have hP := ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
  have hh := leading_dominates hP (by omega : 2*H P < m.natAbs)
  rw [hp] at hh
  have ht : 4*B*arg m^(d-1) ≤ arg m^d := by
    have hu : 4*B ≤ arg m := by unfold arg; omega
    exact (Nat.mul_le_mul_right _ hu).trans_eq
      (by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)])
  have he : (P.eval (m+s)-P.eval m).natAbs ≤ B*arg m^(d-1) := step_le hd hp m s
  rw [mul_assoc] at ht
  omega


lemma crossing_gap (hd : 2 ≤ d) (hp : P.natDegree = d) (he : 0 < ε) (s : ℤ) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℤ, P.eval m ≤ (N:ℤ) → (N:ℤ) < P.eval (m+s) →
      ((P.eval (m+s)-P.eval m).natAbs:ℝ) ≤ radius d ε N := by
  let B := stepBound P d s
  have hd0 : (0:ℝ) < d := by positivity
  have hb : 0 < B := Nat.succ_pos _
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  filter_upwards [eventually_ge_atTop ((4*B + 2*H P + 1)^d),eventually_ge_atTop 1,
    tendsto_ℓ.eventually_ge_atTop ((d*ℓ B + ((d:ℝ)-1)*ℓ 4)/(d*ε))]
    with N hn hn' hε m h₁ h₂
  have hgap := ℓ_mono (crossing_bound hd hp hn h₁ h₂)
  rw [ℓ_pow,ℓ_mul (by decide) hn'] at hgap
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr (step_le hd hp m s))
  unfold radius
  rw [log_to_rpow hn' (Nat.mul_pos hb (pow_pos (arg_pos m) _)),
    ℓ_mul hb (pow_pos (arg_pos m) _),ℓ_pow,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
  have h₃ := (div_le_iff₀ (mul_pos hd0 he)).mp hε
  apply le_of_mul_le_mul_left _ hd0
  have heq : (d:ℝ)*(1-1/d+ε) = d-1+d*ε := by field_simp
  rw [← mul_assoc,heq]
  change (d:ℝ)*(ℓ B + _) ≤ _
  linarith only [h₃,mul_le_mul_of_nonneg_left hgap (by linarith : 0 ≤ (d:ℝ)-1)]

theorem bracket_upper (hd : 2 ≤ d) (hp : P.natDegree = d) (hu : Above P) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ x y : ℤ, P.eval x ≤ (N:ℤ) ∧ (N:ℤ) < P.eval y ∧
      (error N P x:ℝ) ≤ radius d ε N ∧ (error N P y:ℝ) ≤ radius d ε N := by
  filter_upwards [crossing_gap hd hp he 1,crossing_gap hd hp he (-1),
    eventually_ge_atTop (P.eval 0).natAbs] with N h₁ h₂ hN
  obtain ⟨m,s,hs,hl,hr⟩ := crossing hu (show P.eval 0 ≤ (N:ℤ) by omega)
  have hg : ((P.eval (m+s)-P.eval m).natAbs:ℝ) ≤ radius d ε N := by
    rcases hs with rfl|rfl
    · exact h₁ m hl hr
    · exact h₂ m hl hr
  refine ⟨m,m+s,hl,hr,?_,?_⟩ <;> apply le_trans _ hg <;> apply Nat.cast_le.mpr <;>
    unfold error <;> omega

/-- Two-sided form of Theorem 1. This gives bounds for all values and
witnesses on both sides, with the *same* starting index for all three. -/
theorem factorial_distance (P : ℤ[X]) (hd : 2 ≤ P.natDegree) (hu : Above P)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∀ m : ℤ, (n.factorial:ℝ)^(1-1/(P.natDegree:ℝ)-ε) <
        (((n.factorial:ℤ)-P.eval m).natAbs:ℝ)) ∧
      ∃ x y : ℤ, P.eval x < (n.factorial:ℤ) ∧ (n.factorial:ℤ) < P.eval y ∧
        (((n.factorial:ℤ)-P.eval x).natAbs:ℝ) ≤ (n.factorial:ℝ)^(1-1/(P.natDegree:ℝ)+ε) ∧
        (((n.factorial:ℤ)-P.eval y).natAbs:ℝ) ≤ (n.factorial:ℝ)^(1-1/(P.natDegree:ℝ)+ε) := by
  have ht : Tendsto Nat.factorial atTop atTop := tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  filter_upwards [fixed_lower hd rfl he,ht.eventually (bracket_upper hd rfl hu he)]
    with n hl hb
  obtain ⟨x,y,hx,hy,h₁,h₂⟩ := hb
  have hne : P.eval x ≠ (n.factorial:ℤ) := by
    intro h
    have hh := hl x
    rw [error,h,sub_self,Int.natAbs_zero,Nat.cast_zero] at hh
    exact (not_lt_of_ge (Real.rpow_nonneg (by positivity) _)) hh
  exact ⟨hl,x,y,hx.lt_of_ne hne,hy,h₁,h₂⟩

theorem bounded_distance (P : ℤ[X]) (hu : ¬ Above P) :
    ∃ z : ℤ, (∀ m : ℤ, P.eval m ≤ P.eval z) ∧
      ∀ᶠ n : ℕ in atTop,
       (error n.factorial P z:ℤ)=(n.factorial:ℤ)-P.eval z ∧
       ∀ m : ℤ, error n.factorial P z ≤ error n.factorial P m := by
  unfold Above at hu
  push Not at hu
  obtain ⟨b,hb⟩ := hu
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := Int.exists_greatest_of_bdd (P := fun y => ∃ x : ℤ, P.eval x=y)
    ⟨b,by rintro _ ⟨x,rfl⟩; exact hb x⟩ ⟨_,0,rfl⟩
  have hh (m : ℤ) := hz _ ⟨m,rfl⟩
  refine ⟨z,hh,?_⟩
  filter_upwards [eventually_ge_atTop (P.eval z).natAbs] with n hn
  have h := hn.trans (Nat.self_le_factorial n)
  unfold error
  constructor
  · omega
  · intro m
    have := hh m
    omega
end FactorialHeights.Near
