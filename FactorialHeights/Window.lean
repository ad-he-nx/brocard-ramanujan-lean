module

public import FactorialHeights.Targets

@[expose] public section

/-! # The entire set of minimizing pairs in the approximation window

A digit vector is written as an integer polynomial of degree at most d-2.
The involution X ↦ -X pairs the solutions. -/

noncomputable section
namespace FactorialHeights.Near
open Polynomial Filter Finset
variable {d n N : ℕ} {m t : ℤ} {P Q : ℤ[X]}

def twist (t : ℤ) (P : ℤ[X]) := P.comp (C t * X)
def digits (N d : ℕ) (Q : ℤ[X]) := Q.natDegree ≤ d-2 ∧ H Q ≤ κ d N
def model (N d : ℕ) (t : ℤ) (Q : ℤ[X]) :=
  twist t (C (κ d N:ℤ)*X^d + Q)

lemma sign_sq (ht : t.natAbs = 1) : t*t=1 := by
  rcases Int.natAbs_eq_iff.mp ht with h|h <;> simp [h]

lemma twist_coeff (P : ℤ[X]) (t : ℤ) (i : ℕ) :
    (twist t P).coeff i = P.coeff i * t^i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [twist,add_comp,coeff_add,add_mul] at hp hq ⊢
    rw [hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,twist,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← C_pow,
      ← mul_assoc,← C_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

lemma twist_twice (ht : t.natAbs = 1) (P : ℤ[X]) : twist t (twist t P) = P := by
  ext i
  rw [twist_coeff,twist_coeff,mul_assoc,← mul_pow,sign_sq ht,one_pow,mul_one]

lemma twist_abs (ht : t.natAbs = 1) (P : ℤ[X]) (i : ℕ) :
    ((twist t P).coeff i).natAbs = (P.coeff i).natAbs := by
  rw [twist_coeff,Int.natAbs_mul,Int.natAbs_pow,ht,one_pow,mul_one]

lemma model_specs (hd : 2 ≤ d) (hn : 0 < N) (ht : t.natAbs = 1) (hq : digits N d Q) :
    (model N d t Q).natDegree = d ∧ H (model N d t Q) = κ d N ∧
    (model N d t Q).eval (t*core d N) = (N:ℤ) + Q.eval (core d N:ℤ) := by
  have hh := hq.1
  have htop : ((model N d t Q).coeff d).natAbs = κ d N := by
    rw [model,twist_abs ht,coeff_add,coeff_C_mul_X_pow,ite_eq_left rfl,
      coeff_eq_zero_of_natDegree_lt (p := Q) (by omega : Q.natDegree < d),
      add_zero,Int.natAbs_natCast]
  have hz : (model N d t Q).coeff d ≠ 0 :=
    Int.natAbs_pos.mp (htop.symm ▸ κ_pos d N)
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ hz,
    le_antisymm (H_le ?_) (htop.symm.le.trans (coeff_le _ d)),?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [model,twist_coeff,coeff_add,coeff_C_mul_X_pow,ite_eq_right (by omega),
      coeff_eq_zero_of_natDegree_lt (p := Q) (by omega : Q.natDegree < i),
      add_zero,zero_mul]
  · intro i
    by_cases h : i=d
    · exact h ▸ htop.le
    rw [model,twist_abs ht,coeff_add,coeff_C_mul_X_pow,ite_eq_right (by exact h),zero_add]
    exact (coeff_le _ _).trans hq.2
  · rw [model,twist,eval_comp,eval_mul,eval_C,eval_X,← mul_assoc,sign_sq ht,one_mul,
      eval_add,eval_mul,eval_C,eval_pow,eval_X,core_identity d hn]

lemma model_of_min (hd : 2 ≤ d) (hp : P.natDegree = d) (hn : 0 < N)
    (hc : Centered N d P m) (hh : H P ≤ κ d N) :
    ∃ (t : ℤ) (Q : ℤ[X]), t.natAbs = 1 ∧ digits N d Q ∧
      m = t * core d N ∧ P = model N d t Q := by
  obtain ⟨t,h,f⟩ := hc.frame hd hp hn
  obtain ⟨_,ht,rfl⟩ := f.minimal hd hh
  let Q := twist t P - C (κ d N:ℤ)*X^d
  have ht' : (twist t P).coeff d = (κ d N:ℤ) := by
    have ha : P.coeff d = P.leadingCoeff := by rw [← hp,coeff_natDegree]
    rw [twist_coeff,ha,f.first,mul_assoc,← mul_pow,sign_sq ht,one_pow,mul_one]
  have h₀ : Q.coeff d = 0 := by
    simp [Q,ht']
  refine ⟨t,Q,ht,⟨?_,?_⟩,?_,?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    by_cases h : i=d
    · exact h ▸ h₀
    unfold Q
    rw [coeff_sub,coeff_C_mul_X_pow,ite_eq_right (by exact h),sub_zero,twist_coeff]
    rcases (show i=d-1 ∨ d < i by omega) with he|he
    · rw [he,f.second,mul_zero,zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega : P.natDegree < i),zero_mul]
  · apply H_le
    intro i
    by_cases h : i=d
    · rw [h,h₀,Int.natAbs_zero]
      exact Nat.zero_le _
    unfold Q
    rw [coeff_sub,coeff_C_mul_X_pow,ite_eq_right (by exact h),sub_zero,twist_abs ht]
    exact (coeff_le P i).trans hh
  · rw [← f.arg_eq,add_zero,← mul_assoc,sign_sq ht,one_mul]
  · unfold model Q
    rw [add_sub_cancel,twist_twice ht]

/-- At that height no two digit vectors have the same value at the core. -/
lemma unique_digits (hu : 4*κ d N < core d N) (hp : H P ≤ κ d N) (hq : H Q ≤ κ d N)
    (he : P.eval (core d N:ℤ) = Q.eval (core d N:ℤ)) : P=Q := by
  by_contra hn
  have hh : H (P-Q) ≤ 2*κ d N := by
    apply H_le
    intro i
    rw [coeff_sub,two_mul]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add
      ((coeff_le P _).trans hp) ((coeff_le Q _).trans hq))
  have hm : 2*H (P-Q) < (core d N:ℤ).natAbs := by rw [Int.natAbs_natCast]; omega
  exact (leading_log (sub_ne_zero.mpr hn) hm).1 (by rw [eval_sub,he,sub_self])

lemma core_large (hd : 2 ≤ d) : ∀ᶠ N : ℕ in targets, 4*κ d N < core d N := by
  have hd0 : (0:ℝ) < d := by positivity
  filter_upwards [target_pos,target_kappa hd (show 0 < (1:ℝ)/(2*(d+1)) by positivity),
    target_log.eventually_gt_atTop (2*d*ℓ 4)] with N hn hk hl
  have he := congrArg ℓ (κ_mul_core_pow d hn.ne')
  rw [ℓ_mul (κ_pos _ _) (pow_pos (core_pos _ _) _), ℓ_pow] at he
  have hk' : (2*((d:ℝ)+1))*ℓ (κ d N) ≤ ℓ N :=
    (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2*((d:ℝ)+1))).trans_eq (by field_simp)
  by_contra! h
  have hh := ℓ_mono h
  rw [ℓ_mul (by decide) (κ_pos _ _)] at hh
  linarith only [he,hl,hk',mul_le_mul_of_nonneg_left hh hd0.le]


/-- Height values occurring within a real window. -/
def heights (N d : ℕ) (T : ℝ) : Set ℕ :=
  {u | ∃ (P : ℤ[X]) (m : ℤ), P.natDegree = d ∧ (error N P m:ℝ) ≤ T ∧ H P = u}

/-- The pairs with the specified signed error and height κ. -/
def solutions (N d : ℕ) (r : ℤ) : Set (ℤ[X] × ℤ) :=
  {p | p.1.natDegree = d ∧ H p.1 = κ d N ∧ p.1.eval p.2 = (N:ℤ)+r}

def pair (N d : ℕ) (t : ℤ) (Q : ℤ[X]) : ℤ[X] × ℤ := (model N d t Q,t*core d N)

def Within (N d : ℕ) (T : ℝ) : Prop :=
  ∀ (P : ℤ[X]) (m : ℤ), P.natDegree = d → H P ≤ κ d N →
    (error N P m:ℝ) ≤ T → Centered N d P m

lemma minimum_at (hd : 2 ≤ d) (hn : 0 < N) {T : ℝ} (ht : 0 ≤ T) (hc : Within N d T) :
    IsLeast (heights N d T) (κ d N) := by
  constructor
  · have hq : digits N d 0 := by simp [digits,H]
    obtain ⟨hp,hh,hv⟩ := model_specs hd hn (show (1:ℤ).natAbs = 1 by rfl) hq
    refine ⟨_,(1:ℤ)*core d N,hp,?_,hh⟩
    rw [error,hv,eval_zero,add_zero,sub_self,Int.natAbs_zero,Nat.cast_zero]
    exact ht
  · rintro _ ⟨P,m,hp,ha,rfl⟩
    by_cases hh : H P ≤ κ d N
    · obtain ⟨_,_,f⟩ := (hc P m hp hh ha).frame hd hp hn
      exact (f.minimal hd hh).1.ge
    exact le_of_not_ge hh

theorem minimum_window (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in targets, ∀ T : ℝ, 0 ≤ T → T ≤ (N:ℝ)^(1-1/(d:ℝ)-ε) →
      IsLeast (heights N d T) (κ d N) := by
  filter_upwards [target_pos,window_centered hd he] with N hn hc T ht hT
  exact minimum_at hd hn ht (fun P m hp hh ha => hc P m hp hh (ha.trans hT))

def PairsAt (N d : ℕ) (T : ℝ) : Prop :=
  ∀ r : ℤ, (r.natAbs:ℝ) ≤ T →
      ∀ p : ℤ[X] × ℤ, p ∈ solutions N d r ↔
        ∃ (t : ℤ) (Q : ℤ[X]), t.natAbs = 1 ∧ digits N d Q ∧
          Q.eval (core d N:ℤ) = r ∧ p = pair N d t Q

lemma pairs_at (hd : 2 ≤ d) (hn : 0 < N) {T : ℝ} (hc : Within N d T) :
    PairsAt N d T := by
  intro r hr p
  rcases p with ⟨P,m⟩
  change (P.natDegree = d ∧ H P = κ d N ∧ P.eval m = (N:ℤ)+r) ↔ _
  constructor
  · rintro ⟨hp,hh,hv⟩
    have he' : error N P m = r.natAbs := by simp [error,hv]
    obtain ⟨t,Q,ht,hq,rfl,rfl⟩ := model_of_min hd hp hn
      (hc P m hp hh.le (he'.symm ▸ hr)) hh.le
    rw [(model_specs hd hn ht hq).2.2] at hv
    exact ⟨t,Q,ht,hq,add_left_cancel hv,rfl⟩
  · rintro ⟨t,Q,ht,hq,rfl,hp⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    exact model_specs hd hn ht hq

theorem window_pairs (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in targets, ∀ r : ℤ, (r.natAbs:ℝ) ≤ (N:ℝ)^(1-1/(d:ℝ)-ε) →
      ∀ p : ℤ[X] × ℤ, p ∈ solutions N d r ↔
        ∃ (t : ℤ) (Q : ℤ[X]), t.natAbs = 1 ∧ digits N d Q ∧
          Q.eval (core d N:ℤ) = r ∧ p = pair N d t Q := by
  filter_upwards [target_pos,window_centered hd he] with N hn hc
  exact pairs_at hd hn hc

def TwoAt (N d : ℕ) (T : ℝ) : Prop :=
  ∀ r : ℤ, (r.natAbs:ℝ) ≤ T →
      (solutions N d r).Nonempty → (solutions N d r).ncard = 2

lemma two_at {T : ℝ} (hu : 4*κ d N < core d N) (hb : PairsAt N d T) :
    TwoAt N d T := by
  intro r hr hne
  obtain ⟨p,hp⟩ := hne
  obtain ⟨_,Q,_,hq,hv,_⟩ := (hb r hr p).mp hp
  apply Set.ncard_eq_two.mpr
  refine ⟨pair N d 1 Q,pair N d (-1) Q,?_,?_⟩
  · intro h
    have heq := congrArg Prod.snd h
    simp [pair] at heq
    have := core_pos d N
    omega
  · ext x
    rw [hb r hr,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨t,U,ht,hu',hv',rfl⟩
      have hh := unique_digits hu hu'.2 hq.2 (hv'.trans hv.symm)
      subst U
      rcases Int.natAbs_eq_iff.mp ht with h|h <;> simp [h]
    · rintro (rfl|rfl)
      · exact ⟨1,Q,rfl,hq,hv,rfl⟩
      · exact ⟨-1,Q,rfl,hq,hv,rfl⟩

theorem two_per_error (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in targets, ∀ r : ℤ, (r.natAbs:ℝ) ≤ (N:ℝ)^(1-1/(d:ℝ)-ε) →
      (solutions N d r).Nonempty → (solutions N d r).ncard = 2 := by
  filter_upwards [core_large hd,window_pairs hd he] with N hu hb
  exact two_at hu hb

/-- The factorial instance, simultaneously for every allowed T. -/
theorem factorial_minimum (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → T ≤ (n.factorial:ℝ)^(1-1/(d:ℝ)-ε) →
      IsLeast (heights n.factorial d T) (κ d n.factorial) :=
  tendsto_fact.eventually (minimum_window hd he)
end FactorialHeights.Near
