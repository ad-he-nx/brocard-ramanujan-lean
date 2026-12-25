module

public import FactorialHeights.Rigidity

@[expose] public section

/-! # The minimum height for a shift of the target -/
noncomputable section
namespace FactorialHeights.Near
open Polynomial Finset Filter
variable {d n N i j : ℕ} {m t h r : ℤ} {P : ℤ[X]} {δ : ℝ}

def profile (d j : ℕ) := (Icc 1 d).sup (fun i => d.choose i * j^(d-i))

def price (N d : ℕ) (r h : ℤ) := max (κ d N * profile d h.natAbs) ((κ d N:ℤ)*h^d+r).natAbs

def shiftedHeights (N d : ℕ) (r : ℤ) :=
  {u : ℕ | ∃ (P : ℤ[X]) (m : ℤ), P.natDegree = d ∧ P.eval m = (N:ℤ)+r ∧ H P=u}

lemma profile_le {B k : ℕ} :
    k * profile d j ≤ B ↔ ∀ i, 1 ≤ i → i ≤ d → k * (d.choose i * j^(d-i)) ≤ B := by
  constructor
  · intro h i hi hig
    exact (Nat.mul_le_mul_left k (le_sup (s := Icc 1 d)
      (f := fun i => d.choose i*j^(d-i)) (mem_Icc.mpr ⟨hi,hig⟩))).trans h
  · intro h
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp
    rw [mul_comm, ← Nat.le_div_iff_mul_le hk,profile,Finset.sup_le_iff]
    intro i hi
    rw [Nat.le_div_iff_mul_le hk,mul_comm]
    exact h i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

lemma profile_one (hd : 1 ≤ d) (j : ℕ) : 1 ≤ profile d j := by
  have hh := le_sup (s := Icc 1 d) (f := fun i => d.choose i*j^(d-i))
    (mem_Icc.mpr ⟨hd,le_rfl⟩)
  simpa [profile] using hh

lemma profile_zero (hd : 1 ≤ d) : profile d 0 = 1 := by
  apply le_antisymm _ (profile_one hd _)
  rw [profile,Finset.sup_le_iff]
  intro i hi
  have hh := (mem_Icc.mp hi).2
  rcases Nat.eq_or_lt_of_le hh with rfl|h
  · simp
  · simp [zero_pow (by omega : d-i ≠ 0)]

lemma base_degree (ht : t ≠ 0) (N d : ℕ) : (base N d t h).natDegree = d := by
  let f : Line := ⟨t,h,ht⟩
  change (C (κ d N:ℤ) * f.poly^d).natDegree = d
  rw [natDegree_mul (C_ne_zero.mpr (by exact_mod_cast (κ_pos _ _).ne'))
      (pow_ne_zero _ f.poly_ne),natDegree_C,natDegree_pow,f.degree_poly,mul_one,zero_add]

lemma shifted_degree (hd : 2 ≤ d) (ht : t ≠ 0) (N : ℕ) (r h : ℤ) :
    (base N d t h + C r).natDegree = d := by
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,base_degree ht]; omega),
      base_degree ht]

lemma shifted_constant (N d : ℕ) (t h r : ℤ) :
    (base N d t h + C r).coeff 0 = (κ d N:ℤ)*h^d+r := by
  rw [coeff_zero_eq_eval_zero]
  simp [base]

lemma price_le (ht : t ≠ 0) (N d : ℕ) (h r : ℤ) :
    price N d r h ≤ H (base N d t h + C r) := by
  apply max_le
  · rw [profile_le]
    intro i hi hid
    have hc := coeff_le (base N d t h+C r) i
    rw [coeff_add,coeff_C,ite_eq_right (by omega),add_zero,base_coeff hid] at hc
    apply le_trans _ hc
    apply Nat.mul_le_mul_left
    rw [mul_comm (d.choose _)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (pow_pos (Int.natAbs_pos.mpr ht) _))
  · simpa only [shifted_constant] using (coeff_le (base N d t h + C r) 0)

lemma unit_price (hd : 2 ≤ d) (N : ℕ) (h r : ℤ) :
    H (base N d 1 h + C r) = price N d r h := by
  apply le_antisymm _ (price_le (by decide : (1:ℤ) ≠ 0) _ _ _ _)
  apply H_le
  intro i
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · rw [shifted_constant]
    exact le_max_right _ _
  by_cases hid : i ≤ d
  · rw [coeff_add,coeff_C,ite_eq_right (by omega),add_zero,base_coeff hid,
      Int.natAbs_one,one_pow,one_mul,mul_comm _ (d.choose i)]
    exact (profile_le.mp (le_max_left _ _ : κ d N*profile d h.natAbs ≤ price N d r h)) i hi hid
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [shifted_degree hd one_ne_zero]; omega)]
    simp

lemma price_mem (hd : 2 ≤ d) (hn : 0 < N) (r h : ℤ) :
    price N d r h ∈ shiftedHeights N d r :=
  ⟨_,(core d N:ℤ)-h,shifted_degree hd one_ne_zero N r h,
    by rw [eval_add,eval_C,base_eval hn (by ring)],unit_price hd N h r⟩

lemma price_zero (hd : 2 ≤ d) (N : ℕ) (r : ℤ) :
    price N d r 0 = max (κ d N) r.natAbs := by
  rw [price,Int.natAbs_zero,profile_zero (by omega),mul_one,
    zero_pow (by omega : d ≠ 0),mul_zero,zero_add]

lemma kappa_limit (hd : 2 ≤ d) (hδ : δ < 1) :
    ∀ᶠ N : ℕ in targets, (κ d N:ℝ) ≤ heightLimit N d δ := by
  filter_upwards [target_pos,target_kappa hd (div_pos (sub_pos.mpr hδ) (denom_pos d))]
    with N hn hk
  exact (log_to_rpow hn (κ_pos _ _) _).mpr hk

lemma limits (hn : 0 < N) (δ : ℝ) (d : ℕ) : heightLimit N d δ ≤ shiftLimit N d δ := by
  unfold shiftLimit
  split
  · exact le_rfl
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (div_le_div_of_nonneg_right (by linarith) (denom_pos _).le)

theorem shift_formula (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ N : ℕ in targets, ∀ r : ℤ, (r.natAbs:ℝ) ≤ shiftLimit N d δ →
      (∃ h : ℤ, (price N d r h:ℝ) ≤ heightLimit N d δ) →
      IsLeast (shiftedHeights N d r) (sInf (Set.range (price N d r))) := by
  filter_upwards [target_pos,rigidity hd hδ hδ'] with N hn hrig r hr hsmall
  let S := Set.range (price N d r)
  have he : sInf S ∈ S := Nat.sInf_mem (Set.range_nonempty _)
  obtain ⟨h,hh⟩ := he
  constructor
  · rw [← hh]
    exact price_mem hd hn _ _
  · rintro _ ⟨P,m,hp,hv,rfl⟩
    by_cases h : (H P:ℝ) ≤ heightLimit N d δ
    · obtain ⟨z,⟨ht,_,hz⟩,_⟩ := (hrig P m r hp h hr).mp hv
      rw [hz]
      exact (Nat.sInf_le (Set.mem_range_self z.2)).trans (price_le ht N d z.2 r)
    · obtain ⟨h₀,h₁⟩ := hsmall
      exact (Nat.sInf_le (Set.mem_range_self h₀)).trans (Nat.cast_le.mp
        (h₁.trans (le_of_not_ge h)))

theorem shifted_minimum (hd : 2 ≤ d) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ N : ℕ in targets, ∀ r : ℤ, (r.natAbs:ℝ) ≤ heightLimit N d δ →
      IsLeast (shiftedHeights N d r) (sInf (Set.range (price N d r))) := by
  filter_upwards [target_pos,kappa_limit hd hδ',shift_formula hd hδ hδ']
    with N hn hk h r hr
  apply h r (hr.trans (limits hn _ _))
  exact ⟨0,by rw [price_zero hd,Nat.cast_max]; exact max_le hk hr⟩

end FactorialHeights.Near
