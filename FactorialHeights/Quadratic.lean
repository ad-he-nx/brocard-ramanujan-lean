module

public import FactorialHeights.Neighbor

@[expose] public section

/-! # Exact minimization with prescribed quadratic leading coefficient -/

noncomputable section
namespace FactorialHeights.Near.Quad
open Polynomial
variable {a N Y m b e c : ℤ}

def Feasible (a N Y : ℤ) := ∃ (P : ℤ[X]) (m : ℤ),
  P.natDegree = 2 ∧ P.leadingCoeff = a ∧ P.eval m = N ∧
  P.coeff 1 ^ 2 ≠ 4*a*P.coeff 0 ∧ (H P:ℤ) ≤ Y

lemma abs_coeff {P : ℤ[X]} (hh : (H P:ℤ) ≤ Y) (i : ℕ) : |P.coeff i| ≤ Y := by
  rw [← Int.natCast_natAbs]
  exact (Int.ofNat_le.mpr (coeff_le P i)).trans hh

lemma disc_id (a b e m N : ℤ) (hv : a*m^2+b*m+e=N) :
    (2*a*m+b)^2-4*a*N=b^2-4*a*e := by rw [← hv]; ring

lemma of_point (ha : 0 < a) (hy : a ≤ Y) (hb : |b| ≤ Y) (he : |e| ≤ Y)
    (hv : a*m^2+b*m+e=N) (hd : b^2 ≠ 4*a*e) : Feasible a N Y := by
  let P := C a*X^2 + C b*X + C e
  have hc : ∀ i, P.coeff i = (if i=2 then a else 0) +
      (if i=1 then b else 0) + (if i=0 then e else 0) := by
    intro i
    unfold P
    rw [coeff_add,coeff_add,coeff_C_mul_X_pow,← pow_one (X:ℤ[X]),pow_one,
      coeff_C_mul,coeff_X,coeff_C]
    simp [eq_comm]
  have h₂ : P.coeff 2 = a := by simp [hc]
  have h₁ : P.coeff 1 = b := by simp [hc]
  have h₀ : P.coeff 0 = e := by simp [hc]
  have hg : P.natDegree = 2 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (h₂.symm ▸ ha.ne')
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    simp [hc,show i ≠ 2 by omega,show i ≠ 1 by omega,show i ≠ 0 by omega]
  refine ⟨P,m,hg,?_,?_,?_,?_⟩
  · rw [leadingCoeff,hg,h₂]
  · simpa [P] using hv
  · rwa [h₁,h₀]
  · have hh : H P ≤ Y.toNat := by
      apply H_le
      rw [← Int.natCast_natAbs] at he hb
      intro i
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ 2 < i by omega) with rfl|rfl|rfl|h
      · rw [h₀]; omega
      · rw [h₁]; omega
      · rw [h₂]; omega
      rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega : P.natDegree < i)]
      simp
    omega

lemma to_point (h : Feasible a N Y) :
    a ≤ Y ∧ ∃ b e m : ℤ, |b| ≤ Y ∧ |e| ≤ Y ∧ a*m^2+b*m+e=N ∧ b^2 ≠ 4*a*e := by
  obtain ⟨P,m,hg,ha,hv,hd,hh⟩ := h
  have ht : P.coeff 2 = a := by rw [← ha,leadingCoeff,hg]
  have he := abs_coeff hh 2
  rw [ht] at he
  refine ⟨(le_abs_self a).trans he,_,_,m,abs_coeff hh 1,abs_coeff hh 0,?_,hd⟩
  rw [← hv,eval_eq_sum_range,hg]
  norm_num [Finset.sum_range_succ,ht]
  ring

lemma feasible_iff (ha : 0 < a) :
    Feasible a N Y ↔ a ≤ Y ∧ ∃ c : ℤ, 0 ≤ c ∧ Test a (4*a*N) Y c := by
  constructor
  · intro h
    obtain ⟨hy,b,e,m,hb,he,hv,hd⟩ := to_point h
    have hh := disc_id a b e m N hv
    have hx : (2*a*m+b)^2 ≠ 4*a*N := by
      intro hzero
      rw [hzero,sub_self] at hh
      exact hd (sub_eq_zero.mp hh.symm)
    have h₀ : |b^2-((2*a*m+b)^2-4*a*N)| ≤ 4*a*Y := by
      rw [hh,sub_sub_cancel,abs_mul,abs_of_pos (by positivity : 0 < 4*a)]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    rcases le_total 0 (2*a*m+b) with hc|hc
    · exact ⟨hy,_,hc,hx,b,⟨m,by ring⟩,hb,h₀⟩
    · refine ⟨hy,-(2*a*m+b),neg_nonneg.mpr hc,by rwa [neg_sq],-b,
        ⟨-m,by ring⟩,by rwa [abs_neg],?_⟩
      rwa [neg_sq,neg_sq]
  · rintro ⟨hy,c,_,hne,b,⟨m,hm⟩,hb,he⟩
    let e := N-(a*m^2+b*m)
    have hv : a*m^2+b*m+e=N := by unfold e; ring
    have hc : c=2*a*m+b := by linarith
    have hh := disc_id a b e m N hv
    rw [hc,hh,sub_sub_cancel,abs_mul,abs_of_pos (by positivity : 0 < 4*a)] at he
    refine of_point ha hy hb (le_of_mul_le_mul_left he (by positivity)) hv ?_
    intro hzero
    rw [hzero,sub_self] at hh
    exact hne (hc ▸ sub_eq_zero.mp hh)

/-- The finite formula includes perfect-square targets. Both neighbors are strict. -/
theorem exact_quadratic (ha : 0 < a) (hn : 0 < N) (Y : ℤ) :
    Feasible a N Y ↔ a ≤ Y ∧
      (Test a (4*a*N) Y (below (4*a*N)) ∨ Test a (4*a*N) Y (above (4*a*N))) := by
  have hs : 0 < 4*a*N := by positivity
  rw [feasible_iff ha]
  constructor
  · rintro ⟨hy,c,hc,h⟩
    exact ⟨hy,neighbors ha hy hs hc h⟩
  · rintro ⟨hy,h|h⟩
    · exact ⟨hy,_,(below_enc hs).1,h⟩
    · exact ⟨hy,_,(above_enc hs).1.le,h⟩

end FactorialHeights.Near.Quad
