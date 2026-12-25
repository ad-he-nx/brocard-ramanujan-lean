module

public import FactorialHeights.Window

@[expose] public section

/-! # A nonconstant remainder cannot give a small shift
The binomial coefficients below the first differing coefficient are
controlled by that coefficient and the original height. -/
noncomputable section
namespace FactorialHeights.Near
open Polynomial Finset Filter
variable {d n N i j : ℕ} {a b m t h r : ℤ} {P Q : ℤ[X]}

def base (N d : ℕ) (t h : ℤ) := C (κ d N:ℤ) * (C t * X + C h)^d

lemma base_coeff (hi : i ≤ d) (N : ℕ) (t h : ℤ) :
    ((base N d t h).coeff i).natAbs =
      κ d N * (t.natAbs^i * h.natAbs^(d-i) * d.choose i) := by
  rw [base,coeff_C_mul,binomial_coeff _ _ _ _ hi]
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]

lemma base_eval (hn : 0 < N) (ht : t*m+h = core d N) :
    (base N d t h).eval m = (N:ℤ) := by
  rw [base,eval_mul,eval_C,eval_pow,eval_add,eval_mul,eval_C,eval_X,eval_C,ht,core_identity d hn]

lemma Frame.translation (f : Frame N d P m t h) (hd : 2 ≤ d) : h.natAbs ≤ H P := by
  have hb := coeff_le P (d-1)
  have ht := Int.natAbs_pos.mpr f.nz
  have hk := κ_pos d N
  rw [f.second,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,
    Int.natAbs_natCast,Int.natAbs_natCast] at hb
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans hb

lemma Frame.lead (f : Frame N d P m t h) :
    κ d N * t.natAbs^d ≤ H P := by
  have ha : P.leadingCoeff.natAbs ≤ H P := coeff_le P _
  rwa [f.first,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ha

lemma Frame.deg (f : Frame N d P m t h) (hd : 2 ≤ d) (hp : P.natDegree = d) :
    (P - base N d t h).natDegree ≤ d-2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_sub,sub_eq_zero,base,coeff_C_mul]
  by_cases hi' : i ≤ d
  · rw [binomial_coeff _ _ _ _ hi']
    rcases (show i=d ∨ i=d-1 by omega) with rfl|rfl
    · simp [← hp,coeff_natDegree, f.first]
    · have hch : d.choose (d-1) = d := by
        rw [Nat.choose_symm (by omega : 1 ≤ d),Nat.choose_one_right]
      rw [f.second,hch,show d-(d-1)=1 by omega,pow_one]
      ring
  · have hl : (C t * X+C h : ℤ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by rw [natDegree_C_mul_X _ f.nz,natDegree_C]; norm_num)
    rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega : P.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (p := (C t * X + C h)^d) (by
        rw [natDegree_pow]
        exact (Nat.mul_le_mul_left d hl).trans_lt (by simpa using Nat.lt_of_not_ge hi')),
      mul_zero]

lemma base_below (ht : t ≠ 0) (hij : i ≤ j) (hj : j ≤ d) (N : ℕ) (h : ℤ) :
    ((base N d t h).coeff i).natAbs ≤
      2^d * h.natAbs^(j-i) * ((base N d t h).coeff j).natAbs := by
  rw [base_coeff (hij.trans hj),base_coeff hj,show d-i = d-j+(j-i) by omega,pow_add]
  calc
    _ ≤ κ d N * (t.natAbs^j * (h.natAbs^(d-j) * h.natAbs^(j-i)) *
        (2^d * d.choose j)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Int.natAbs_pos.mpr ht) hij))
        ((Nat.choose_le_two_pow _ _).trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos hj))))
    _ = _ := by ring

/-- Bound every term below a nonzero jth coefficient of Q = P - base. -/
lemma below_term (f : Frame N d P m t h) (hd : 2 ≤ d) (hi : i < j) (hj : j ≤ d)
    (hQ : Q = P - base N d t h) (hq : 0 < (Q.coeff j).natAbs)
    (hm : H P ≤ m.natAbs) :
    (Q.coeff i * m^i).natAbs ≤
    (1+2*2^d) * H P^2 * (Q.coeff j).natAbs * m.natAbs^(j-1) := by
  let B := base N d t h
  let q := (Q.coeff j).natAbs
  let u := H P
  have hu : 0 < u := (Nat.mul_pos (κ_pos _ _) (pow_pos (Int.natAbs_pos.mpr f.nz) d)).trans_le f.lead
  have hq' : 0 < q := hq
  have hb : (B.coeff j).natAbs ≤ 2*u*q := by
    have he : B.coeff j = P.coeff j-Q.coeff j := by rw [hQ,coeff_sub,sub_sub_cancel]
    rw [he]
    apply (Int.natAbs_sub_le _ _).trans
    have h₁ : (P.coeff j).natAbs ≤ u*q := (coeff_le P j).trans (Nat.le_mul_of_pos_right _ hq')
    have h₂ : (Q.coeff j).natAbs ≤ u*q := Nat.le_mul_of_pos_left _ hu
    exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)
  have hu' : h.natAbs^(j-i) * m.natAbs^i ≤ u*m.natAbs^(j-1) := by
    rw [show j-i=j-1-i+1 by omega,pow_succ',mul_assoc]
    exact Nat.mul_le_mul (f.translation hd)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ((f.translation hd).trans hm) _)).trans_eq
        (by rw [← pow_add,Nat.sub_add_cancel (by omega : i ≤ j-1)]))
  have hi' : (P.coeff i).natAbs * m.natAbs^i ≤ u^2*q*m.natAbs^(j-1) := by
    have hk : u ≤ u^2*q :=
      (Nat.le_self_pow (by decide : 2 ≠ 0) u).trans (Nat.le_mul_of_pos_right _ hq')
    exact Nat.mul_le_mul ((coeff_le P _).trans hk)
      (Nat.pow_le_pow_right (hu.trans_le hm) (by omega))
  have hb' : (B.coeff i).natAbs * m.natAbs^i ≤ 2*2^d*u^2*q*m.natAbs^(j-1) := by
    calc
      _ ≤ 2^d*h.natAbs^(j-i)*(2*u*q)*m.natAbs^i := Nat.mul_le_mul_right _
        ((base_below f.nz hi.le hj N h).trans (Nat.mul_le_mul_left _ hb))
      _ = 2^d*(2*u*q)*(h.natAbs^(j-i)*m.natAbs^i) := by ring
      _ ≤ 2^d*(2*u*q)*(u*m.natAbs^(j-1)) := Nat.mul_le_mul_left _ hu'
      _ = _ := by ring
  have he : Q.coeff i = P.coeff i-B.coeff i := by rw [hQ,coeff_sub]
  rw [Int.natAbs_mul,Int.natAbs_pow,he]
  refine (Nat.mul_le_mul_right _ (Int.natAbs_sub_le _ _)).trans ?_
  rw [add_mul]
  exact (Nat.add_le_add hi' hb').trans_eq (by change _ = (1+2*2^d)*u^2*q*m.natAbs^(j-1); ring)


def cost (d : ℕ) := 2*d*(1+2*2^d)

lemma Frame.rigid (f : Frame N d P m t h) (hd : 2 ≤ d) (hp : P.natDegree = d)
    (hn : 0 < N) (hv : P.eval m = (N:ℤ)+r)
    (hm : cost d * H P^2 < m.natAbs) (hr : 2*r.natAbs < m.natAbs) :
    P = base N d t h + C r := by
  let Q := P-base N d t h
  have he : Q.eval m = r := by rw [show Q = _ from rfl,eval_sub,hv,base_eval hn f.arg_eq]; ring
  have hh := H_pos (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree))
  have hm' : H P ≤ m.natAbs := by
    have hc : 0 < cost d := by unfold cost; positivity
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans ((Nat.le_mul_of_pos_left _ hc).trans hm.le)
  let j := Q.natDegree
  have hj : j ≤ d := (f.deg hd hp).trans (Nat.sub_le _ _)
  have hz : Q.natDegree = 0 := by
    by_contra hnz
    have hjp : 0 < j := Nat.pos_of_ne_zero hnz
    have hq : 0 < (Q.coeff j).natAbs := Int.natAbs_pos.mpr
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hjp))
    let S := ∑ i ∈ range j, Q.coeff i * m^i
    have hs : S.natAbs ≤ j*((1+2*2^d)*H P^2*(Q.coeff j).natAbs*m.natAbs^(j-1)) := by
      refine (Int.natAbs_sum_le _ _).trans ?_
      refine (sum_le_sum (g := fun _ => (1+2*2^d)*H P^2*(Q.coeff j).natAbs*
        m.natAbs^(j-1)) (fun i hi => below_term f hd (mem_range.mp hi) hj rfl hq hm')).trans_eq ?_
      simp
    have hmp := hh.trans_le hm'
    let Y := (Q.coeff j).natAbs*m.natAbs^(j-1)
    have hY : 0 < Y := Nat.mul_pos hq (pow_pos hmp _)
    have ht : 2 * S.natAbs < m.natAbs * Y := by
      refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hm hY)
      unfold cost Y
      exact (Nat.mul_le_mul_left 2 (hs.trans (Nat.mul_le_mul_right _ hj))).trans_eq (by ring)
    have hv' : Q.coeff j * m^j = r - S := by
      rw [← he,eval_eq_sum_range,sum_range_succ,add_sub_cancel_left]
    have hb := Int.natAbs_sub_le r S
    rw [← hv', Int.natAbs_mul, Int.natAbs_pow] at hb
    have hpow : m.natAbs ^ j = m.natAbs^(j-1) * m.natAbs := by
      rw [← pow_succ,Nat.sub_add_cancel hjp]
    rw [hpow,← mul_assoc,mul_comm _ m.natAbs] at hb
    change m.natAbs*Y ≤ r.natAbs + S.natAbs at hb
    have hrr := hr.trans_le (Nat.le_mul_of_pos_right _ hY)
    omega
  have hconst := eq_C_of_natDegree_eq_zero hz
  have h₀ : Q.coeff 0 = r := (show (C (Q.coeff 0)).eval m = _ from eval_C).symm.trans
    ((congrArg (eval m) hconst.symm).trans he)
  rw [h₀] at hconst
  exact (sub_eq_iff_eq_add'.mp hconst)
end FactorialHeights.Near
