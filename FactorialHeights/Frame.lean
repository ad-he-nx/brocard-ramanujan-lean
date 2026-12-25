module

public import FactorialHeights.Obstruction

@[expose] public section

/-! # The integral linear polynomial picked out by the first two coefficients -/

noncomputable section
namespace FactorialHeights.Near
open Polynomial
variable {d n N : ℕ} {a b m t h : ℤ} {P : ℤ[X]}

lemma core_identity (d : ℕ) (hn : 0 < N) :
    (κ d N:ℤ)*(core d N:ℤ)^d = N := by
  exact_mod_cast κ_mul_core_pow d hn.ne'

lemma kappa_power {u x : ℕ} (d : ℕ) (hu : 0 < u) (hx : 0 < x) :
    κ d (u^d * x) = κ d x := by
  apply Nat.eq_of_factorization_eq (κ_pos _ _).ne' (κ_pos _ _).ne'
  intro p
  rw [κ_val d (by positivity),κ_val d hx.ne',Nat.factorization_mul (by positivity) hx.ne',
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.mul_add_mod]

structure Frame (N d : ℕ) (P : ℤ[X]) (m t h : ℤ) : Prop where
  nz : t ≠ 0
  arg_eq : t*m+h = core d N
  first : P.leadingCoeff = (κ d N:ℤ)*t^d
  second : P.coeff (d-1) = (d:ℤ)*(κ d N:ℤ)*t^(d-1)*h

lemma Frame.center_eq (f : Frame N d P m t h) (hd : 2 ≤ d) :
    t*center d P.leadingCoeff (P.coeff (d-1)) m =
      (d:ℤ)*P.leadingCoeff*core d N := by
  rw [center,f.first,f.second,← f.arg_eq]
  have ht : t^(d-1)*t=t^d := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  linear_combination ((d:ℤ)*κ d N*h) * ht

lemma Frame.unique {s k : ℤ} (f : Frame N d P m t h) (g : Frame N d P m s k)
    (hd : 2 ≤ d) : t = s ∧ h = k := by
  have ha : P.leadingCoeff ≠ 0 := by
    rw [f.first]
    exact mul_ne_zero (by exact_mod_cast (κ_pos d N).ne') (pow_ne_zero _ f.nz)
  have he : center d P.leadingCoeff (P.coeff (d-1)) m ≠ 0 := by
    intro hz
    have hu := f.center_eq hd
    rw [hz,mul_zero] at hu
    exact (mul_ne_zero (mul_ne_zero (by positivity) ha)
      (by exact_mod_cast (core_pos d N).ne')) hu.symm
  have ht := mul_right_cancel₀ he ((f.center_eq hd).trans (g.center_eq hd).symm)
  subst s
  exact ⟨rfl,add_left_cancel (f.arg_eq.trans g.arg_eq.symm)⟩

theorem Centered.frame (hd : 2 ≤ d) (hp : P.natDegree = d) (hn : 0 < N)
    (hc : Centered N d P m) : ∃ t h, Frame N d P m t h := by
  let a := P.leadingCoeff
  let z := center d a (P.coeff (d-1)) m
  let v := (d:ℤ)*a
  have ha : 0 < a.natAbs := deg_abs_pos hd hp
  have hv : v ≠ 0 := mul_ne_zero (by positivity) (Int.natAbs_pos.mp ha)
  have hd0 : d ≠ 0 := by omega
  have he : z^d * a = v^d * (N:ℤ) := by
    change scale d a * (N:ℤ) = z^d at hc
    rw [← hc,mul_right_comm,scale_mul (by omega)]
  have hz : z ≠ 0 := by
    intro hz'
    rw [hz', zero_pow hd0,zero_mul] at he
    exact (mul_ne_zero (pow_ne_zero _ hv) (by positivity)) he.symm
  have hb := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hb
  have hk : κ d a.natAbs = κ d N := by
    have hh := congrArg (κ d) hb
    rwa [kappa_power d (Int.natAbs_pos.mpr hz) ha,
      kappa_power d (Int.natAbs_pos.mpr hv) hn] at hh
  let r := core d a.natAbs
  have hr : 0 < r := core_pos _ _
  have har : κ d N * r ^ d = a.natAbs := hk ▸ κ_mul_core_pow d ha.ne'
  have hu : ((r:ℤ)*z).natAbs = (v*(core d N:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    apply (Nat.pow_left_inj hd0).mp
    apply Nat.eq_of_mul_eq_mul_left (κ_pos d N)
    rw [mul_pow,mul_pow,← mul_assoc,har,mul_comm _ (z.natAbs^d),
      mul_left_comm (κ d N),κ_mul_core_pow d hn.ne']
    exact hb
  obtain ⟨t,ht,htz⟩ : ∃ t : ℤ, t ≠ 0 ∧ t*z=v*core d N := by
    rcases Int.natAbs_eq_natAbs_iff.mp hu with h | h
    · exact ⟨r,by positivity,h⟩
    · exact ⟨-(r:ℤ),by simp [hr.ne'],by rw [neg_mul,h,neg_neg]⟩
  have hat : a = (κ d N:ℤ)*t^d := by
    apply mul_left_cancel₀ (pow_ne_zero d hz)
    rw [he,mul_left_comm,← mul_pow,mul_comm z,htz,mul_pow v (core d N:ℤ),
      mul_left_comm (κ d N:ℤ),core_identity d hn]
  refine ⟨t,(core d N:ℤ)-t*m,ht,by ring,hat,?_⟩
  have hpow : t^(d-1)*t = t^d := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  change t*((d:ℤ)*a*m+P.coeff (d-1))=(d:ℤ)*a*core d N at htz
  rw [hat] at htz
  apply mul_left_cancel₀ ht
  linear_combination htz - ((d:ℤ)*κ d N*((core d N:ℤ)-t*m)) * hpow

theorem Frame.minimal (f : Frame N d P m t h) (hd : 2 ≤ d)
    (hh : H P ≤ κ d N) :
    H P = κ d N ∧ t.natAbs = 1 ∧ h = 0 := by
  have ha : P.leadingCoeff.natAbs ≤ H P := coeff_le P _
  rw [f.first,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at ha
  have hk := κ_pos d N
  have ht := Int.natAbs_pos.mpr f.nz
  have h₁ : 1 ≤ t.natAbs^d := pow_pos ht _
  have h₂ : κ d N ≤ κ d N*t.natAbs^d := Nat.le_mul_of_pos_right _ h₁
  have ht' : t.natAbs = 1 := by
    apply (Nat.pow_left_inj (by omega : d ≠ 0)).mp
    rw [one_pow]
    exact le_antisymm (Nat.le_of_mul_le_mul_left ((ha.trans hh).trans_eq (mul_one _).symm) hk) h₁
  refine ⟨le_antisymm hh (h₂.trans ha),ht',?_⟩
  by_contra hn
  have hb := (coeff_le P (d-1)).trans hh
  rw [f.second,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast,ht',one_pow,mul_one] at hb
  have hx := (Nat.mul_le_mul_right (κ d N) hd).trans
    ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn)).trans hb)
  omega

end FactorialHeights.Near
