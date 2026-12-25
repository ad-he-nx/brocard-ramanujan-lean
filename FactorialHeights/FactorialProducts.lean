module

public import FactorialHeights.Shift
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-! # The obstruction for fewer than d factorials -/
noncomputable section
namespace FactorialHeights.Near
open Polynomial Filter Finset
variable {d n N s v p : ℕ} {m t h : ℤ} {P : ℤ[X]}

def facProduct (l : List ℕ) := (l.map Nat.factorial).prod
def largest : List ℕ → ℕ
  | [] => 0
  | v::l => max v (largest l)

@[simp] lemma prod_cons (v : ℕ) (l : List ℕ) : facProduct (v::l) = v.factorial*facProduct l := rfl
@[simp] lemma prod_nil : facProduct [] = 1 := rfl

lemma prod_supported (l : List ℕ) : Supported (facProduct l) := by
  induction l with
  | nil => exact supported_fact 0
  | cons x l ih => exact (supported_fact _).mul ih

lemma prod_pos (l : List ℕ) : 0 < facProduct l := (prod_supported l).pos

lemma largest_dvd (l : List ℕ) : (largest l).factorial ∣ facProduct l := by
  induction l with
  | nil => exact dvd_refl _
  | cons x l ih =>
    rw [prod_cons,largest]
    rcases le_total x (largest l) with hl | hl
    · rw [max_eq_right hl]
      exact dvd_mul_of_dvd_right ih _
    · rw [max_eq_left hl]
      exact dvd_mul_right _ _

lemma prod_bound (l : List ℕ) (hv : largest l ≤ v) :
    facProduct l ≤ v.factorial^l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [largest,max_le_iff] at hv
    rw [prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.factorial_le hv.1) (ih hv.2)

lemma val_one_le (hp : p.Prime) (hl : n < 2*p) :
    n.factorial.factorization p ≤ 1 := by
  have hh : n.sqrt < p := Nat.sqrt_lt.mpr (hl.trans_le (Nat.mul_le_mul_right p hp.two_le))
  have he := core_val_large n (by decide : 0 < 2) hp hh
  rw [core_val, Nat.factorization_factorial_eq_zero_of_lt (by omega : n/2 < p)] at he
  omega

lemma val_length (l : List ℕ) (hp : p.Prime) (hv : largest l < 2*p) :
    (facProduct l).factorization p ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [largest,max_lt_iff] at hv
    rw [prod_cons,Nat.factorization_mul (Nat.factorial_ne_zero _) (prod_pos _).ne',
      Finsupp.add_apply,List.length_cons]
    have := ih hv.2
    have := val_one_le hp hv.1
    omega

lemma kappa_product (l : List ℕ) (hd : l.length < d) (hv : 2 ≤ largest l) :
    largest l / 2 < κ d (facProduct l) := by
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (largest l / 2) (by omega)
  have he := (hp.dvd_factorial.mpr (by omega : p ≤ largest l)).trans (largest_dvd l)
  have hx : 1 ≤ (facProduct l).factorization p :=
    (hp.pow_dvd_iff_le_factorization (prod_pos l).ne').mp (by simpa using he)
  have hu := (val_length l hp (by omega : largest l < 2*p)).trans_lt hd
  have hk : p^1 ∣ κ d (facProduct l) := by
    rw [hp.pow_dvd_iff_le_factorization (κ_pos _ _).ne', κ_val _ (prod_pos l).ne',
      Nat.mod_eq_of_lt hu]
    exact hx
  rw [pow_one] at hk
  exact h₁.trans_le (Nat.le_of_dvd (κ_pos _ _) hk)

lemma core_dvd_of_dvd (d : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x ∣ y) :
    core d x ∣ core d y := by
  apply (Nat.factorization_le_iff_dvd (core_pos _ _).ne' (core_pos _ _).ne').mp
  intro p
  rw [core_val,core_val]
  exact Nat.div_le_div_right (((Nat.factorization_le_iff_dvd hx.ne' hy.ne').mpr h) p)

lemma Frame.slope (f : Frame N d P m t h) (hd : 2 ≤ d) : t.natAbs ≤ H P :=
  (Nat.le_self_pow (by omega : d ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ (κ_pos d N)).trans f.lead)

lemma Frame.integral (f : Frame N d P m t h) (hd : 2 ≤ d)
    (hv : d*H P ≤ v) (hn : 0 < N) (hdv : v.factorial ∣ N) : t ∣ h := by
  have h₁ : t.natAbs ≤ v/d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
    (by rw [mul_comm]; exact (Nat.mul_le_mul_left d (f.slope hd)).trans hv)
  have h₂ := (Nat.dvd_factorial (Int.natAbs_pos.mpr f.nz) h₁).trans
    ((factorial_div_dvd_core v (by omega : 0 < d)).trans
      (core_dvd_of_dvd d (Nat.factorial_pos _) hn hdv))
  have hu : t ∣ (core d N:ℤ) := Int.natAbs_dvd_natAbs.mp (by rwa [Int.natAbs_natCast])
  rw [← f.arg_eq] at hu
  exact (dvd_add_right (dvd_mul_right t m)).mp hu

lemma small_κ {N : ℕ} (f : Frame N d P m t h) :
    κ d N ≤ H P := (Nat.le_mul_of_pos_right _
      (pow_pos (Int.natAbs_pos.mpr f.nz) d)).trans f.lead

lemma pure_from_frame (f : Frame N d P m t h) (he : P = base N d t h) (hh : t ∣ h) :
    ∃ c : ℤ, P = C P.leadingCoeff * (X+C c)^d := by
  obtain ⟨c,rfl⟩ := hh
  refine ⟨c,?_⟩
  rw [f.first,he,base,C_mul,C_mul,← mul_add,mul_pow,← C_pow,mul_assoc]

lemma bounded_lists (s B : ℕ) : {l : List ℕ | l.length=s ∧ facProduct l ≤ B}.Finite := by
  induction s with
  | zero =>
    exact (Set.finite_singleton ([] : List ℕ)).subset (by
      intro l hl
      exact List.length_eq_zero_iff.mp hl.1)
  | succ s ih =>
    refine (Set.Finite.image2 List.cons (Set.finite_Iic B) ih).subset ?_
    rintro (_|⟨x,l⟩) ⟨hl,hb⟩
    · simp at hl
    rw [prod_cons] at hb
    exact ⟨x, (Nat.self_le_factorial _).trans
      ((Nat.le_mul_of_pos_right _ (prod_pos l)).trans hb),
      l,⟨by simpa using hl,(Nat.le_mul_of_pos_left _ (Nat.factorial_pos x)).trans hb⟩,rfl⟩

end FactorialHeights.Near
