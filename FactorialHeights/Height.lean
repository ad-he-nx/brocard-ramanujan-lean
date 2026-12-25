module

public import FactorialHeights.ABC
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

/-! # Integer polynomial heights and primitive rational factors -/

noncomputable section
namespace FactorialHeights
open Finset Polynomial

def H (P : ℤ[X]) : ℕ := P.support.sup (fun i => (P.coeff i).natAbs)
def Split (P : ℤ[X]) := (P.map (Int.castRingHom ℚ)).Splits
def Represents (n d : ℕ) (P : ℤ[X]) := P.natDegree = d ∧ ∃ m : ℤ, P.eval m = n.factorial
def IsMin (A : ℤ[X] → Prop) (n d : ℕ) (P : ℤ[X]) :=
  A P ∧ Represents n d P ∧ ∀ Q, A Q → Represents n d Q → H P ≤ H Q

/-- A natural-valued minimum. Use only with a proof of nonemptiness. -/
def minimum (A : ℤ[X] → Prop) (n d : ℕ) : ℕ :=
  sInf {h | ∃ P, A P ∧ Represents n d P ∧ H P = h}

theorem IsMin.height_eq {A : ℤ[X] → Prop} {n d : ℕ} {P : ℤ[X]} (hp : IsMin A n d P) :
    H P = minimum A n d := by
  refine le_antisymm (le_csInf ⟨H P, P, hp.1, hp.2.1, rfl⟩ ?_)
    (Nat.sInf_le (show H P ∈ {h | ∃ Q, A Q ∧ Represents n d Q ∧ H Q = h} from
      ⟨P, hp.1, hp.2.1, rfl⟩))
  rintro h ⟨Q,hQ,hR,rfl⟩
  exact hp.2.2 _ hQ hR

theorem min_exists {A : ℤ[X] → Prop} {n d : ℕ} (h : ∃ P, A P ∧ Represents n d P) :
    ∃ P, IsMin A n d P := by
  obtain ⟨P,hP,hR⟩ := h
  have he : {a | ∃ Q, A Q ∧ Represents n d Q ∧ H Q = a}.Nonempty :=
    ⟨_,P,hP,hR,rfl⟩
  obtain ⟨Q,hQ,hS,heq⟩ := Nat.sInf_mem he
  refine ⟨Q,hQ,hS,fun T hT hU => ?_⟩
  rw [heq]
  exact Nat.sInf_le (show H T ∈ {a | ∃ V, A V ∧ Represents n d V ∧ H V = a} from
    ⟨T,hT,hU,rfl⟩)

theorem coeff_le (P : ℤ[X]) (i : ℕ) : (P.coeff i).natAbs ≤ H P := by
  by_cases h : i ∈ P.support
  · exact Finset.le_sup (f := fun j => (P.coeff j).natAbs) h
  · simp [notMem_support_iff.mp h]

theorem H_le {P : ℤ[X]} {h : ℕ} (hb : ∀ i, (P.coeff i).natAbs ≤ h) : H P ≤ h :=
  Finset.sup_le fun i _ => hb i

theorem H_pos {P : ℤ[X]} (hp : P ≠ 0) : 0 < H P :=
  (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp)).trans_le (coeff_le P P.natDegree)

theorem H_monomial (a : ℤ) (d : ℕ) : H (C a * X ^ d) = a.natAbs := by
  refine le_antisymm (H_le fun i => ?_) ?_
  · rw [coeff_C_mul_X_pow]
    split <;> simp
  · have h := coeff_le (C a * X ^ d) d
    rw [coeff_C_mul_X_pow, ite_eq_left rfl] at h
    exact h

theorem H_mul_X_pow_le (P : ℤ[X]) (d : ℕ) : H (P * X ^ d) ≤ H P := by
  apply H_le
  intro i
  rcases le_or_gt d i with h | h
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [coeff_mul_X_pow]
    exact coeff_le _ _
  · simp [coeff_mul_X_pow' _ _ _, h.not_ge]

theorem eval_bound (P : ℤ[X]) (m : ℤ) :
    (P.eval m).natAbs ≤ (P.natDegree+1) * H P * arg m ^ P.natDegree := by
  rw [eval_eq_sum_range]
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [mul_assoc]
  refine le_trans (sum_le_sum (g := fun _ => H P * arg m ^ P.natDegree) ?_) (by simp)
  intro i hi
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (coeff_le P _) ((Nat.pow_le_pow_left (le_max_right _ _) _).trans
    (Nat.pow_le_pow_right (arg_pos _) (Nat.lt_succ_iff.mp (mem_range.mp hi))))

theorem eval_log_bound {P : ℤ[X]} {m : ℤ} {n : ℕ} (he : P.eval m = n.factorial) :
    L n ≤ ℓ (P.natDegree+1) + ℓ (H P) + P.natDegree * ℓ (arg m) := by
  have hp : P ≠ 0 := by
    rintro rfl
    rw [eval_zero] at he
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) he.symm
  have h := ℓ_mono (eval_bound P m)
  rw [he, Int.natAbs_natCast, ℓ_mul (Nat.mul_pos (Nat.succ_pos _) (H_pos hp))
    (pow_pos (arg_pos _) _), ℓ_mul (Nat.succ_pos _) (H_pos hp), ℓ_pow] at h
  exact h

theorem natAbs_prod {ι : Type*} (S : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ S, f i).natAbs = ∏ i ∈ S, (f i).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [prod_insert ha, Int.natAbs_mul, ih]

namespace Line
def poly (f : Line) : ℤ[X] := C f.a * X + C f.b

@[simp] theorem eval_poly (f : Line) (m : ℤ) : f.poly.eval m = f.value m := by
  simp [poly, value]

@[simp] theorem degree_poly (f : Line) : f.poly.natDegree = 1 := by
  rw [poly, natDegree_add_C, natDegree_C_mul_X _ f.ha]

theorem poly_ne (f : Line) : f.poly ≠ 0 := by
  intro h
  simpa [h] using degree_poly f

theorem split (f : Line) : Split f.poly := by
  apply Splits.of_natDegree_le_one
  rw [natDegree_map_eq_of_injective _ f.poly, degree_poly]
  exact Int.cast_injective

theorem mul_bound (P : ℤ[X]) (f : Line) :
    H (P * f.poly) ≤ H P * (f.a.natAbs + f.b.natAbs) := by
  rw [poly, mul_add, ← mul_assoc, mul_add (H P)]
  apply H_le
  intro i
  rw [coeff_add, coeff_mul_C]
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (coeff_le P _))
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_mul_X, coeff_mul_C, Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (coeff_le _ _)

end Line

end FactorialHeights
