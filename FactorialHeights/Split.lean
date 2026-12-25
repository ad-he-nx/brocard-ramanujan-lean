module

public import FactorialHeights.Height

@[expose] public section

/-! # Factoring over the integers and counting multiplicities -/

noncomputable section
namespace FactorialHeights
open Finset Polynomial

/-- The normalized primitive linear factor having root x. -/
def lin (x : ℚ) : Line := ⟨x.den, -x.num, by exact_mod_cast x.den_ne_zero⟩

theorem lin_det {x y : ℚ} (hne : x ≠ y) : (lin x).det (lin y) ≠ 0 := by
  intro h
  change (y.den:ℤ) * -x.num - x.den * -y.num = 0 at h
  apply hne
  calc
    x = (x.num:ℚ) / x.den := x.num_div_den.symm
    _ = (y.num:ℚ) / y.den := by
      rw [div_eq_div_iff (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero)]
      exact_mod_cast (show x.num * (y.den:ℤ) = y.num * x.den by linarith)
    _ = y := y.num_div_den

theorem lin_primitive (x : ℚ) : (lin x).poly.IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro r hr
  have hc := (C_dvd_iff_dvd_coeff r _).mp hr
  have h₁ := hc 1
  have h₀ := hc 0
  simp only [Line.poly, lin, coeff_add, coeff_C_mul, coeff_X, coeff_C] at h₁ h₀
  apply x.isCoprime_num_den.isUnit_of_dvd'
  · simpa using h₀
  · simpa using h₁

theorem lin_map (x : ℚ) (F : Type) [Field F] [CharZero F] :
    (lin x).poly.map (Int.castRingHom F) = C (x.den : F) * (X - C (x : F)) := by
  have hd : (x.den:F) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hx : (x.den:F) * x = (x.num:F) := by
    rw [Rat.cast_def, mul_div_cancel₀ _ hd]
  rw [Line.poly, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, map_C, mul_sub,
    ← map_mul, hx]
  simp [lin, sub_eq_add_neg]

theorem map_ne {P : ℤ[X]} (hp : P ≠ 0) (F : Type) [Field F] [CharZero F] :
    P.map (Int.castRingHom F) ≠ 0 := by
  intro hz
  apply hp
  apply Polynomial.map_injective (Int.castRingHom F) Int.cast_injective
  rw [hz, Polynomial.map_zero]

theorem lin_dvd {x : ℚ} {P : ℤ[X]} (hx : (P.map (Int.castRingHom ℚ)).eval x = 0) :
    (lin x).poly ∣ P := by
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (lin_primitive _)).mpr
  rw [lin_map, Rat.cast_id]
  have hunit : IsUnit (C (x.den:ℚ) : ℚ[X]) :=
    (isUnit_iff_ne_zero.mpr (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).map C
  apply dvd_trans _ (dvd_iff_isRoot.mpr hx)
  obtain ⟨k,hk⟩ := (show C (x.den:ℚ) ∣ (1 : ℚ[X]) from hunit.dvd)
  exact ⟨k, by rw [mul_right_comm, ← hk, one_mul]⟩

/-- Factors are indexed by a finite set. Equal roots at different indices
are deliberately retained. -/
def form (c : ℤ) (S : Finset ℕ) (x : ℕ → ℚ) :=
  C c * ∏ i ∈ S, (lin (x i)).poly

theorem form_degree {c : ℤ} (hc : c ≠ 0) (S : Finset ℕ) (x : ℕ → ℚ) :
    (form c S x).natDegree = S.card := by
  rw [form, natDegree_C_mul hc, natDegree_prod _ _ (fun i _ => Line.poly_ne _)]
  simp

theorem factor_split (P : ℤ[X]) (hp : P ≠ 0) (hsp : Split P) :
    ∃ (c : ℤ) (x : ℕ → ℚ), c ≠ 0 ∧ P = form c (range P.natDegree) x := by
  generalize he : P.natDegree = d
  induction d generalizing P with
  | zero =>
    have h := eq_C_of_natDegree_eq_zero he
    exact ⟨P.coeff 0, fun _ => 0, fun hz => hp (by rw [h, hz, map_zero]), by simpa [form]⟩
  | succ d ih =>
    have hdeg : (P.map (Int.castRingHom ℚ)).degree ≠ 0 := by
      rw [degree_eq_natDegree (map_ne hp _),
        natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective, he]
      exact_mod_cast (Nat.succ_ne_zero d)
    obtain ⟨z,hz⟩ := Splits.exists_eval_eq_zero hsp hdeg
    obtain ⟨Q,hQ⟩ := lin_dvd hz
    have hq : Q ≠ 0 := by
      intro h
      exact hp (by rw [hQ, h, mul_zero])
    have hdq : Q.natDegree = d := by
      rw [hQ,natDegree_mul (Line.poly_ne _) hq, Line.degree_poly] at he
      omega
    have hsq : Split Q := by
      unfold Split at hsp
      rw [hQ, Polynomial.map_mul, splits_mul (map_ne (Line.poly_ne _) _) (map_ne hq _)] at hsp
      exact hsp.2
    obtain ⟨c,x,hc,heq⟩ := ih Q hq hsq hdq
    let y := Function.update x d z
    refine ⟨c,y,hc,?_⟩
    have hy : (∏ i ∈ range d, (lin (y i)).poly) = ∏ i ∈ range d, (lin (x i)).poly :=
      prod_congr rfl fun i hi => by rw [show y i = x i from
        Function.update_of_ne (mem_range.mp hi).ne _ _]
    rw [hQ, heq, form, form, prod_range_succ, hy, show y d = z from Function.update_self ..]
    ring

/-- Complex root multiplicity, so the prescription permits any algebraic root. -/
def mult (P : ℤ[X]) (z : ℂ) := rootMultiplicity z (P.map (Int.castRingHom ℂ))

theorem mult_form {c : ℤ} (hc : c ≠ 0) (S : Finset ℕ) (x : ℕ → ℚ) (z : ℂ) :
    mult (form c S x) z = (S.filter fun i => z = (x i:ℂ)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mult, form]
  | @insert i S hi ih =>
    have hn : form c S x ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc)
      (prod_ne_zero_iff.mpr fun _ _ => Line.poly_ne _)
    have he : form c (insert i S) x = (lin (x i)).poly * form c S x := by
      rw [form, form, prod_insert hi]
      ring
    rw [he, mult, Polynomial.map_mul, rootMultiplicity_mul
      (mul_ne_zero (map_ne (Line.poly_ne _) _) (map_ne hn _)), lin_map]
    have hn' : (C ((x i).den:ℂ) : ℂ[X]) ≠ 0 :=
      C_ne_zero.mpr (by exact_mod_cast (x i).den_ne_zero)
    rw [rootMultiplicity_mul (mul_ne_zero hn' (X_sub_C_ne_zero _)), rootMultiplicity_C,
      zero_add, rootMultiplicity_X_sub_C]
    unfold mult at ih
    rw [ih, filter_insert]
    split <;> simp_all [Finset.mem_filter, add_comm]

end FactorialHeights
