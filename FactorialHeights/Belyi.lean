module

public import FactorialHeights.Height
public import OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! # An alternative proof of the fixed-polynomial corollary

For a nonsplit polynomial, mark one irrational root. OpenAI's Belyi
construction gives R, E with deg E = deg R + 1 and every prime of R(R−1)
appearing in E. Removing the minimal polynomial of that mark saves at least
two degrees. Clearing denominators leaves an identity over ℤ. -/

noncomputable section
namespace FactorialHeights
open Polynomial
open scoped nonZeroDivisors

private abbrev AC := AlgebraicClosure ℚ

theorem nonsplit_change {P : ℤ[X]} (h : ¬ Split P) :
    ∃ T Q : ℚ[X], 0 < T.natDegree ∧ Q ≠ 0 ∧ Q.natDegree < T.natDegree ∧
      ∃ k : ℕ, T * (T-1) ∣ (P.map (Int.castRingHom ℚ) * Q)^k := by
  classical
  let p := P.map (Int.castRingHom ℚ)
  let i := algebraMap ℚ AC
  have hn : ¬ ∀ a ∈ (p.map i).roots, a ∈ i.range :=
    fun hr => h (Splits.of_splits_map i (IsAlgClosed.splits _) hr)
  push Not at hn
  obtain ⟨a,ha,hirr⟩ := hn
  have hpa : aeval a p = 0 := by
    have := (mem_roots (show p.map i ≠ 0 by
      intro he; simp [he] at ha)).mp ha
    simpa only [IsRoot, i, eval_map, aeval_def] using this
  let f := minpoly ℚ a
  have hf : 2 ≤ f.natDegree := by
    have hp : 0 < f.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral a)
    have hne : f.natDegree ≠ 1 := fun h1 => hirr (minpoly.natDegree_eq_one_iff.mp h1)
    omega
  obtain ⟨T,E,hT,hE,_,hd,hm⟩ := OAI.NumberTheory.Vojta.Unbounded.exists_belyi
    ({a} : Finset AC)
  have he : E ≠ 0 := ne_zero_of_natDegree_gt (show 0 < E.natDegree by omega)
  obtain ⟨Q,hQ⟩ := minpoly.dvd ℚ a (hm a (Finset.mem_singleton_self _))
  have hne : f * Q ≠ 0 := hQ ▸ he
  obtain ⟨hf',hq⟩ := mul_ne_zero_iff.mp hne
  have hdeg : E.natDegree = f.natDegree + Q.natDegree := by
    rw [hQ,natDegree_mul hf' hq]
  refine ⟨T,Q,hT,hq,by omega,_,hd.trans (pow_dvd_pow_of_dvd ?_ _)⟩
  rw [hQ]
  exact mul_dvd_mul (minpoly.dvd ℚ a hpa) dvd_rfl

theorem integer_model (T : ℚ[X]) :
    ∃ (A : ℤ[X]) (b : ℤ), b ≠ 0 ∧ A.map (Int.castRingHom ℚ) = C (b:ℚ) * T ∧
      A.natDegree = T.natDegree := by
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec ℤ⁰ T
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at h
  let A := IsLocalization.integerNormalization ℤ⁰ T
  have he : A.map (Int.castRingHom ℚ) = C (b:ℚ) * T := h
  refine ⟨A,b,hb',he,?_⟩
  calc
    _ = (A.map (Int.castRingHom ℚ)).natDegree :=
      (natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective A).symm
    _ = _ := by rw [he,natDegree_C_mul (by exact_mod_cast hb' : (b:ℚ) ≠ 0)]

theorem clear_dvd {A B : ℤ[X]}
    (h : A.map (Int.castRingHom ℚ) ∣ B.map (Int.castRingHom ℚ)) :
    ∃ c : ℤ, c ≠ 0 ∧ A ∣ C c * B := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨Q,c,hc,hQ,_⟩ := integer_model F
  refine ⟨c,hc,Q,?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_mul, Polynomial.map_mul, hF, map_C, hQ, Int.coe_castRingHom]
  ring

theorem belyi_model {P : ℤ[X]} (h : ¬ Split P) :
    ∃ (A Q : ℤ[X]) (b c : ℤ) (k : ℕ), b ≠ 0 ∧ c ≠ 0 ∧ Q ≠ 0 ∧ Q.natDegree < A.natDegree ∧
      A * (A - C b) ∣ C c * (P*Q)^k := by
  obtain ⟨T,q,_,hq,hdeg,k,hd⟩ := nonsplit_change h
  obtain ⟨A,b,hb,hA,hdegA⟩ := integer_model T
  obtain ⟨Q,w,hw,hQ,hdegQ⟩ := integer_model q
  have hw' : (w:ℚ) ≠ 0 := by exact_mod_cast hw
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hqn : Q ≠ 0 := by
    intro hz
    rw [hz, Polynomial.map_zero] at hQ
    exact mul_ne_zero (C_ne_zero.mpr hw') hq hQ.symm
  have hdiv : (A * (A - C b)).map (Int.castRingHom ℚ) ∣
      ((P*Q)^k).map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_mul, Polynomial.map_sub, map_C, Polynomial.map_pow, Polynomial.map_mul,
      hA,hQ,Int.coe_castRingHom]
    have h₁ : C (b:ℚ) * T * (C (b:ℚ) * T - C (b:ℚ)) =
        C (b:ℚ)^2 * (T * (T-1)) := by ring
    rw [h₁, mul_left_comm (P.map _) (C (w:ℚ)), mul_pow]
    have hu : IsUnit ((C (b:ℚ) : ℚ[X])^2) := ((isUnit_iff_ne_zero.mpr hb').map C).pow 2
    exact mul_dvd_mul hu.dvd hd
  obtain ⟨c,hc,he⟩ := clear_dvd hdiv
  exact ⟨A,Q,b,c,k,hb,hc,hqn,by omega,he⟩

end FactorialHeights
