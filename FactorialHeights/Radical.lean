module

public import FactorialHeights.LogBounds
public import OAI.NumberTheory.ABC.Basic

@[expose] public section

/-! # Truncated prime counts for split factors

Work directly with the radical definition used by OpenAI's classical abc theorem.
One primorial per factor bounds the contribution from small primes. For larger primes
we bound all occurrences by a quotient of factorials. -/

noncomputable section
namespace FactorialHeights
open Finset OAI.NumberTheory.ABC

def R (n : ℕ) := ℓ (radical n)

theorem rad_pos (n : ℕ) : 0 < radical n :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

theorem rad_dvd (n : ℕ) : radical n ∣ n := Nat.prod_primeFactors_dvd n

theorem rad_primorial {n k : ℕ} (h : ∀ p ∈ n.primeFactors, p ≤ k) :
    radical n ∣ primorial k := by
  apply (Nat.prod_primeFactors_dvd_iff (primorial_pos k).ne').mpr
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  exact hp'.mem_primeFactors (hp'.dvd_primorial_iff.mpr (h p hp)) (primorial_pos k).ne'

theorem rad_le_one (n p : ℕ) : (radical n).factorization p ≤ 1 := by
  apply (Nat.squarefree_iff_factorization_le_one (rad_pos n).ne').mp
  exact (squarefree_primorial n).squarefree_of_dvd
    (rad_primorial fun _ hp => Nat.le_of_mem_primeFactors hp)

theorem R_le {a : ℕ} (ha : 0 < a) : R a ≤ ℓ a :=
  ℓ_mono (Nat.le_of_dvd ha (rad_dvd a))

theorem R_dvd {a b : ℕ} (hab : a ∣ b) (hb : 0 < b) : R a ≤ R b := by
  apply ℓ_mono
  apply Nat.le_of_dvd (rad_pos _)
  apply (Nat.prod_primeFactors_dvd_iff (rad_pos b).ne').mpr
  change _ ⊆ (∏ p ∈ b.primeFactors, p).primeFactors
  rw [Nat.primeFactors_prod_primeFactors]
  exact Nat.primeFactors_mono hab hb.ne'

theorem R_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : R (a*b) ≤ R a + R b := by
  unfold R
  rw [← ℓ_mul (rad_pos _) (rad_pos _)]
  apply ℓ_mono
  apply Nat.le_of_dvd (Nat.mul_pos (rad_pos _) (rad_pos _))
  apply (Nat.prod_primeFactors_dvd_iff (Nat.mul_pos (rad_pos a) (rad_pos b)).ne').mpr
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Nat.primeFactors_mul (rad_pos a).ne' (rad_pos b).ne']
  simp only [radical, id_eq, Nat.primeFactors_prod_primeFactors, le_refl]

theorem rad_prod_dvd {ι : Type*} {S : Finset ι} {f : ι → ℕ} {n : ℕ}
    (hd : (∏ i ∈ S, f i) ∣ n.factorial) :
    (∏ i ∈ S, radical (f i)) * (n / S.card).factorial ^ S.card ∣
      primorial (n / S.card) ^ S.card * n.factorial := by
  let r := S.card
  let t := n / r
  have hrad : 0 < ∏ i ∈ S, radical (f i) := prod_pos fun _ _ => rad_pos _
  have hT := Nat.factorial_pos t
  have hP := primorial_pos t
  have hN := Nat.factorial_pos n
  apply (Nat.factorization_prime_le_iff_dvd (Nat.mul_pos hrad (pow_pos hT r)).ne'
    (Nat.mul_pos (pow_pos hP r) hN).ne').mp
  intro p hp
  rw [Nat.factorization_mul hrad.ne' (pow_pos hT r).ne',
    Nat.factorization_mul (pow_pos hP r).ne' hN.ne', Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul]
  by_cases h : p ≤ t
  · have hpc : 1 ≤ (primorial t).factorization p :=
      (hp.pow_dvd_iff_le_factorization hP.ne').mp (by simpa using hp.dvd_primorial_iff.mpr h)
    apply Nat.add_le_add
    · rw [Nat.factorization_prod_apply (fun _ _ => (rad_pos _).ne')]
      exact (sum_le_sum (g := fun _ => 1) fun _ _ => rad_le_one _ p).trans
        (by simpa using Nat.mul_le_mul_left r hpc)
    · exact (Nat.le_add_right _ _).trans_eq (val_split hp n r).symm
  · rw [Nat.factorization_factorial_eq_zero_of_lt (show t < p by omega), mul_zero, add_zero]
    have hdiv : (∏ i ∈ S, radical (f i)) ∣ n.factorial :=
      (prod_dvd_prod_of_dvd _ _ fun _ _ => rad_dvd _).trans hd
    exact ((Nat.factorization_le_iff_dvd hrad.ne' hN.ne').mpr hdiv p).trans
      (Nat.le_add_left _ _)

theorem sum_R_le {ι : Type*} {S : Finset ι} {f : ι → ℕ} {n : ℕ}
    (hs : S.card ≤ n) (hd : (∏ i ∈ S, f i) ∣ n.factorial) :
    ∑ i ∈ S, R (f i) ≤ n * (ℓ S.card + ℓ 4) + 4 * S.card * (1 + ℓ n) := by
  by_cases h : S.card = 0
  · rw [card_eq_zero.mp h]
    simp [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (ℓ_nonneg 4)]
  have hp := primorial_pos (n / S.card)
  have hrad : ∀ i ∈ S, 0 < radical (f i) := fun _ _ => rad_pos _
  have hb := ℓ_mono (Nat.le_of_dvd
    (Nat.mul_pos (pow_pos hp _) (Nat.factorial_pos _)) (rad_prod_dvd hd))
  rw [ℓ_mul (prod_pos hrad) (pow_pos (Nat.factorial_pos _) _),
    ℓ_mul (pow_pos hp _) (Nat.factorial_pos _), ℓ_prod hrad, ℓ_pow, ℓ_pow] at hb
  have hratio := (abs_le.mp (factorial_ratio_bounds (Nat.pos_of_ne_zero h) hs)).2
  have hprim := ℓ_mono (primorial_le_four_pow (n / S.card))
  rw [ℓ_pow] at hprim
  have hq : (S.card:ℝ) * ((n / S.card : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.mul_div_le n S.card
  unfold L at hratio
  unfold R
  linarith [mul_le_mul_of_nonneg_right hq (ℓ_nonneg 4),
    mul_le_mul_of_nonneg_left hprim (Nat.cast_nonneg (α := ℝ) S.card)]

end FactorialHeights
