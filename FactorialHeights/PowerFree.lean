module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Tactic

@[expose] public section

/-! # Removing an s-th power

All valuations here are on natural numbers. The functions are total. Their
arithmetic specifications below are used only for positive targets. -/

namespace FactorialHeights
open Finset

def κ (s N : ℕ) := ∏ p ∈ N.primeFactors, p ^ (N.factorization p % s)
def core (s N : ℕ) := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / s)

theorem κ_pos (s N : ℕ) : 0 < κ s N :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem core_pos (s N : ℕ) : 0 < core s N :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem κ_mul_core_pow (s : ℕ) {N : ℕ} (hN : N ≠ 0) : κ s N * core s N ^ s = N := by
  unfold κ core
  rw [← prod_pow, ← prod_mul_distrib]
  refine Eq.trans (prod_congr rfl fun p _ => ?_) (Nat.prod_primeFactors_pow_factorization hN).symm
  rw [← pow_mul, ← pow_add, mul_comm (_ / s), Nat.mod_add_div]

theorem κ_dvd (s : ℕ) {N : ℕ} (hN : N ≠ 0) : κ s N ∣ N :=
  ⟨_, (κ_mul_core_pow s hN).symm⟩

theorem core_val (s N p : ℕ) : (core s N).factorization p = N.factorization p / s := by
  rw [core, Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  rw [sum_eq_single p]
  · by_cases hp : p.Prime
    · exact Nat.factorization_pow_self hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro q hq hne
    simp [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hq).factorization, Ne.symm hne]
  · intro hp
    have hz : N.factorization p = 0 := by simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hp
    simp [hz]

theorem κ_val (s : ℕ) {N : ℕ} (hN : N ≠ 0) (p : ℕ) :
    (κ s N).factorization p = N.factorization p % s := by
  have he := congrArg (fun x : ℕ => x.factorization p) (κ_mul_core_pow s hN)
  simp only [Nat.factorization_mul (κ_pos _ _).ne' (pow_ne_zero _ (core_pos _ _).ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, core_val] at he
  exact Nat.add_right_cancel (he.trans (Nat.mod_add_div _ _).symm)

/-- The complementary factor is always a multiple of the power-free part. -/
theorem κ_dvd_complement {s N u q : ℕ} (hN : N ≠ 0) (he : u ^ s * q = N) :
    κ s N ∣ q := by
  have huq : u ^ s * q ≠ 0 := he.symm ▸ hN
  obtain ⟨hu, hq⟩ := mul_ne_zero_iff.mp huq
  apply (Nat.factorization_le_iff_dvd (κ_pos _ _).ne' hq).mp
  intro p
  rw [κ_val s hN, ← he, Nat.factorization_mul hu hq, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.mul_add_mod]
  exact Nat.mod_le _ _

/-- Legendre's formula after division by s. The difference is the carry
from adding the base-p quotient residues. -/
theorem val_split {p : ℕ} (hp : p.Prime) (n s : ℕ) :
    (n.factorial).factorization p =
      s * (n / s).factorial.factorization p +
      ∑ i ∈ Ico 1 (Nat.log p n + 1), (n / p ^ i) % s := by
  rw [Nat.factorization_factorial hp (Nat.lt_succ_self _),
    Nat.factorization_factorial hp ((Nat.log_mono_right (Nat.div_le_self n s)).trans_lt
      (Nat.lt_succ_self _)), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.div_div_eq_div_mul, mul_comm s (p ^ i), ← Nat.div_div_eq_div_mul,
    add_comm, Nat.mod_add_div]

theorem factorial_div_dvd_core (n : ℕ) {s : ℕ} (hs : 0 < s) :
    (n / s).factorial ∣ core s n.factorial := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.factorial_ne_zero _) (core_pos _ _).ne').mp
  intro p hp
  rw [core_val, Nat.le_div_iff_mul_le hs, mul_comm]
  exact (Nat.le_add_right _ _).trans_eq (val_split hp n s).symm


theorem core_val_le (n : ℕ) {s p : ℕ} (hs : 0 < s) (hp : p.Prime) :
    (core s n.factorial).factorization p ≤
      (n / s).factorial.factorization p + Nat.log p n := by
  rw [core_val, val_split hp n s]
  have hsum : (∑ i ∈ Ico 1 (Nat.log p n + 1), (n / p ^ i) % s) ≤ Nat.log p n * s := by
    refine le_trans (sum_le_sum (g := fun _ => s) fun i _ =>
      (Nat.mod_lt _ hs).le) ?_
    simp
  apply Nat.div_le_of_le_mul
  rw [mul_add, mul_comm s (Nat.log p n)]
  exact Nat.add_le_add_left hsum _

theorem core_val_large (n : ℕ) {s p : ℕ} (hs : 0 < s) (hp : p.Prime)
    (hl : n.sqrt < p) :
    (core s n.factorial).factorization p = (n / s).factorial.factorization p := by
  have hlog := Nat.log_lt_of_lt_pow' (by decide : 2 ≠ 0) (Nat.sqrt_lt'.mp hl)
  rw [core_val, val_split hp n s, Nat.mul_add_div hs]
  rcases (show Nat.log p n = 0 ∨ Nat.log p n = 1 by omega) with h | h
  · simp [h]
  · simp [h, Nat.div_eq_of_lt (Nat.mod_lt (n / p) hs)]

/-- There are at most sqrt(n) exceptional primes, each contributing at most n. -/
theorem core_factorial_le {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    core s n.factorial ≤ (n / s).factorial * n ^ n.sqrt := by
  let S := Icc 1 n.sqrt
  let T := ∏ p ∈ S, p ^ Nat.log p n
  have hT : 0 < T := prod_pos fun p hp => pow_pos (mem_Icc.mp hp).1 _
  have ht : T ≤ n ^ n.sqrt := by
    refine le_trans (prod_le_prod (s := S) (f := fun p => p ^ Nat.log p n)
      (g := fun _ => n) fun p _ => Nat.pow_log_le_self p hn.ne') ?_
    simp [S]
  refine le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) hT) ?_)
    (Nat.mul_le_mul_left _ ht)
  apply (Nat.factorization_prime_le_iff_dvd (core_pos _ _).ne'
    (Nat.mul_pos (Nat.factorial_pos _) hT).ne').mp
  intro p hp
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) hT.ne', Finsupp.add_apply]
  by_cases hl : n.sqrt < p
  · rw [core_val_large n hs hp hl]
    omega
  · have hpm : p ∈ S := mem_Icc.mpr ⟨hp.pos, le_of_not_gt hl⟩
    exact (core_val_le n hs hp).trans (Nat.add_le_add_left
      ((hp.pow_dvd_iff_le_factorization hT.ne').mp
        (dvd_prod_of_mem (fun q => q ^ Nat.log q n) hpm)) _)

end FactorialHeights
