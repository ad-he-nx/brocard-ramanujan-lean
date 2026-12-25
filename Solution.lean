module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import FactorialHeights.Distance
public import FactorialHeights.Rigidity
public import FactorialHeights.Shift
public import FactorialHeights.Many
public import FactorialHeights.MonicRange

/-! # Finiteness in the generalized Brocard–Ramanujan problem -/

@[expose] public noncomputable section
namespace BrocardRamanujan
open Polynomial Filter Finset

/-- Finiteness for a fixed integer polynomial of degree at least two. -/
theorem factorial_finiteness (P : ℤ[X]) (hd : 2 ≤ P.natDegree) :
    {t : ℕ × ℤ | P.eval t.2 = t.1.factorial}.Finite :=
  FactorialHeights.factorial_finiteness P hd

/-- Finiteness for the classical equation n! + 1 = m². -/
theorem classical_finiteness :
    {t : ℕ × ℤ | (t.1.factorial : ℤ) + 1 = t.2 ^ 2}.Finite := by
  have h := factorial_finiteness (X ^ 2 - C 1) (by rw [natDegree_X_pow_sub_C])
  exact h.subset fun t ht => by
    change (X ^ 2 - C (1 : ℤ)).eval t.2 = (t.1.factorial : ℤ)
    change (t.1.factorial : ℤ) + 1 = t.2 ^ 2 at ht
    simpa only [eval_sub, eval_pow, eval_X, eval_C] using sub_eq_of_eq_add ht.symm

/-- The lower bound holds for every integer argument. On each side of the
factorial there is a polynomial value within the upper bound. -/
theorem factorial_distance (P : ℤ[X]) (hd : 2 ≤ P.natDegree)
    (hu : ∀ b : ℤ, ∃ m : ℤ, b < P.eval m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∀ m : ℤ, (n.factorial : ℝ) ^ (1 - 1 / (P.natDegree : ℝ) - ε) <
        (((n.factorial : ℤ) - P.eval m).natAbs : ℝ)) ∧
      ∃ x y : ℤ, P.eval x < (n.factorial : ℤ) ∧ (n.factorial : ℤ) < P.eval y ∧
        (((n.factorial : ℤ) - P.eval x).natAbs : ℝ) ≤
          (n.factorial : ℝ) ^ (1 - 1 / (P.natDegree : ℝ) + ε) ∧
        (((n.factorial : ℤ) - P.eval y).natAbs : ℝ) ≤
          (n.factorial : ℝ) ^ (1 - 1 / (P.natDegree : ℝ) + ε) :=
  FactorialHeights.Near.factorial_distance P hd hu he

/-- For a polynomial bounded above, a maximum gives the nearest value
to every sufficiently large factorial. -/
theorem bounded_distance (P : ℤ[X]) (hu : ∃ b : ℤ, ∀ m : ℤ, P.eval m ≤ b) :
    ∃ z : ℤ, (∀ m : ℤ, P.eval m ≤ P.eval z) ∧
      ∀ᶠ n : ℕ in atTop,
        (((n.factorial : ℤ) - P.eval z).natAbs : ℤ) = (n.factorial : ℤ) - P.eval z ∧
        ∀ m : ℤ, ((n.factorial : ℤ) - P.eval z).natAbs ≤
          ((n.factorial : ℤ) - P.eval m).natAbs := by
  obtain ⟨b, hb⟩ := hu
  exact FactorialHeights.Near.bounded_distance P fun h =>
    let ⟨m, hm⟩ := h b
    (hb m).not_gt hm

/-- The maximum absolute value of a coefficient. -/
def height (P : ℤ[X]) : ℕ := P.support.sup fun i => (P.coeff i).natAbs

/-- The dth-power-free part of N. -/
def κ (d N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p % d)

/-- For positive N and d, the largest u with u^d dividing N. -/
def core (d N : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / d)

/-- The least coefficient height is unchanged throughout the error window,
including exact representations at T = 0. -/
theorem factorial_minimum {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ T : ℝ, 0 ≤ T → T ≤ (n.factorial : ℝ) ^ (1 - 1 / (d : ℝ) - ε) →
      IsLeast {u : ℕ | ∃ (P : ℤ[X]) (m : ℤ), P.natDegree = d ∧
        (((n.factorial : ℤ) - P.eval m).natAbs : ℝ) ≤ T ∧ height P = u} (κ d n.factorial) :=
  FactorialHeights.Near.factorial_minimum hd he

/-- Polynomial and argument pairs of height κ with signed error r. -/
def solutions (N d : ℕ) (r : ℤ) : Set (ℤ[X] × ℤ) :=
  {p | p.1.natDegree = d ∧ height p.1 = κ d N ∧ p.1.eval p.2 = (N : ℤ) + r}

/-- The full set of minimizing pairs in the error window. -/
theorem minimizing_pairs {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, (r.natAbs : ℝ) ≤ (n.factorial : ℝ) ^ (1 - 1 / (d : ℝ) - ε) →
      ∀ p : ℤ[X] × ℤ, p ∈ solutions n.factorial d r ↔
        ∃ (t : ℤ) (Q : ℤ[X]), t.natAbs = 1 ∧
          (Q.natDegree ≤ d - 2 ∧ height Q ≤ κ d n.factorial) ∧
          Q.eval (core d n.factorial : ℤ) = r ∧
          p = ((C (κ d n.factorial : ℤ) * X ^ d + Q).comp (C t * X), t * core d n.factorial) :=
  FactorialHeights.Near.tendsto_fact.eventually (FactorialHeights.Near.window_pairs hd he)

/-- Each attained error in the window occurs for exactly two minimizing pairs. -/
theorem two_per_error {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, (r.natAbs : ℝ) ≤ (n.factorial : ℝ) ^ (1 - 1 / (d : ℝ) - ε) →
      (solutions n.factorial d r).Nonempty → (solutions n.factorial d r).ncard = 2 :=
  FactorialHeights.Near.tendsto_fact.eventually (FactorialHeights.Near.two_per_error hd he)

/-- Rigidity at small height, allowing a shift r of the factorial. -/
theorem factorial_rigidity {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : ℤ[X]) (m r : ℤ), P.natDegree = d →
      (height P : ℝ) ≤ (n.factorial : ℝ) ^ ((1 - δ) / (2 * (d : ℝ) + 1)) →
      (r.natAbs : ℝ) ≤ (if d = 2 then (n.factorial : ℝ) ^ ((1 - δ) / (2 * (d : ℝ) + 1))
        else (n.factorial : ℝ) ^ ((2 - δ) / (2 * (d : ℝ) + 1))) →
      (P.eval m = (n.factorial : ℤ) + r ↔ ∃! z : ℤ × ℤ,
        z.1 ≠ 0 ∧ z.1 * m + z.2 = core d n.factorial ∧
        P = C (κ d n.factorial : ℤ) * (C z.1 * X + C z.2) ^ d + C r) :=
  FactorialHeights.Near.factorial_rigidity hd hδ hδ'

/-- The height of the polynomial κ(X + h)^d + r. -/
def shiftHeight (N d : ℕ) (r h : ℤ) : ℕ :=
  max (κ d N * (Icc 1 d).sup (fun i => d.choose i * h.natAbs ^ (d - i)))
    ((κ d N : ℤ) * h ^ d + r).natAbs

/-- For sufficiently large products of factorials and small prescribed shifts,
a translate of the monomial plus the shift attains the least height. -/
theorem shifted_minimum {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ B : ℕ, ∀ (k : ℕ) (f : Fin k → ℕ), B ≤ ∏ i, (f i).factorial →
      let N := ∏ i, (f i).factorial
      ∀ r : ℤ, (r.natAbs : ℝ) ≤ (N : ℝ) ^ ((1 - δ) / (2 * (d : ℝ) + 1)) →
        IsLeast {u : ℕ | ∃ (P : ℤ[X]) (m : ℤ), P.natDegree = d ∧ P.eval m = (N : ℤ) + r ∧
          height P = u} (sInf (Set.range (shiftHeight N d r))) :=
  FactorialHeights.Near.over_products (FactorialHeights.Near.shifted_minimum hd hδ hδ')

/-- Classification of polynomials representing products of s factorials
for infinitely many tuples of arguments. -/
theorem infinitely_many_products (P : ℤ[X]) {d : ℕ} (hd : 2 ≤ d)
    (hp : P.natDegree = d) (s : ℕ) :
    {z : List ℕ × ℤ | z.1.length = s ∧ P.eval z.2 = (z.1.map Nat.factorial).prod}.Infinite ↔
      d ≤ s ∧ (0 < P.leadingCoeff ∨ Odd d) ∧
        ∃ c : ℤ, P = C P.leadingCoeff * (X + C c) ^ d :=
  FactorialHeights.Near.infinitely_many_products hd hp s

/-- The difference between the next square strictly above 4N and 4N. -/
def squareGap (N : ℕ) : ℤ := (((4 * (N : ℤ)).toNat.sqrt : ℤ) + 1) ^ 2 - 4 * (N : ℤ)

/-- The least height of a monic quadratic representing n!, with its
approximation in terms of the next square above 4n!. -/
theorem monic_quadratic_minimum {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ Y : ℕ,
      IsLeast {u : ℕ | ∃ (P : ℤ[X]) (m : ℤ), P.natDegree = 2 ∧ P.Monic ∧
        P.eval m = n.factorial ∧ height P = u} Y ∧
      (n.factorial : ℝ) ^ ((1 : ℝ) / 4 - ε) ≤ Y ∧ (Y : ℝ) ≤ (n.factorial : ℝ) ^ ((1 : ℝ) / 4 + ε) ∧
      |(Y : ℝ) - Real.sqrt (squareGap n.factorial : ℝ)| ≤ 2 :=
  FactorialHeights.Near.Quad.factorial_monic_quadratic he

end BrocardRamanujan

#print axioms BrocardRamanujan.factorial_finiteness
#print axioms BrocardRamanujan.classical_finiteness
#print axioms BrocardRamanujan.factorial_distance
#print axioms BrocardRamanujan.bounded_distance
#print axioms BrocardRamanujan.factorial_minimum
#print axioms BrocardRamanujan.minimizing_pairs
#print axioms BrocardRamanujan.two_per_error
#print axioms BrocardRamanujan.factorial_rigidity
#print axioms BrocardRamanujan.shifted_minimum
#print axioms BrocardRamanujan.infinitely_many_products
#print axioms BrocardRamanujan.monic_quadratic_minimum
