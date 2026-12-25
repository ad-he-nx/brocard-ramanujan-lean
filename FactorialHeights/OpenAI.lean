module

public import FactorialHeights.ABC
public import OAI.NumberTheory.ABC.Main

@[expose] public section

/-! # OpenAI's classical abc theorem, specialized to the split pair estimate

The imported theorem is the proved solution, not the comparator challenge.
Upstream commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

namespace FactorialHeights
open OAI.NumberTheory.ABC

theorem integer_abc : Conjecture := by
  intro ε hε
  obtain ⟨K,h⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro a b c ha hb hc he hab
  have hac : Nat.Coprime a c := by rw [← he, Nat.coprime_self_add_right]; exact hab
  have hbc : Nat.Coprime b c := by rw [← he, Nat.coprime_add_self_right]; exact hab.symm
  have hp : ({a,b,c} : Set ℕ).Pairwise Nat.Coprime := by
    intro i hi j hj hij
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | contradiction | assumption | exact hab.symm | exact hac.symm | exact hbc.symm
  exact (h a b c ha hb hc hp he).le.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- This is the only abc input needed below for split polynomials. -/
theorem split_pair_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ PairBound δ C := pair_of_abc integer_abc hδ

end FactorialHeights
