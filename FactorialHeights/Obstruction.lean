module

public import FactorialHeights.Tail
public import FactorialHeights.Separation

@[expose] public section

/-! # A necessary inequality for a near miss

The assertion is finite and uniform over all targets N. Both the coefficient height
and the distance appear in the obstruction. The constant depends only on d and η. -/

noncomputable section
namespace FactorialHeights.Near
open Polynomial Finset
variable {d n N : ℕ} {a b m : ℤ} {P : ℤ[X]}

def Centered (N d : ℕ) (P : ℤ[X]) (m : ℤ) : Prop :=
  scale d P.leadingCoeff * (N:ℤ) = center d P.leadingCoeff (P.coeff (d-1)) m ^ d

lemma R_le_log (x : ℕ) : R x ≤ ℓ x := by
  obtain rfl|hx := Nat.eq_zero_or_pos x
  · simp [R,OAI.NumberTheory.ABC.radical]
  · exact R_le hx

lemma scale_log (hd : 2 ≤ d) (ha : 0 < a.natAbs) :
    ℓ (scale d a).natAbs = d * ℓ d + ((d:ℝ)-1) * ℓ a.natAbs := by
  have hd' : 0 < d := by omega
  rw [scale_abs hd,ℓ_mul (by positivity) (by positivity),ℓ_pow,ℓ_pow,
    Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]

lemma scale_R (hd : 2 ≤ d) (ha : 0 < a.natAbs) :
    R (scale d a).natAbs ≤ ℓ d + ℓ a.natAbs := by
  have hd' : 0 < d := by omega
  rw [scale_abs hd]
  exact (R_mul (by positivity) (by positivity)).trans (add_le_add
    ((R_pow_le _ _).trans (R_le_log _)) ((R_pow_le _ _).trans (R_le_log _)))

lemma size_log (hd : 2 ≤ d) (hp : P.natDegree = d) (hn : 0 < N)
    (hu : ℓ P.leadingCoeff.natAbs + d * ℓ (H P) ≤ ℓ N) (he : error N P m ≤ N) :
    ℓ P.leadingCoeff.natAbs + d * ℓ (size P m) ≤ ℓ N + d * ℓ 2 := by
  have hP := ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
  have hh := H_pos hP
  have ha := deg_abs_pos hd hp
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) ≤ d := by positivity
  by_cases hm : 2*H P < m.natAbs
  · have hh' : (P.eval m).natAbs ≤ 2*N := by
      have ht := Int.natAbs_sub_le (N:ℤ) ((N:ℤ)-P.eval m)
      rw [sub_sub_cancel, Int.natAbs_natCast] at ht
      unfold error at he
      omega
    have hs : P.leadingCoeff.natAbs * size P m ^ d ≤ 2*(2*N) := by
      rw [size,max_eq_right (by unfold arg; omega : H P ≤ arg m),← hp]
      exact (leading_dominates_strong hP hm).le.trans (Nat.mul_le_mul_left _ hh')
    have hl := ℓ_mono hs
    rw [ℓ_mul ha (pow_pos (size_pos _ _) _),ℓ_pow,ℓ_mul (by decide) (by positivity),
      ℓ_mul (by decide) hn] at hl
    linarith [mul_le_mul_of_nonneg_right hd' (ℓ_nonneg 2)]
  · have hs : size P m ≤ 2*H P := by unfold size arg; omega
    have hl := ℓ_mono hs
    rw [ℓ_mul (by decide) hh] at hl
    linarith [mul_le_mul_of_nonneg_left hl hd0,
      mul_nonneg hd0 (ℓ_nonneg (H P)), ℓ_mono (show P.leadingCoeff.natAbs ≤ H P from coeff_le P _)]

lemma log_add {x y : ℕ} : ℓ (x+y) ≤ ℓ 2 + max (ℓ x) (ℓ y) := by
  by_cases h : 0 < max x y
  · have ht := ℓ_mono (show x+y ≤ 2*max x y by omega)
    rw [ℓ_mul (by decide) h, Monotone.map_max (fun _ _ h' => ℓ_mono h')] at ht
    exact ht
  · have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    simpa [hx,hy] using ℓ_nonneg 2

lemma log_mul_le (x y : ℕ) : ℓ (x*y) ≤ ℓ x + ℓ y := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · simp [ℓ_nonneg]
  rcases Nat.eq_zero_or_pos y with rfl|hy
  · simp [ℓ_nonneg]
  exact (ℓ_mul hx hy).le

lemma log_diff (hd : 2 ≤ d) (hp : P.natDegree = d) (N : ℕ) (m : ℤ) :
    let a := P.leadingCoeff
    let D := scale d a
    let z := center d a (P.coeff (d-1)) m
    ℓ (D*N-z^d).natAbs ≤ ℓ 2 + max (ℓ D.natAbs + ℓ (error N P m))
      (ℓ (F d) + (2*ℓ (H P) + ((d:ℝ)-2)*(ℓ a.natAbs + ℓ (size P m)))) := by
  intro a D z
  have ha : 0 < a.natAbs := deg_abs_pos hd hp
  have hh := H_pos (ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree))
  have hs := size_pos P m
  have he : D * (N:ℤ) - z^d = D*((N:ℤ)-P.eval m) + (D * P.eval m-z^d) := by ring
  rw [he]
  refine (ℓ_mono (Int.natAbs_add_le _ _)).trans (log_add.trans (add_le_add le_rfl
    (max_le_max ?_ ?_)))
  · rw [Int.natAbs_mul]
    exact log_mul_le _ _
  · have hb := ℓ_mono (tail_bound hd hp m)
    change ℓ (D * P.eval m-z^d).natAbs ≤ ℓ (F d * (H P^2 * (a.natAbs * size P m)^(d-2))) at hb
    rw [ℓ_mul (F_pos hd) (by positivity),ℓ_mul (by positivity) (by positivity),
        ℓ_pow,ℓ_pow,ℓ_mul ha hs,Nat.cast_sub hd,Nat.cast_ofNat] at hb
    exact hb


private lemma combine {d K T U L E G J t : ℝ} (hd : 2 ≤ d)
    (ht : K+d*T ≤ L+d*t) (ht0 : 0 ≤ t)
    (h : L ≤ G+J+K+T+max E (2*U+(d-2)*T-K)) :
    (d-1)*(L-K) ≤ d*(E+J) + (d*G + d^2*t) ∨
    L-K ≤ d*(2*U+J-K) + (d*G + d^2*t) := by
  have hd0 : 0 ≤ d := by linarith
  rcases le_total (2*U+(d-2)*T-K) E with h₁ | h₁
  · rw [max_eq_left h₁] at h
    left
    linarith only [mul_le_mul_of_nonneg_left h hd0,ht,
      mul_nonneg (mul_nonneg hd0 (by linarith : 0 ≤ d-1)) ht0]
  · rw [max_eq_right h₁] at h
    right
    linarith only [mul_le_mul_of_nonneg_left h hd0,
      mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ d-1),mul_nonneg hd0 ht0]

/-- Log of the product of primes in A which are absent from N. -/
def fresh (A N : ℕ) := R (A*N) - R N

lemma fresh_bounds {A : ℕ} (ha : 0 < A) (hn : 0 < N) :
    0 ≤ fresh A N ∧ fresh A N ≤ ℓ A := by
  unfold fresh
  exact ⟨sub_nonneg.mpr (R_dvd (dvd_mul_left _ _) (Nat.mul_pos ha hn)),
    sub_le_iff_le_add.mpr ((R_mul ha hn).trans (add_le_add (R_le ha) le_rfl))⟩

lemma fresh_rad (hd : 2 ≤ d) (ha : 0 < a.natAbs) (hn : 0 < N) :
    R ((scale d a).natAbs*N) ≤ ℓ d + fresh a.natAbs N + R N := by
  have hd' : 0 < d := by omega
  have h : a.natAbs^(d-1)*N ∣ (a.natAbs*N)^d := by
    rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (Nat.sub_le _ _)) (dvd_pow (dvd_refl N) hd'.ne')
  have hh := (R_dvd h (by positivity)).trans (R_pow_le _ _)
  rw [scale_abs hd,mul_assoc,fresh,add_assoc,sub_add_cancel]
  exact (R_mul (by positivity) (by positivity)).trans
    (add_le_add ((R_pow_le _ _).trans (R_le hd')) hh)

def overhead (d : ℕ) (C : ℝ) : ℝ :=
  d*(C + ((d:ℝ)+1)*ℓ d + ℓ (d+1) + ℓ 2 + ℓ (F d)) + (d:ℝ)^2*ℓ 2

/-- The version tracking new primes in the leading coefficient. -/
theorem sharp_obstruction (hd : 2 ≤ d) {η C : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (h : Separated η C) (hn : 0 < N) (hp : P.natDegree = d)
    (hu : ℓ P.leadingCoeff.natAbs + d*ℓ (H P) ≤ ℓ N)
    (he : error N P m ≤ N) (hne : ¬ Centered N d P m) :
    let K := ℓ P.leadingCoeff.natAbs
    let J := fresh P.leadingCoeff.natAbs N
    let loss := overhead d C + d * R N + 2*d*η*ℓ N
    ((d:ℝ)-1)*(ℓ N-K) ≤ d*(ℓ (error N P m)+J) + loss ∨
    ℓ N-K ≤ d*(2*ℓ (H P)+J-K) + loss := by
  intro K J loss
  let c := C + ((d:ℝ)+1)*ℓ d + ℓ (d+1) + ℓ 2 + ℓ (F d)
  have hd0 : (0:ℝ) ≤ d := by positivity
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  let a := P.leadingCoeff
  let D := scale d a
  let z := center d a (P.coeff (d-1)) m
  have ha : 0 < a.natAbs := deg_abs_pos hd hp
  have hD : 0 < D.natAbs := Int.natAbs_pos.mpr (scale_ne (by omega) (Int.natAbs_pos.mp ha))
  have hk : ℓ a.natAbs ≤ ℓ (H P) := ℓ_mono (coeff_le P _)
  have ht := size_log hd hp hn hu he
  let G := c + R N + 2*η*ℓ N
  have hloss : loss = d*G + (d:ℝ)^2*ℓ 2 := by unfold loss overhead G c; ring
  rw [hloss]
  apply combine hd2 ht (ℓ_nonneg 2)
  have hab := h (D*(N:ℤ)) (z^d) hne
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow,
    ℓ_mul hD hn] at hab
  have hx := (mul_le_mul_of_nonneg_left (le_max_left _ _)
    (sub_nonneg.mpr hη')).trans hab
  have hry := (R_pow_le z.natAbs d).trans ((R_le_log _).trans (ℓ_mono (centered_abs hd hp m)))
  change R (z.natAbs ^ d) ≤ ℓ ((d+1)*(a.natAbs*size P m)) at hry
  rw [ℓ_mul (Nat.succ_pos _) (Nat.mul_pos ha (size_pos _ _)),ℓ_mul ha (size_pos _ _)] at hry
  have hrx : R (D.natAbs*N) ≤ ℓ d + J + R N := fresh_rad hd ha hn
  have hdiff : ℓ (D*N-z^d).natAbs ≤ ℓ 2 + max (ℓ D.natAbs + ℓ (error N P m))
      (ℓ (F d) + (2*ℓ (H P) + ((d:ℝ)-2)*(ℓ a.natAbs + ℓ (size P m)))) :=
    log_diff hd hp N m
  have hs : ℓ D.natAbs = d * ℓ d + ((d:ℝ)-1)*ℓ a.natAbs := scale_log hd ha
  have ht' : ((d:ℝ)-1) * ℓ a.natAbs ≤ ℓ N := by
    linarith only [hu, mul_le_mul_of_nonneg_left hk (show 0 ≤ (d:ℝ)-1 by linarith),
      ℓ_nonneg (H P),ℓ_nonneg a.natAbs]
  have hl : η * (ℓ D.natAbs + ℓ N) ≤ d * ℓ d + 2*η*ℓ N := by
    linarith only [congrArg (fun x => η*x) hs, mul_le_mul_of_nonneg_left ht' hη.le,
      mul_le_mul_of_nonneg_right hη' (mul_nonneg hd0 (ℓ_nonneg d))]
  have hgap : ℓ (D*N-z^d).natAbs ≤ ℓ 2 + ℓ D.natAbs + ℓ (F d) +
      max (ℓ (error N P m)) (2*ℓ (H P)+((d:ℝ)-2)*ℓ (size P m)-ℓ a.natAbs) := by
    refine hdiff.trans ?_
    rw [add_assoc (ℓ 2 + _), add_assoc (ℓ 2)]
    apply add_le_add le_rfl
    apply max_le
    · linarith only [ℓ_nonneg (F d), le_max_left (ℓ (error N P m))
        (2*ℓ (H P)+((d:ℝ)-2)*ℓ (size P m)-ℓ a.natAbs)]
    · linarith only [hs,mul_nonneg hd0 (ℓ_nonneg d), le_max_right (ℓ (error N P m))
        (2*ℓ (H P)+((d:ℝ)-2)*ℓ (size P m)-ℓ a.natAbs)]
  unfold G c
  change ℓ N ≤ _ + J + ℓ a.natAbs + _ + max _ (_ - ℓ a.natAbs)
  linarith only [hgap,hx,hry,hrx,hl]

theorem obstruction_at (hd : 2 ≤ d) {η C : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hC : 0 ≤ C) (h : Separated η C) :
    0 ≤ overhead d C ∧ ∀ (N : ℕ) (P : ℤ[X]) (m : ℤ), 0 < N → P.natDegree = d →
      error N P m ≤ N → ¬ Centered N d P m →
      let loss := overhead d C + d * R N + 2*d*η*ℓ N
      ((d:ℝ)-1)*ℓ N ≤ d*ℓ (error N P m) + (2*d-1)*ℓ (H P) + loss ∨
      ℓ N ≤ (2*(d:ℝ)+1)*ℓ (H P) + loss := by
  let c := C + ((d:ℝ)+1)*ℓ d + ℓ (d+1) + ℓ 2 + ℓ (F d)
  have hc : 0 ≤ c := by
    have := ℓ_nonneg d
    have := ℓ_nonneg (d+1)
    have := ℓ_nonneg 2
    have := ℓ_nonneg (F d)
    unfold c
    positivity
  have hd0 : (0:ℝ) ≤ d := by positivity
  refine ⟨add_nonneg (mul_nonneg hd0 hc)
    (mul_nonneg (sq_nonneg _) (ℓ_nonneg _)), ?_⟩
  intro N P m hn hp he hne loss
  have hnn : 0 ≤ loss := by
    have : 0 ≤ R N := ℓ_nonneg _
    have hl := ℓ_nonneg N
    have ht := ℓ_nonneg 2
    unfold loss overhead
    change 0 ≤ d * c + (d:ℝ)^2 * ℓ 2 + d * R N + 2 * d * η * ℓ N
    positivity
  by_cases hu : (2*(d:ℝ)+1)*ℓ (H P) ≤ ℓ N
  swap
  · right
    linarith only [hu,hnn]
  have hk : ℓ P.leadingCoeff.natAbs ≤ ℓ (H P) := ℓ_mono (coeff_le P _)
  have hj := (fresh_bounds (deg_abs_pos hd hp) hn).2
  have hv : ℓ P.leadingCoeff.natAbs + d*ℓ (H P) ≤ ℓ N := by
    linarith only [hk,hu,mul_nonneg hd0 (ℓ_nonneg (H P))]
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  rcases sharp_obstruction hd hη hη' h hn hp hv he hne with hh | hh
  · left
    linarith only [hh,mul_le_mul_of_nonneg_left hj hd0,
      mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ 2*(d:ℝ)-1)]
  · right
    linarith only [hh,mul_le_mul_of_nonneg_left hj hd0,hk]

/-- A nonzero difference between the two powers forces one of two explicit
inequalities. No restriction on the prime support of N is imposed. -/
theorem obstruction (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (P : ℤ[X]) (m : ℤ), 0 < N → P.natDegree = d →
      error N P m ≤ N → ¬ Centered N d P m →
      let loss := C + d * R N + 2*d*η*ℓ N
      ((d:ℝ)-1)*ℓ N ≤ d*ℓ (error N P m) + (2*d-1)*ℓ (H P) + loss ∨
      ℓ N ≤ (2*(d:ℝ)+1)*ℓ (H P) + loss := by
  obtain ⟨C,hC,h⟩ := radical_separation hη
  exact ⟨overhead d C,obstruction_at hd hη hη' hC h⟩
end FactorialHeights.Near
