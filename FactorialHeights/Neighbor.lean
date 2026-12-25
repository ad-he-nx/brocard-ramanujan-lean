module

public import FactorialHeights.Separation

@[expose] public section

/-! # The two discriminants that suffice for a quadratic
All inequalities in the finite calculation are over the integers. -/
noncomputable section
namespace FactorialHeights.Near.Quad
open Polynomial
variable {a S c b Y : ℤ}

def above (S : ℤ) := (S.toNat.sqrt:ℤ)+1
def below (S : ℤ) := ((S-1).toNat.sqrt:ℤ)

def Test (a S Y c : ℤ) : Prop :=
  c^2 ≠ S ∧ ∃ b : ℤ, 2*a ∣ c-b ∧ |b| ≤ Y ∧ |b^2-(c^2-S)| ≤ 4*a*Y

lemma sqrt_enc (h : 0 ≤ S) :
    (S.toNat.sqrt:ℤ)^2 ≤ S ∧ S < ((S.toNat.sqrt:ℤ)+1)^2 := by
  have hh := Nat.sqrt_le S.toNat
  have hl := Nat.lt_succ_sqrt S.toNat
  have h₁ : (S.toNat.sqrt:ℤ)*(S.toNat.sqrt:ℤ) ≤ S.toNat := by exact_mod_cast hh
  have h₂ : (S.toNat:ℤ) < ((S.toNat.sqrt:ℤ)+1)*((S.toNat.sqrt:ℤ)+1) := by exact_mod_cast hl
  rw [Int.toNat_of_nonneg h] at h₁ h₂
  simpa only [sq] using And.intro h₁ h₂

lemma above_enc (hs : 0 < S) :
    0 < above S ∧ (above S-1)^2 ≤ S ∧ S < (above S)^2 := by
  unfold above
  rw [add_sub_cancel_right]
  exact ⟨by omega,sqrt_enc hs.le⟩

lemma below_enc (hs : 0 < S) :
    0 ≤ below S ∧ (below S)^2 < S ∧ S ≤ (below S+1)^2 := by
  have ⟨h₁,h₂⟩ := sqrt_enc (show 0 ≤ S-1 by omega)
  unfold below
  exact ⟨by omega,by omega,by omega⟩

lemma interval (ha : 0 < a) (c X : ℤ) : ∃ b : ℤ, 2*a ∣ c-b ∧ X-2*a < b ∧ b ≤ X := by
  have hm := Int.emod_nonneg (X-c) (by omega : 2*a ≠ 0)
  have ht := Int.emod_lt_of_pos (X-c) (by omega : 0 < 2*a)
  refine ⟨X-(X-c)%(2*a),?_,by omega,by omega⟩
  rw [show c-(X-(X-c)%(2*a)) = -((X-c)-(X-c)%(2*a)) by ring]
  exact dvd_neg.mpr Int.dvd_self_sub_emod

lemma small_residue (ha : 0 < a) (c : ℤ) : ∃ b : ℤ, 2*a ∣ c-b ∧ |b| ≤ a := by
  obtain ⟨b,hb,hl,hr⟩ := interval ha c a
  exact ⟨b,hb,abs_le.mpr ⟨by omega,hr⟩⟩

lemma near_zero (ha : 0 < a) (hy : a ≤ Y) (hs : S < c^2) (hd : c^2-S ≤ 4*a*Y) :
    Test a S Y c := by
  obtain ⟨b,hb,ht⟩ := small_residue ha c
  have h₁ := sq_le_sq.mpr (ht.trans (le_abs_self a))
  refine ⟨hs.ne',b,hb,ht.trans hy,abs_le.mpr ?_⟩
  constructor <;> nlinarith [sq_nonneg b]

lemma near_square (ha : 0 < a) (hy : a ≤ Y) (hs : S < c^2) (hd : c^2-S ≤ Y^2) :
    Test a S Y c := by
  by_cases h : c^2-S ≤ 4*a*Y
  · exact near_zero ha hy hs h
  let D := c^2-S
  let x := (D.toNat.sqrt:ℤ)
  have hD : 0 < D := sub_pos.mpr hs
  have hx : 0 ≤ x := by unfold x; omega
  have hx₀ : x^2 ≤ D ∧ D < (x+1)^2 := sqrt_enc hD.le
  have hx₁ : 2*a ≤ x := by
    by_contra! h'
    have h₁ : (x+1)^2 ≤ (2*a)^2 := by
      exact pow_le_pow_left₀ (by omega) (by omega) _
    change ¬ D ≤ _ at h
    nlinarith [hx₀.2]
  have hx₂ : x ≤ Y := by
    change D ≤ Y^2 at hd
    nlinarith [hx₀.1]
  obtain ⟨b,hb,hb₁,hb₂⟩ := interval ha c x
  have hb₀ : 0 ≤ b := by omega
  have hb' : b ≤ Y := by omega
  have hl := (pow_le_pow_left₀ hb₀ hb₂ 2).trans hx₀.1
  let z := min (x+1) Y
  have hz : D ≤ z^2 := by
    change D ≤ Y^2 at hd
    unfold z
    rcases le_total (x+1) Y with hh|hh
    · rw [min_eq_left hh]
      exact hx₀.2.le
    · rwa [min_eq_right hh]
  have hzi : z-b ≤ 2*a := by unfold z; omega
  have hz' : z+b ≤ 2*Y := by unfold z; omega
  have hh := mul_le_mul hzi hz' (by unfold z; omega) (by omega)
  refine ⟨hs.ne',b,hb,abs_le.mpr ⟨by omega,hb'⟩,?_⟩
  change |b^2-D| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  nlinarith

theorem neighbors (ha : 0 < a) (hy : a ≤ Y) (hs : 0 < S)
    (hc : 0 ≤ c) (h : Test a S Y c) :
    Test a S Y (below S) ∨ Test a S Y (above S) := by
  obtain ⟨hu₀,hu₁,hu₂⟩ := above_enc hs
  obtain ⟨hl₀,hl₁,hl₂⟩ := below_enc hs
  by_cases h₁ : (above S)^2-S ≤ 4*a*Y
  · exact Or.inr (near_zero ha hy hu₂ h₁)
  by_cases h₂ : (above S)^2-S ≤ Y^2
  · exact Or.inr (near_square ha hy hu₂ h₂)
  by_cases h₃ : c=above S
  · exact Or.inr (h₃ ▸ h)
  by_cases h₄ : c=below S
  · exact Or.inl (h₄ ▸ h)
  obtain ⟨hne,b,_,hb,ht⟩ := h
  have hb' := sq_le_sq.mpr (hb.trans (le_abs_self Y))
  have ⟨ht₁,ht₂⟩ := abs_le.mp ht
  have hu₃ : (above S)^2-S ≤ 2*above S-1 := by linarith
  have hc' : c < above S := by
    by_contra! hh
    have hh' : above S+1 ≤ c := by omega
    have hsq := pow_le_pow_left₀ (by omega : 0 ≤ above S+1) hh' 2
    linarith
  have hc₂ : c < below S := by
    have hh := pow_le_pow_left₀ hc (by omega : c ≤ above S-1) 2
    have hle : c^2 < S := lt_of_le_of_ne (hh.trans hu₁) hne
    by_contra! hh'
    have hh'' := pow_le_pow_left₀ (by omega : 0 ≤ below S+1) (by omega : below S+1 ≤ c) 2
    linarith
  have hclose : above S ≤ below S+2 := by
    by_contra! ht
    have hh := pow_le_pow_left₀ (by omega : 0 ≤ below S+2) (by omega : below S+2 ≤ above S-1) 2
    nlinarith
  have hg : a^2 ≤ (below S)^2 - c^2 := by
    have hh := pow_le_pow_left₀ hc (by omega : c ≤ below S-1) 2
    have h₅ : 4*a*Y-3 ≤ 2*below S-1 := by omega
    nlinarith [show 1 ≤ a by omega]
  left
  obtain ⟨e,he,he'⟩ := small_residue ha (below S)
  have hh := sq_le_sq.mpr (he'.trans (le_abs_self a))
  refine ⟨hl₁.ne,e,he,he'.trans hy,abs_le.mpr ?_⟩
  constructor <;> nlinarith [sq_nonneg b,sq_nonneg e]

end FactorialHeights.Near.Quad
