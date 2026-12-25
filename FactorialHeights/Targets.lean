module

public import FactorialHeights.Frame
public import FactorialHeights.Scale

@[expose] public section

/-! # Large targets with all prime factors at most v and v! ≤ N

This family is closed under multiplication, even when the number of factors
varies. All thresholds below are uniform over this family. -/
noncomputable section
namespace FactorialHeights.Near
open Filter Finset Polynomial
variable {d n N M : ℕ}

def Supported (N : ℕ) := ∃ v : ℕ, v.factorial ≤ N ∧ ∀ p ∈ N.primeFactors, p ≤ v
def targets : Filter ℕ := atTop ⊓ principal {N | Supported N}

lemma Supported.pos (h : Supported N) : 0 < N := by
  obtain ⟨v,hv,_⟩ := h
  exact (Nat.factorial_pos v).trans_le hv

lemma supported_fact (n : ℕ) : Supported n.factorial :=
  ⟨n,le_rfl,fun _ hp => (Nat.prime_of_mem_primeFactors hp).dvd_factorial.mp
    (Nat.dvd_of_mem_primeFactors hp)⟩

lemma Supported.mul (hN : Supported N) (hM : Supported M) : Supported (N*M) := by
  have hn := hN.pos
  have hm := hM.pos
  obtain ⟨v,hv,hv'⟩ := hN
  obtain ⟨w,hw,hw'⟩ := hM
  refine ⟨max v w,?_,?_⟩
  · rcases le_total v w with h|h
    · rw [max_eq_right h]
      exact hw.trans (Nat.le_mul_of_pos_left _ hn)
    · rw [max_eq_left h]
      exact hv.trans (Nat.le_mul_of_pos_right _ hm)
  · rw [Nat.primeFactors_mul hn.ne' hm.ne']
    intro p hp
    exact (mem_union.mp hp).elim (fun h => le_max_of_le_left (hv' _ h))
      (fun h => le_max_of_le_right (hw' _ h))

theorem supported_product {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Supported (∏ i ∈ s, (f i).factorial) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact supported_fact 0
  | @insert i s hi ih => rw [prod_insert hi]; exact (supported_fact _).mul ih

lemma over_products {p : ℕ → Prop} (hp : ∀ᶠ N in targets, p N) :
    ∃ B : ℕ, ∀ (k : ℕ) (f : Fin k → ℕ),
      B ≤ ∏ i, (f i).factorial → p (∏ i, (f i).factorial) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_inf_principal.mp hp)
  exact ⟨B,fun _ f h => hB _ h (supported_product univ f)⟩

lemma tendsto_fact : Tendsto Nat.factorial atTop targets :=
  tendsto_inf.mpr ⟨tendsto_atTop_mono Nat.self_le_factorial tendsto_id,
    tendsto_principal.mpr (.of_forall supported_fact)⟩

lemma target_log : Tendsto ℓ targets atTop := tendsto_ℓ.mono_left inf_le_left
lemma target_pos : ∀ᶠ N in targets, 0 < N := (eventually_ge_atTop 1).filter_mono inf_le_left
lemma target_large : ∀ᶠ N in targets, 0 < ℓ N := target_log.eventually_gt_atTop 0

lemma target_radical {ε : ℝ} (he : 0 < ε) : ∀ᶠ N in targets, R N ≤ ε * ℓ N := by
  have h : ∀ᶠ v : ℕ in atTop, v * ℓ 4 ≤ ε * L v := by
    filter_upwards [tendsto_ℓ.eventually_ge_atTop (2*ℓ 4/ε), eventually_n_le_L]
      with v h₁ h₂
    have hh := (div_le_iff₀ he).mp h₁
    linarith only [mul_le_mul_of_nonneg_left h₂.2 he.le,
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) v)]
  obtain ⟨B,hB⟩ := eventually_atTop.mp h
  apply eventually_inf_principal.mpr
  filter_upwards [tendsto_ℓ.eventually_ge_atTop (B*ℓ 4/ε)] with N hN hsup
  obtain ⟨v,hv,hs⟩ := (show Supported N from hsup)
  have hr : R N ≤ v * ℓ 4 := by
    rw [← ℓ_pow]
    exact ℓ_mono ((Nat.le_of_dvd (primorial_pos _) (rad_primorial hs)).trans
      (primorial_le_four_pow _))
  apply hr.trans
  rcases le_total B v with hl|hl
  · exact (hB v hl).trans (mul_le_mul_of_nonneg_left (ℓ_mono hv) he.le)
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (ℓ_nonneg 4)).trans
      (((div_le_iff₀ he).mp hN).trans_eq (mul_comm _ _))

lemma kappa_log (hd : 0 < d) (N : ℕ) : ℓ (κ d N) ≤ d * R N := by
  rw [R, ← ℓ_pow, OAI.NumberTheory.ABC.radical, ← prod_pow,κ]
  apply ℓ_mono
  apply Finset.prod_le_prod
  intro p hp
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (Nat.mod_lt _ hd).le

lemma target_kappa (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in targets, ℓ (κ d N) ≤ ε * ℓ N := by
  have hd0 : (0:ℝ) < d := by positivity
  filter_upwards [target_radical (div_pos he hd0)] with N h
  refine (kappa_log (by omega : 0 < d) N).trans ?_
  exact (mul_le_mul_of_nonneg_left h hd0.le).trans_eq (by field_simp)

lemma log_to_rpow {x : ℕ} (hn : 0 < N) (hx : 0 < x) (q : ℝ) :
    (x:ℝ) ≤ (N:ℝ)^q ↔ ℓ x ≤ q * ℓ N := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_rpow (by positivity)]
  rfl

lemma log_le_of_rpow {x : ℕ} (hn : 0 < N) {q : ℝ} (hq : 0 ≤ q)
    (h : (x:ℝ) ≤ (N:ℝ)^q) : ℓ x ≤ q * ℓ N := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · rw [ℓ_zero]
    exact mul_nonneg hq (ℓ_nonneg _)
  · exact (log_to_rpow hn hx q).mp h

lemma le_of_log_le {x : ℕ} (hn : 0 < N) (h : ℓ x ≤ ℓ N) : x ≤ N := by
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · exact Nat.zero_le _
  · exact Nat.cast_le.mp ((Real.log_le_log_iff (by positivity) (by positivity)).mp h)


/-- The two inequalities pay for the two terms in the residual estimate.
This is the main implication of abc used for both ranges of heights. -/
theorem centered_of_bounds (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in targets, ∀ (P : ℤ[X]) (m : ℤ), P.natDegree = d →
      (2*(d:ℝ)+1)*ℓ (H P) ≤ (1-δ)*ℓ N →
      d*ℓ (error N P m)+(2*(d:ℝ)-1)*ℓ (H P) ≤ ((d:ℝ)-1-δ)*ℓ N →
      Centered N d P m := by
  have hd0 : (0:ℝ) < d := by positivity
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  let η := min (δ/(8*d)) 1
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,_,hb⟩ := obstruction hd hη (min_le_right _ _)
  filter_upwards [target_pos,target_large,target_log.eventually_ge_atTop (4*C/δ),
    target_radical (show 0 < δ/(4*d) by positivity)] with N hn hl hh hr P m hp hu he
  have h₁ := (div_le_iff₀ hδ).mp hh
  have h₂ : 4*(d:ℝ)*R N ≤ δ * ℓ N := by
    exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4*(d:ℝ))).trans_eq (by field_simp)
  have h₃ := (le_div_iff₀ (by positivity : 0 < 8*(d:ℝ))).mp
      (show η ≤ δ/(8*d) from min_le_left _ _)
  have hloss : C + d*R N + 2*d*η*ℓ N < δ * ℓ N := by
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ hl.le,mul_pos hδ hl]
  have he' : error N P m ≤ N := by
    apply le_of_log_le hn
    apply le_of_mul_le_mul_left _ hd0
    linarith only [he,hl,mul_pos hδ hl,
      mul_nonneg (by linarith : 0 ≤ 2*(d:ℝ)-1) (ℓ_nonneg (H P))]
  by_contra hf
  rcases hb N P m hn hp he' hf with h|h
  · linarith only [h,hloss,he]
  · linarith only [h,hloss,hu]

lemma unit_interval (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    0 < min ε (1/4) ∧ min ε (1/4) ≤ 1/4 ∧
    0 ≤ (1:ℝ)-1/d-min ε (1/4) := by
  have hd0 : (0:ℝ) < d := by positivity
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h : (1:ℝ)/d ≤ 1/2 := by rw [div_le_iff₀ hd0]; linarith
  exact ⟨by positivity, min_le_right _ _, by linarith [min_le_right ε (1/4)]⟩

theorem window_centered (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in targets, ∀ (P : ℤ[X]) (m : ℤ), P.natDegree = d →
      H P ≤ κ d N → (error N P m:ℝ) ≤ (N:ℝ)^(1-1/(d:ℝ)-ε) →
      Centered N d P m := by
  let δ := min ε (1/4)
  have hδ : 0 < δ := (unit_interval hd he).1
  have hd0 : (0:ℝ) < d := by positivity
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  filter_upwards [target_pos,target_large,centered_of_bounds hd hδ,
    target_kappa hd (show 0 < δ/(2*d+1) by positivity)] with N hn hl hc hk P m hp hh ha
  have hh' : (2*(d:ℝ)+1)*ℓ (H P) ≤ δ*ℓ N :=
    (mul_le_mul_of_nonneg_left ((ℓ_mono hh).trans hk)
      (by positivity : 0 ≤ 2*(d:ℝ)+1)).trans_eq (by field_simp)
  have he' : ℓ (error N P m) ≤ (1-1/d-δ)*ℓ N := by
    refine log_le_of_rpow hn (unit_interval hd he).2.2 (ha.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (sub_le_sub_left (min_le_left _ _) _)
  apply hc P m hp
  · linarith only [hh',hl,mul_le_mul_of_nonneg_right
      (show δ ≤ 1/4 by exact min_le_right _ _) hl.le]
  · have eq : (d:ℝ)*(1-1/d-δ) = d-1-d*δ := by field_simp
    have hh'' := mul_le_mul_of_nonneg_left he' hd0.le
    rw [← mul_assoc,eq] at hh''
    linarith only [hh',hh'',ℓ_nonneg (H P),mul_le_mul_of_nonneg_right hd2
      (mul_pos hδ hl).le]
end FactorialHeights.Near
