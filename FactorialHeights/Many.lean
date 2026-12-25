module

public import FactorialHeights.FactorialProducts

@[expose] public section

/-! # Exact criterion for infinitely many solutions with s factorials -/
noncomputable section
namespace FactorialHeights.Near
open Polynomial Filter Finset
variable {d n N s : ℕ} {m : ℤ} {P : ℤ[X]}

def productSolutions (P : ℤ[X]) (s : ℕ) :=
  {z : List ℕ × ℤ | z.1.length = s ∧ P.eval z.2 = facProduct z.1}

lemma large_product (hd : 2 ≤ d) (hp : P.natDegree = d)
    (hi : (productSolutions P s).Infinite) (B : ℕ) :
    ∃ (l : List ℕ) (m : ℤ), l.length=s ∧ P.eval m = facProduct l ∧ B < facProduct l := by
  by_contra! h
  have hf (l : List ℕ) : {m : ℤ | P.eval m = facProduct l}.Finite := by
    have hn : P-C (facProduct l:ℤ) ≠ 0 := sub_ne_zero.mpr (by
      intro he
      rw [he,natDegree_C] at hp
      omega)
    exact (finite_setOfPred_isRoot hn).subset (by
      intro x hx
      change P.eval x = _ at hx
      change IsRoot _ _
      rw [IsRoot,eval_sub,eval_C,hx,sub_self])
  let S := {l : List ℕ | l.length=s ∧ facProduct l ≤ B}
  have hs : S.Finite := bounded_lists s B
  have hb : (⋃ l ∈ S, (fun x : ℤ => (l,x)) '' {m : ℤ | P.eval m = facProduct l}).Finite :=
    hs.biUnion (fun l _ => (hf l).image _)
  apply hi
  refine hb.subset ?_
  rintro ⟨l,m⟩ ⟨hl,he⟩
  exact Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨⟨hl,h l m hl he⟩,m,he,rfl⟩⟩

lemma fixed_height (d H₀ : ℕ) : ∀ᶠ N : ℕ in targets, (H₀:ℝ) ≤ heightLimit N d (1/2) := by
  rcases Nat.eq_zero_or_pos H₀ with rfl|hh
  · exact .of_forall fun _ => by rw [Nat.cast_zero]; unfold heightLimit; positivity
  have he : 0 < (1-1/2)/denom d := div_pos (by norm_num) (denom_pos _)
  filter_upwards [target_pos,target_log.eventually_ge_atTop (ℓ H₀/((1-1/2)/denom d))]
    with N hn hl
  exact (log_to_rpow hn hh _).mpr (((div_le_iff₀ he).mp hl).trans_eq (mul_comm _ _))

lemma pure_necessary (hd : 2 ≤ d) (hp : P.natDegree = d)
    (hi : (productSolutions P s).Infinite) :
    d ≤ s ∧ (0 < P.leadingCoeff ∨ Odd d) ∧
      ∃ c : ℤ, P = C P.leadingCoeff * (X+C c)^d := by
  have hh := (rigidity hd (δ := 1/2) (by norm_num) (by norm_num)).and (fixed_height d (H P))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_inf_principal.mp hh)
  let w := d*H P+2*H P+2
  obtain ⟨l,m,hl,hv,hbig⟩ := large_product hd hp hi (max B (w.factorial^s))
  have hv' : w < largest l := by
    by_contra! h
    have ht := prod_bound l h
    rw [hl] at ht
    exact (not_le_of_gt hbig) (ht.trans (le_max_right _ _))
  obtain ⟨hg,hh'⟩ := hB _ (le_trans (le_max_left _ _) hbig.le) (prod_supported l)
  have he : ((0:ℤ).natAbs:ℝ) ≤ shiftLimit (facProduct l) d (1/2) := by
    unfold shiftLimit heightLimit
    split <;> simp only [Int.natAbs_zero,Nat.cast_zero] <;> positivity
  obtain ⟨⟨t,h⟩,⟨ht,hm,hu⟩,_⟩ := (hg P m 0 hp hh' he).mp (by simpa using hv)
  have f : Frame (facProduct l) d P m t h := frame_of_shift hd hp ht hm hu
  simp only [map_zero,add_zero] at hu
  unfold w at hv'
  have hu' := pure_from_frame f hu (f.integral hd (by omega) (prod_pos l) (largest_dvd l))
  refine ⟨?_,?_,hu'⟩
  · by_contra! hlt
    have h₁ := kappa_product l (by omega : l.length < d) (by omega)
    have h₂ := small_κ f
    omega
  · rcases Nat.even_or_odd d with heven|hodd
    · left
      obtain ⟨c,hc⟩ := hu'
      rw [hc,eval_mul,eval_C,eval_pow] at hv
      have hh₀ : 0 < (facProduct l:ℤ) := by exact_mod_cast prod_pos _
      by_contra! h'
      exact (not_le_of_gt hh₀) (hv ▸ mul_nonpos_of_nonpos_of_nonneg h' (heven.pow_nonneg _))
    exact Or.inr hodd

lemma build_product (hd : 2 ≤ d) (hs : d ≤ s) {a : ℕ} (ha : 0 < a) (B : ℕ) :
    ∃ (l : List ℕ) (u : ℕ), l.length=s ∧ (∀ x ∈ l, B ≤ x) ∧ B < facProduct l ∧
      facProduct l = a * u^d := by
  let k := B+1
  let J := k.factorial^(s-d)
  let w := a*J^(d-1)*k^d
  let v := w-1
  have hk : 0 < k := by unfold k; omega
  have hJ : 0 < J := pow_pos (Nat.factorial_pos _) _
  have hw : k ≤ w := (Nat.le_self_pow (by omega : d ≠ 0) k).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos ha (pow_pos hJ _)))
  have hw' : v+1=w := Nat.sub_add_cancel (hk.trans_le hw)
  have hv : B ≤ v := by unfold k at hw; omega
  let l := (v+1)::(List.replicate (d-1) v ++ List.replicate (s-d) k)
  have hf : facProduct l = a*(v.factorial*J*k)^d := by
    unfold l facProduct
    rw [List.map_cons,List.map_append,List.map_replicate,List.map_replicate,
      List.prod_cons,List.prod_append,List.prod_replicate,List.prod_replicate,Nat.factorial_succ]
    change (v+1)*v.factorial*(v.factorial^(d-1)*J) = _
    rw [hw']
    have hv' : v.factorial*v.factorial^(d-1) = v.factorial^d := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have hj : J^(d-1)*J = J^d := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
    unfold w
    calc
      _ = a*(v.factorial*v.factorial^(d-1))*(J^(d-1)*J)*k^d := by ring
      _ = _ := by rw [hv',hj,mul_pow,mul_pow]; ring
  refine ⟨l,v.factorial*J*k,?_,?_,?_,hf⟩
  · simp only [l,List.length_cons,List.length_append,List.length_replicate]
    omega
  · intro x hx
    simp only [l,List.mem_cons,List.mem_append,List.mem_replicate] at hx
    unfold k at *
    omega
  · have h₁ : k ≤ v.factorial*J*k := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.factorial_pos _) hJ)
    rw [hf]
    exact lt_of_lt_of_le (show B < k from Nat.lt_succ_self _)
      (h₁.trans ((Nat.le_self_pow (by omega : d ≠ 0) _).trans (Nat.le_mul_of_pos_left _ ha)))

lemma product_witnesses (hd : 2 ≤ d) (hp : P.natDegree = d) (hs : d ≤ s)
    (ha : 0 < P.leadingCoeff ∨ Odd d)
    (hform : ∃ c : ℤ, P = C P.leadingCoeff * (X+C c)^d) (B : ℕ) :
    ∃ (l : List ℕ) (m : ℤ), l.length=s ∧ (∀ x ∈ l, B ≤ x) ∧
      B < facProduct l ∧ P.eval m = facProduct l := by
  obtain ⟨l,u,hl,hall,hb,hu⟩ := build_product hd hs (deg_abs_pos hd hp) B
  obtain ⟨c,hc⟩ := hform
  by_cases h : 0 < P.leadingCoeff
  · refine ⟨l,(u:ℤ)-c,hl,hall,hb,?_⟩
    rw [hc,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_C,sub_add_cancel,hu,
      Nat.cast_mul,Nat.cast_pow,Int.natAbs_of_nonneg h.le]
  · have ho := ha.resolve_left h
    refine ⟨l,-(u:ℤ)-c,hl,hall,hb,?_⟩
    rw [hc,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_C,sub_add_cancel,hu,
      Nat.cast_mul,Nat.cast_pow,Int.natCast_natAbs,abs_of_nonpos (le_of_not_gt h),ho.neg_pow]
    ring

theorem infinitely_many_products (hd : 2 ≤ d) (hp : P.natDegree = d) (s : ℕ) :
    (productSolutions P s).Infinite ↔
    d ≤ s ∧ (0 < P.leadingCoeff ∨ Odd d) ∧
      ∃ c : ℤ, P = C P.leadingCoeff * (X+C c)^d := by
  refine ⟨pure_necessary hd hp,?_⟩
  rintro ⟨hs,ha,hform⟩ hf
  obtain ⟨B,hB⟩ := (hf.image (fun z => facProduct z.1)).bddAbove
  obtain ⟨l,m,hl,_,hb,he⟩ := product_witnesses hd hp hs ha hform B
  exact (not_le_of_gt hb) (hB (Set.mem_image_of_mem _ (show (l,m) ∈ productSolutions P s from ⟨hl,he⟩)))

end FactorialHeights.Near
