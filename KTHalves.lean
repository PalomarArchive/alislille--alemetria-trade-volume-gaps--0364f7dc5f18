module

public import KTCounting

@[expose] public section
namespace GapsVerification
section
variable {n k j p : ℕ} {W Y : Finset (Cube n)} {a : RMVec n}
    {L : RMVec n →ₗ[ZMod 2] RMVec (p+1)} {i : Fin (p+1)}
    {U : Submodule (ZMod 2) (RMVec n)}

def ktLabels (i : Fin (p+1)) :=
  (Finset.univ.filter (fun t : RMVec (p+1) => t i = 0)).erase 0

lemma kt_labels_mem {t : RMVec (p+1)} : t ∈ ktLabels i ↔ t ≠ 0 ∧ t i = 0 := by
  simp [ktLabels]

lemma kt_labels_count (i : Fin (p+1)) : (ktLabels i).card+1 = 2^p := by
  unfold ktLabels
  rw [Finset.card_erase_add_one (by simp)]
  have h : (Finset.univ : Finset (RMVec p)).card = 2^p := by simp [RMVec]
  rw [←h]
  refine Finset.card_bij (fun v _ => fun t => v (i.succAbove t)) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro v hv w hw eq
    funext r
    by_cases h : r = i
    · rw [h,(Finset.mem_filter.mp hv).2,(Finset.mem_filter.mp hw).2]
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq h
    exact congrFun eq t
  · intro v _
    refine ⟨i.insertNth (α := fun _ => ZMod 2) 0 v,by simp,?_⟩
    funext r
    exact Fin.insertNth_apply_succAbove (α := fun _ => ZMod 2) i 0 v r

def ktHalf (W : Finset (Cube n)) (a : RMVec n) (L : RMVec n →ₗ[ZMod 2] RMVec (p+1))
    (i : Fin (p+1)) := W.filter (fun x => L (toZMod x - a) i = 0)

lemma kt_half_weight (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0)
    (hpk : p ≤ k)
    (ha : ∀ t ∈ ktLabels i, IsAffinePlane n (k-p) (rmSlice W a L t)) :
    (ktHalf W a L i).card + 2^(k-p) = 2^k := by
  let F := fun x : Cube n => L (toZMod x - a)
  let B := ktHalf W a L i
  have hw : B.card = ∑ v ∈ ktLabels i, (B.filter (fun x => F x = v)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    exact kt_labels_mem.mpr ⟨he x hx,h⟩
  have h (v) (hv : v ∈ ktLabels i) : (B.filter (fun x => F x = v)).card = 2^(k-p) := by
    have e : B.filter (fun x => F x = v) = rmSlice W a L v := by
      ext x
      simp only [B,ktHalf,F,rmSlice,Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2,(kt_labels_mem.mp hv).2]⟩,h.2⟩⟩
    rw [e,affine_plane_card (ha v hv)]
  rw [hw,Finset.sum_congr rfl h,Finset.sum_const,smul_eq_mul,← Nat.succ_mul,Nat.succ_eq_add_one,kt_labels_count,
    ←pow_add,Nat.add_sub_of_le hpk]

lemma kt_half_periods (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0)
    (hn : ∀ t, t ≠ 0 → (rmSlice W a L t).Nonempty)
    {b : RMVec (p+1)} (hb : b ∈ ktLabels i) :
    rmPeriods W ≤ rmPeriods (ktHalf W a L i) ∧ rmPeriods (ktHalf W a L i) ≤ rmPeriods (rmSlice W a L b) := by
  let Y := ktHalf W a L i
  let F := fun x => L (toZMod x - a)
  have heq (v : RMVec n) (x) : F (flip (ofZMod v) x) = F x + L v := by
    unfold F
    rw [toZMod_flip,rm_tz,show toZMod x + v - a = toZMod x - a + v by abel,map_add]
  obtain ⟨x,hx⟩ := hn b (kt_labels_mem.mp hb).1
  have hfx : F x = b := (Finset.mem_filter.mp hx).2
  have hfi : F x i = 0 := by rw [hfx,(kt_labels_mem.mp hb).2]
  have hxY : x ∈ Y := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,hfi⟩
  constructor
  · intro v hv
    have hL : L v = 0 := kt_slice_kernel ⟨x,hx⟩ (L := L) (a := a) (b := b)
      (fun _ h => (Finset.mem_filter.mp h).2) (kt_period_slices he hn b hv)
    have ht := (rmPeriods_iff W (ofZMod v)).mpr (by rwa [rm_tz])
    rw [← rm_tz v,←rmPeriods_iff]
    intro z
    change (z ∈ W.filter (fun x => F x i = 0)) ↔ flip (ofZMod v) z ∈ W.filter (fun x => F x i = 0)
    rw [Finset.mem_filter,Finset.mem_filter,heq,hL,add_zero,ht z]
  · intro v hv
    have ht := (rmPeriods_iff Y (ofZMod v)).mpr (by rwa [rm_tz])
    have hi : F (flip (ofZMod v) x) i = 0 := (Finset.mem_filter.mp ((ht x).mp hxY)).2
    rw [heq,Pi.add_apply,hfi,zero_add] at hi
    have hL : L v = 0 := by
      by_contra h0
      obtain ⟨z,hz⟩ := hn _ h0
      have hF : F z = L v := (Finset.mem_filter.mp hz).2
      have hy : z ∈ Y := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        show F z i = 0 by rw [hF,hi]⟩
      apply he _ (Finset.mem_filter.mp ((ht z).mp hy)).1
      change F _ = 0
      rw [heq,hF,zmod2_add_self]
    have hb' (z) : z ∈ rmSlice W a L b ↔ z ∈ Y ∧ F z = b := by
      change z ∈ W.filter (fun t => F t = b) ↔ z ∈ W.filter (fun t => F t i = 0) ∧ F z = b
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1,by rw [h.2,(kt_labels_mem.mp hb).2]⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    rw [←rm_tz v,←rmPeriods_iff]
    intro z
    rw [hb',hb',heq,hL,add_zero,ht z]

lemma kt_half_kernel (hp : 2 ≤ p)
    (hn : ∀ t, t ≠ 0 → (rmSlice W a L t).Nonempty)
    (hu : ∀ x ∈ ktHalf W a L i, ∀ y ∈ ktHalf W a L i, toZMod x - toZMod y ∈ U) :
    rmRank (U ⊓ LinearMap.ker L) + p ≤ rmRank U := by
  have ht : 2^(p-1) < (ktLabels i).card := by
    have e := kt_labels_count i
    have hw : 2^1 ≤ (2:ℕ)^(p-1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show (2:ℕ)^p = 2^(p-1)*2 by rw [←pow_succ,show p-1+1=p by omega]] at e
    omega
  have hne (t) (ht : t ∈ ktLabels i) : ∃ x ∈ ktHalf W a L i, L (toZMod x - a) = t := by
    obtain ⟨x,hx⟩ := hn t (kt_labels_mem.mp ht).1
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,by rw [h,(kt_labels_mem.mp ht).2]⟩,h⟩
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt ht)
  obtain ⟨y,hy,ey⟩ := hne b hb
  let T := L.comp U.subtype
  have le : (ktLabels i).card ≤ (rmDirs T.range).card := by
    apply Finset.card_le_card_of_injOn (fun t => ofZMod (t-b))
    · intro t h
      obtain ⟨x,hx,ex⟩ := hne t h
      rw [Finset.mem_coe,rmDirs_mem,rm_tz]
      refine ⟨⟨_,hu x hx y hy⟩,?_⟩
      change L (toZMod x - toZMod y) = t-b
      rw [← sub_sub_sub_cancel_right (toZMod x) (toZMod y) a,map_sub,ex,ey]
    · intro x _ y _ e
      have he := congrArg toZMod e
      rw [rm_tz,rm_tz] at he
      exact sub_left_inj.mp he
  rw [rmDirs_card] at le
  have hdim := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (ht.trans_le le)
  have hker := Submodule.finrank_map_le U.subtype T.ker
  have htotal := T.finrank_range_add_finrank_ker
  have eq : T.ker = (LinearMap.ker L).comap U.subtype := LinearMap.ker_comp _ _
  rw [eq,Submodule.map_comap_subtype,← eq] at hker
  unfold rmRank
  omega
end

-- AXIOMS
#print axioms kt_labels_mem
#print axioms kt_labels_count
#print axioms kt_half_weight
#print axioms kt_half_periods
#print axioms kt_half_kernel
end GapsVerification
