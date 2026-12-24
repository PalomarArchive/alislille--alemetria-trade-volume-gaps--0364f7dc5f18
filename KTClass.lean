module

public import KTSharp

@[expose] public section
namespace GapsVerification
section
variable {n k j m : ℕ} {W A B : Finset (Cube n)}

lemma kt_overlap_lower (hkn : k+2 ≤ n) (hm : InRM (n-k) n W)
    (hw : W.card + 2^(j+1) = 2^(k+1)) {v : Cube n} (h : 0 < rmOverlap W v)
    (hjk : j+2 ≤ k) : 2^(j+1) ≤ rmOverlap W v := by
  by_cases hp : toZMod v ∈ rmPeriods W
  · have le : (2:ℕ)^(j+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [rm_overlap_per hp]
    rw [pow_succ _ k] at hw
    omega
  have hne : (symmDiff W (rmShift v W)).Nonempty := by
    have b := rm_bound (by omega : k ≤ n) hm hp
    have e := symmDiff_card_eq W (rmShift v W)
    rw [rmShift_card] at e
    unfold rmOverlap at b
    have p : 0 < (2:ℕ)^k := by positivity
    apply Finset.card_pos.mp
    omega
  have e := symmDiff_card_eq W (rmShift v W)
  rw [rmShift_card] at e
  change _ + 2 * rmOverlap W v = _ at e
  have ht : (symmDiff W (rmShift v W)).card < 2^(k+1+1) := by
    have pos : 0 < (2:ℕ)^(j+1) := by positivity
    rw [pow_succ _ (k+1)]; omega
  obtain ⟨i,_,hi⟩ := rm_small_weight (by omega : k+1 ≤ n) hne
    (rm_derivative_code (by omega : k < n) hm v) ht
  rw [pow_succ _ (k+1)] at hi
  have lt : (2:ℕ)^(j+1+1) < 2^i := by rw [pow_succ _ (j+1)]; omega
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
  have le : (2:ℕ)^(j+1+1+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) he
  rw [pow_succ _ (j+1+1),pow_succ _ (j+1)] at le
  omega

lemma kt_diff_code (ha : InRM m n A) (hb : InRM m n B) : InRM m n (symmDiff A B) := by
  rw [inRM_iff_anfDegLe] at ha hb ⊢
  have e : (fun x => if x ∈ symmDiff A B then (1:ZMod 2) else 0) =
      fun x => (if x ∈ A then (1:ZMod 2) else 0) - (if x ∈ B then (1:ZMod 2) else 0) := by
    funext x
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp [Finset.mem_symmDiff,a,b]
  rw [e]
  intro I hI
  have a := ha I hI
  have b := hb I hI
  unfold anfCoeff at a b ⊢
  rw [Finset.sum_sub_distrib,a,b,sub_self]

def KTTwoPlanes (k j : ℕ) (W : Finset (Cube n)) : Prop :=
  ∃ A B, IsAffinePlane n k A ∧ IsAffinePlane n k B ∧
    (A ∩ B).card = 2^j ∧ W = symmDiff A B

theorem kt_rich_plane (hk : k ≤ n) (hm : InRM (n-k) n W) (hlo : 2^k < W.card)
    (hw : W.card + 2^(j+1) = 2^(k+1)) (ha : InRM (n-k) n A) (hc : A.card = 2^k)
    (hr : 2^k ≤ (A ∩ W).card + 2^j) : KTTwoPlanes k j W := by
  let B := symmDiff A W
  have hne : B.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc.trans_lt hlo)
    exact ⟨x,Finset.mem_symmDiff.mpr (Or.inr ⟨hx,hx'⟩)⟩
  have hb : InRM (n-k) n B := kt_diff_code ha hm
  have e := symmDiff_card_eq A W
  change B.card + _ = _ at e
  have hmin := rm_weight_lower_bound hk hne hb
  rw [pow_succ _ j,pow_succ _ k] at hw
  have hbc : B.card = 2^k := by omega
  have he : W = symmDiff A B := by
    ext x
    simp only [B,Finset.mem_symmDiff]
    tauto
  have e' := symmDiff_card_eq A B
  rw [← he] at e'
  exact ⟨A,B,rm_minimum_plane hk (Finset.card_pos.mp (by rw [hc]; positivity)) ha hc,
    rm_minimum_plane hk hne hb hbc,by omega,he⟩

lemma kt_extend_slice (hk : k+1 ≤ n) (hm : InRM (n-(k+1)) n W)
    (hlo : 2^(k+1) < W.card) (hw : W.card + 2^(j+1) = 2^(k+1+1))
    (ha : IsAffinePlane n k A) (hca : InRM (n-k) n A) (has : A ⊆ W)
    {u : Cube n} (hdis : Disjoint A (rmShift u A))
    (hr : 2^k ≤ (rmShift u A ∩ W).card + 2^j) : KTTwoPlanes (k+1) j W := by
  have hu : symmDiff A (rmShift u A) = A ∪ rmShift u A := by
    ext x
    rw [Finset.mem_symmDiff,Finset.mem_union]
    have h : x ∈ A → x ∉ rmShift u A := fun hx => Finset.disjoint_left.mp hdis hx
    tauto
  have hT := rm_derivative_code (by omega : k < n) hca u
  rw [hu] at hT
  apply kt_rich_plane hk hm hlo hw hT
  · rw [Finset.card_union_of_disjoint hdis,rmShift_card,affine_plane_card ha,pow_succ]
    omega
  · have hsub : A ∪ (rmShift u A ∩ W) ⊆ (A ∪ rmShift u A) ∩ W := by
      intro x hx
      simp only [Finset.mem_union,Finset.mem_inter] at hx ⊢
      have h := @has x
      tauto
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Disjoint.mono le_rfl Finset.inter_subset_left hdis),
      affine_plane_card ha] at hle
    rw [pow_succ]; omega

theorem kt_second_weight (hk : j+2 ≤ n) (hm : InRM (n-(j+2)) n W)
    (hw : W.card + 2^(j+1) = 2^(j+2+1)) : KTTwoPlanes (j+2) j W := by
  have hL : 0 < (2:ℕ)^j := by positivity
  have hlo : 2^(j+2) < W.card := by
    rw [pow_succ _ (j+2),pow_succ _ (j+1),pow_succ _ j] at hw
    rw [pow_succ _ (j+1),pow_succ _ j]; omega
  obtain ⟨p,a,L,u,hp,_,hu,he,_,hj,hsize,ha,hu'⟩ := rm_layers hk hm hlo hw
  have e : p = 1 := by omega
  subst p
  rw [show j+2-1=j+1 by omega] at hsize ha hu'
  have hU := hu' rfl
  obtain ⟨b,hb,hbu⟩ := rm_other_label (by decide : 0 < 1) hu
  have hA := ha b hb hbu
  let A := rmSlice W a L b
  let C := rmSlice W a L u
  have hca : InRM (n-(j+1)) n A := by
    rw [show n-(j+1)=n-(j+2)+1 by omega]
    exact rm_empty_slice hm a L he hb
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by rw [affine_plane_card hA]; positivity)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < C.card by rw [affine_plane_card hU]; positivity)
  let v := flip x y
  have hdis : Disjoint A (rmShift v A) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have ht := ((rm_plane_dir hA).2 z hz _).mp ((rmShift_mem _ _ _).mp hz')
    rw [toZMod_flip,add_sub_cancel_left] at ht
    have hy' := ((rmPeriods_iff A v).mpr ht x).mp hx
    rw [rm_flip_add] at hy'
    exact Finset.disjoint_left.mp (rm_slice_disjoint hbu) hy' hy
  apply kt_extend_slice hk hm hlo hw hA hca (Finset.filter_subset _ _) hdis
  have hbu' : b+u ≠ u := fun e => hb (add_right_cancel (e.trans (zero_add u).symm))
  have ht := ha (b+u) (rm_add_ne_zero hbu) hbu'
  have hkn := rm_strict_dim hk hm hlo (by omega)
  have hr := rm_pair_rank (by decide : 0 < 1) (by omega) hkn hm he hb hu hbu hA hU
    (by omega : j+1 ≤ j+2-1) (by rw [affine_plane_card ht,show j+2-1=j+1 by omega,two_mul])
  have hcross := rm_plane_cross hA hU hx hy
  rw [hr] at hcross
  have e : (rmShift v A ∩ C).card = 2^j := by
    rw [←rmShift_card v (rmShift v A ∩ C),rmShift_inter,rmShift_invol]
    exact hcross
  have hle := Finset.card_le_card (show rmShift v A ∩ C ⊆ rmShift v A ∩ W from
    Finset.inter_subset_inter_left (Finset.filter_subset _ _))
  rw [e] at hle
  change 2^(j+1) ≤ (rmShift v A ∩ W).card + 2^j
  rw [pow_succ]; omega
end

-- AXIOMS
#print axioms kt_overlap_lower
#print axioms kt_diff_code
#print axioms kt_rich_plane
#print axioms kt_extend_slice
#print axioms kt_second_weight
end GapsVerification
