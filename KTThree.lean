module

public import KTRows

@[expose] public section
namespace GapsVerification
section
variable {n l j q : ℕ} {W A B R : Finset (Cube n)}
    {a : RMVec n} {L : RMVec n →ₗ[ZMod 2] RMVec q} {b c : RMVec q}

lemma kt_slice_kernel (ha : A.Nonempty)
    (h : ∀ x ∈ A, L (toZMod x - a) = b) : rmPeriods A ≤ LinearMap.ker L := by
  obtain ⟨x,hx⟩ := ha
  intro v hv
  have hh := (rmPeriods_iff A (ofZMod v)).mpr (by rwa [rm_tz])
  have e := h _ ((hh x).mp hx)
  rw [toZMod_flip,rm_tz,show toZMod x + v - a = toZMod x - a + v by abel,map_add,h x hx] at e
  exact add_left_cancel (e.trans (add_zero b).symm)

lemma kt_extra_point (hR : IsAffinePlane n l R) (hs : rmPeriods W ≤ rmPeriods R)
    (hj : rmRank (rmPeriods W) = j) {z v : Cube n} (hz : z ∈ R) (hw : z ∈ W)
    (hv : toZMod v ∈ rmPeriods R) (hvw : flip v z ∈ W) (hvp : toZMod v ∉ rmPeriods W) :
    2^j < (R ∩ W).card := by
  let H := rmPeriods W
  have sub : rmShift z (rmDirs H) ⊆ R ∩ W := by
    intro x hx
    rw [rmShift_mem,rmDirs_mem] at hx
    have h₁ := ((rmPeriods_iff R _).mpr (hs hx) z).mp hz
    have h₂ := ((rmPeriods_iff W _).mpr hx z).mp hw
    rw [rm_flip_add] at h₁ h₂
    exact Finset.mem_inter.mpr ⟨h₁,h₂⟩
  have hne : flip v z ∉ rmShift z (rmDirs H) := by
    rw [rmShift_mem,rmDirs_mem,rm_comm v z,flip_flip]
    exact hvp
  have lt := Finset.card_lt_card (show rmShift z (rmDirs H) ⊂ R ∩ W from
    ⟨sub,fun h => hne (h (Finset.mem_inter.mpr ⟨((rmPeriods_iff R _).mpr hv z).mp hz,hvw⟩))⟩)
  rw [rmShift_card,rmDirs_card,show Module.finrank (ZMod 2) H = j from hj] at lt
  exact lt

lemma kt_der_plane (hkn : l+2 ≤ n) (hm : InRM (n-(l+1)) n W)
    (hw : W.card + 2^(j+1) = 2^(l+1+1)) (ha : IsAffinePlane n l A)
    (hs : A ⊆ W) {v : Cube n} (hv : toZMod v ∈ rmPeriods A)
    (hne : toZMod v ∉ rmPeriods W) :
    IsAffinePlane n (l+2) (symmDiff W (rmShift v W)) ∧ A ⊆ W ∩ rmShift v W := by
  have sub : A ⊆ W ∩ rmShift v W := fun x hx => Finset.mem_inter.mpr
    ⟨hs hx,(rmShift_mem _ _ _).mpr (hs (((rmPeriods_iff A _).mpr hv x).mp hx))⟩
  have le := Finset.card_le_card sub
  rw [affine_plane_card ha] at le
  have e := symmDiff_card_eq W (rmShift v W)
  rw [rmShift_card] at e
  have hT := rm_derivative_code (by omega : l+1 < n) hm v
  have hpos := (rm_derivative_bound (by omega : l+1 ≤ n) hm v).resolve_left
    (fun h => hne ((rmPeriods_iff _ _).mp h))
  have ht := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hpos)
  refine ⟨rm_minimum_plane hkn ht hT (rm_first_gap hkn ht hT ?_),sub⟩
  have pos : 0 < (2:ℕ)^(j+1) := by positivity
  rw [pow_succ _ (l+1),pow_succ _ l] at hw ⊢
  omega

theorem kt_three_planes (hjl : j+2 ≤ l) (hkn : l+2 ≤ n) (hm : InRM (n-(l+1)) n W)
    (hw : W.card + 2^(j+1) = 2^(l+1+1)) (hj : rmRank (rmPeriods W) = j)
    (ha : IsAffinePlane n l (rmSlice W a L b)) (hb : IsAffinePlane n l (rmSlice W a L c))
    (hca : InRM (n-l) n (rmSlice W a L b))
    (hdir : rmPeriods W = rmPeriods (rmSlice W a L b) ⊓ rmPeriods (rmSlice W a L c)) :
    KTTwoPlanes (l+1) j W := by
  let A := rmSlice W a L b
  let B := rmSlice W a L c
  let F := fun x => L (toZMod x - a)
  have hA : A ⊆ W := Finset.filter_subset _ _
  have hB : B ⊆ W := Finset.filter_subset _ _
  have hper : rmPeriods W ≤ rmPeriods A := hdir.le.trans inf_le_left
  have hlt : rmPeriods W < rmPeriods A :=
    lt_of_le_of_ne hper (by
      intro e
      have hr : rmRank (rmPeriods A) = l := (rm_plane_dir ha).1
      rw [←e,hj] at hr; omega)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.card by rw [affine_plane_card ha]; positivity)
  have hker : rmPeriods A ≤ LinearMap.ker L :=
    kt_slice_kernel ⟨x,hx⟩ (a := a) (b := b) (fun _ h => (Finset.mem_filter.mp h).2)
  have hF (v) (hv : toZMod v ∈ rmPeriods A) (z) : F (flip v z) = F z := by
    have hz : L (toZMod v) = 0 := hker hv
    unfold F
    rw [toZMod_flip,show toZMod z + toZMod v - a = toZMod z - a + toZMod v by abel,map_add,hz,add_zero]
  have hBT (v) (hv : toZMod v ∈ rmPeriods A) (hn : toZMod v ∉ rmPeriods W) :
      B ⊆ symmDiff W (rmShift v W) := by
    intro y hy
    apply Finset.mem_symmDiff.mpr
    refine Or.inl ⟨hB hy,?_⟩
    intro e
    have hy' : flip v y ∈ B := Finset.mem_filter.mpr ⟨(rmShift_mem _ _ _).mp e,
      (hF v hv y).trans (Finset.mem_filter.mp hy).2⟩
    have hv' := ((rm_plane_dir hb).2 y hy _).mp hy'
    rw [toZMod_flip,add_sub_cancel_left] at hv'
    exact hn (hdir.symm ▸ (show toZMod v ∈ rmPeriods A ⊓ rmPeriods B from ⟨hv,hv'⟩))
  obtain ⟨w,hwA,hwW⟩ := Set.exists_of_ssubset hlt
  let v := ofZMod w
  have hv : toZMod v ∈ rmPeriods A := by rwa [rm_tz]
  have hn : toZMod v ∉ rmPeriods W := by rwa [rm_tz]
  obtain ⟨hT,_⟩ := kt_der_plane hkn hm hw ha hA hv hn
  have e := symmDiff_card_eq W (rmShift v W)
  rw [rmShift_card,affine_plane_card hT] at e
  have lt : 2^(j+1) < 2^l := Nat.pow_lt_pow_right (by decide) (by omega)
  have key : A.card < (W ∩ rmShift v W).card := by
    rw [affine_plane_card ha]
    rw [pow_succ _ (l+1),pow_succ _ l] at e hw
    omega
  obtain ⟨z,hz,hza⟩ := Finset.exists_mem_notMem_of_card_lt_card key
  obtain ⟨hzw,hzv⟩ := Finset.mem_inter.mp hz
  have hzb : z ∉ B := by
    intro h
    have eq := Finset.mem_symmDiff.mp (hBT v hv hn h)
    tauto
  let t := flip x z
  let R := rmShift t A
  obtain ⟨hR,hRA⟩ := kt_shift_plane ha t
  have hzR : z ∈ R := by
    rw [show R = rmShift t A from rfl,rmShift_mem,show t = flip z x from rm_comm x z,rm_flip_add]
    exact hx
  have same (y) (hy : y ∈ R) : F y = F z := by
    have he := ((rm_plane_dir hR).2 z hzR y).mp hy
    rw [hRA] at he
    have eq : L (toZMod y - toZMod z) = 0 := hker he
    unfold F
    rw [← sub_add_sub_cancel (toZMod y) (toZMod z) a,map_add,eq,zero_add]
  have dis : Disjoint A R := by
    apply Finset.disjoint_left.mpr
    exact fun y hy hy' => hza (Finset.mem_filter.mpr ⟨hzw,(same y hy').symm.trans (Finset.mem_filter.mp hy).2⟩)
  have hr : rmPeriods W ≤ rmPeriods R := by rw [hRA]; exact hper
  have ht : 2^j < (R ∩ W).card := kt_extra_point hR hr hj hzR hzw
    (by rw [hRA]; exact hv) ((rmShift_mem _ _ _).mp hzv) hn
  have hlo : 2^(l+1) < W.card := by rw [pow_succ _ (l+1),pow_succ _ l] at hw; rw [pow_succ]; omega
  apply kt_extend_slice (by omega) hm hlo hw ha hca hA dis
  apply kt_row_rich hR hr hj ht
  intro s h
  have hsa := (rmDirs_mem _ _).mp h
  rw [hRA] at hsa
  by_cases hsw : toZMod s ∈ rmPeriods W
  · have eq : rmShift s W = W := Finset.ext fun y =>
      (rmShift_mem _ _ _).trans (((rmPeriods_iff _ _).mpr hsw _).symm)
    simp [eq]
  have hp := (kt_der_plane hkn hm hw ha hA hsa hsw).1
  apply kt_row_cap (a := a) (L := L) (b := c) hb hR hp (hBT _ hsa hsw)
  · rw [hRA,← hdir,hj]
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · exact fun y hy h => hzb (Finset.mem_filter.mpr ⟨hzw,(same y hy).symm.trans h⟩)
  · rw [hRA]; exact hker
end

-- AXIOMS
#print axioms kt_slice_kernel
#print axioms kt_extra_point
#print axioms kt_der_plane
#print axioms kt_three_planes
end GapsVerification
