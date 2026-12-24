module

public import KTClass

@[expose] public section
namespace GapsVerification
section
variable {n l j : ℕ} {W A B R P : Finset (Cube n)}

lemma kt_shift_plane (ha : IsAffinePlane n l A) (u : Cube n) :
    IsAffinePlane n l (rmShift u A) ∧ rmPeriods (rmShift u A) = rmPeriods A := by
  obtain ⟨x,U,hr,he⟩ := ha
  have h (z) : z ∈ rmShift u A ↔ toZMod z - toZMod (flip u x) ∈ U := by
    rw [rmShift_mem,he,toZMod_flip,toZMod_flip,zmod2_sub_eq_add,zmod2_sub_eq_add]
    rw [show toZMod z + toZMod u + toZMod x = toZMod z + (toZMod x + toZMod u) by abel]
  refine ⟨⟨_,_,hr,h⟩,?_⟩
  ext v
  rw [← rm_tz v,← rmPeriods_iff,← rmPeriods_iff,affine_plane_period_iff h,affine_plane_period_iff he]

lemma kt_row_rich (hR : IsAffinePlane n l R)
    (hs : rmPeriods W ≤ rmPeriods R) (hj : rmRank (rmPeriods W) = j)
    (hm : 2^j < (R ∩ W).card)
    (hd : ∀ v ∈ rmDirs (rmPeriods R), (R ∩ symmDiff W (rmShift v W)).card ≤ 2^(j+1)) :
    2^l ≤ (R ∩ W).card + 2^j := by
  classical
  let E := R ∩ W
  let U := rmPeriods R
  let H := rmPeriods W
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < R.card by rw [affine_plane_card hR]; positivity)
  have heck (v) (hv : v ∈ rmDirs U) :
      E.card + (if v ∈ rmDirs H then 2^j else 0) ≤ (E ∩ rmShift v E).card + 2^j := by
    by_cases h : v ∈ rmDirs H
    · have he : rmShift v E = E := by
        ext z
        rw [rmShift_mem]
        simp only [E, Finset.mem_inter,← (rmPeriods_iff R v).mpr ((rmDirs_mem _ _).mp hv) z,
          ← (rmPeriods_iff W v).mpr ((rmDirs_mem _ _).mp h) z]
      rw [if_pos h,he,Finset.inter_self]
    · rw [if_neg h]
      have e : symmDiff E (rmShift v E) = R ∩ symmDiff W (rmShift v W) := by
        ext z
        simp only [E,Finset.mem_symmDiff,rmShift_mem,Finset.mem_inter,
          ← (rmPeriods_iff R v).mpr ((rmDirs_mem _ _).mp hv) z]
        tauto
      have hcard := symmDiff_card_eq E (rmShift v E)
      rw [e,rmShift_card] at hcard
      have hle := hd v hv
      rw [pow_succ] at hle
      omega
  have hsum := Finset.sum_le_sum heck
  have hfil : (rmDirs U).filter (fun v => v ∈ rmDirs H) = rmDirs H := by
    ext v
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => (rmDirs_mem _ _).mpr (hs ((rmDirs_mem _ _).mp h)))
  have hE : E ⊆ R := Finset.inter_subset_left
  have hu : Module.finrank (ZMod 2) U = l := (rm_plane_dir hR).1
  have hh : Module.finrank (ZMod 2) H = j := hj
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,hfil,
    rm_overlap_sum ((rm_plane_dir hR).2 x hx) hE] at hsum
  simp only [Finset.sum_const,smul_eq_mul,rmDirs_card,hu,hh] at hsum
  change 2^j < E.card at hm
  change 2^l ≤ E.card + 2^j
  by_contra! h
  nlinarith [Nat.mul_lt_mul_of_lt_of_lt hm h]

lemma kt_plane_inclusion (hb : IsAffinePlane n l B) {m : ℕ} (hp : IsAffinePlane n m P)
    (hs : B ⊆ P) : rmPeriods B ≤ rmPeriods P := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < B.card by rw [affine_plane_card hb]; positivity)
  intro v hv
  have h := (rmPeriods_iff B (ofZMod v)).mpr (by rwa [rm_tz])
  have hh := ((rm_plane_dir hp).2 x (hs hx) _).mp (hs ((h x).mp hx))
  rwa [toZMod_flip,add_sub_cancel_left,rm_tz] at hh

lemma kt_row_cap {q : ℕ} {L : RMVec n →ₗ[ZMod 2] RMVec q} {a : RMVec n}
    {b : RMVec q} (hb : IsAffinePlane n l B) (hr : IsAffinePlane n l R)
    (hp : IsAffinePlane n (l+2) P) (hs : B ⊆ P)
    (hi : rmRank (rmPeriods R ⊓ rmPeriods B) = j)
    (hl : ∀ x ∈ B, L (toZMod x - a) = b) (hn : ∀ x ∈ R, L (toZMod x - a) ≠ b)
    (hk : rmPeriods R ≤ LinearMap.ker L) :
    (R ∩ P).card ≤ 2^(j+1) := by
  by_cases h : (R ∩ P).Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨hzr,hzp⟩ := Finset.mem_inter.mp hz
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < B.card by rw [affine_plane_card hb]; positivity)
    have hker : rmPeriods B ≤ LinearMap.ker L := by
      intro v hv
      have hh := (rmPeriods_iff B (ofZMod v)).mpr (by rwa [rm_tz])
      have e := hl _ ((hh x).mp hx)
      rw [toZMod_flip,rm_tz,show toZMod x + v - a = toZMod x - a + v by abel,map_add,hl x hx] at e
      exact add_left_cancel (e.trans (add_zero b).symm)
    have ht : rmPeriods R ⊔ rmPeriods B < rmPeriods R ⊔ rmPeriods P := by
      refine lt_of_le_of_ne (sup_le_sup_left (kt_plane_inclusion hb hp hs) _) ?_
      intro e
      have he : rmPeriods P ≤ LinearMap.ker L :=
        le_sup_right.trans (e ▸ (show rmPeriods R ⊔ rmPeriods B ≤ LinearMap.ker L from sup_le hk hker))
      have hd := he (((rm_plane_dir hp).2 x (hs hx) _).mp hzp)
      change L (toZMod z - toZMod x) = 0 at hd
      apply hn z hzr
      rw [← sub_add_sub_cancel (toZMod z) (toZMod x) a,map_add,hd,zero_add,hl x hx]
    have hlt := Submodule.finrank_lt_finrank_of_lt ht
    have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (rmPeriods R) (rmPeriods B)
    have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (rmPeriods R) (rmPeriods P)
    rw [(rm_plane_dir hb).1] at h₁
    rw [(rm_plane_dir hp).1] at h₂
    have ht' : IsAffinePlane n (rmRank (rmPeriods R ⊓ rmPeriods P)) (R ∩ P) := by
      refine ⟨z,_,rfl,fun y => ?_⟩
      rw [Finset.mem_inter,(rm_plane_dir hr).2 z hzr,(rm_plane_dir hp).2 z hzp]
      rfl
    rw [affine_plane_card ht']
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    unfold rmRank at *
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
    exact Nat.zero_le _
end

-- AXIOMS
#print axioms kt_shift_plane
#print axioms kt_row_rich
#print axioms kt_plane_inclusion
#print axioms kt_row_cap
end GapsVerification
