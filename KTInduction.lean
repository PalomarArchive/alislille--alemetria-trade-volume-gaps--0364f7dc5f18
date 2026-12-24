module

public import KTHalves

@[expose] public section
namespace GapsVerification
section
variable {n k j p d : ℕ} {W Y : Finset (Cube n)} {a : RMVec n}
    {L : RMVec n →ₗ[ZMod 2] RMVec (p+1)} {i : Fin (p+1)}
    {u : RMVec (p+1)} {U : Submodule (ZMod 2) (RMVec n)}

lemma kt_two_span (ha : KTTwoPlanes k j W) :
    ∃ T : Submodule (ZMod 2) (RMVec n), rmRank T + j = 2*k ∧
      ∀ x ∈ W, ∀ y ∈ W, toZMod x - toZMod y ∈ T := by
  obtain ⟨A,B,hA,hB,hcard,e⟩ := ha
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by rw [hcard]; positivity)
  obtain ⟨hzA,hzB⟩ := Finset.mem_inter.mp hz
  let T := rmPeriods A ⊔ rmPeriods B
  have hI : IsAffinePlane n (rmRank (rmPeriods A ⊓ rmPeriods B)) (A ∩ B) := by
    refine ⟨z,_,rfl,?_⟩
    intro x
    rw [Finset.mem_inter,(rm_plane_dir hA).2 z hzA,(rm_plane_dir hB).2 z hzB]
    rfl
  have hd := Nat.pow_right_injective (by decide : 2 ≤ 2) ((affine_plane_card hI).symm.trans hcard)
  have h (x) (hx : x ∈ W) : toZMod x - toZMod z ∈ T := by
    rw [e,Finset.mem_symmDiff] at hx
    rcases hx with h|h
    · exact Submodule.mem_sup_left (((rm_plane_dir hA).2 z hzA x).mp h.1)
    · exact Submodule.mem_sup_right (((rm_plane_dir hB).2 z hzB x).mp h.1)
  refine ⟨T,?_,fun x hx y hy => ?_⟩
  · rw [←hd]
    exact (Submodule.finrank_sup_add_finrank_inf_eq (rmPeriods A) (rmPeriods B)).trans
      (by rw [(rm_plane_dir hA).1,(rm_plane_dir hB).1,two_mul])
  · simpa only [sub_sub_sub_cancel_right] using T.sub_mem (h x hx) (h y hy)

lemma kt_separate {b : RMVec (p+1)} (hp : 2 ≤ p) (hpk : p ≤ k) (hj : j+1 ≤ k-p)
    (hb : b ∈ ktLabels i)
    {D : RMVec (p+1) → Submodule (ZMod 2) (RMVec n)}
    {H G K J : Submodule (ZMod 2) (RMVec n)}
    (hK : rmRank K + p ≤ d)
    (hu : (rmRank H = k-p-1 ∧ d + (k-p-1) = 2*(k-1)) ∨
      (rmRank H < k-p-1 ∧ d = k+1))
    (hJ : rmRank J = j) (hle : J ≤ H) (hlg : J ≤ G)
    (hG : rmRank G = k-p)
    (hd : ∀ t ∈ ktLabels i, rmRank (D t) = k-p)
    (hh : ∀ t ∈ ktLabels i, H ≤ D t) (hs : ∀ t ∈ ktLabels i, D t ≤ K)
    (hx : ∀ s ∈ ktLabels i, ∀ t ∈ ktLabels i, s ≠ t → rmRank (D s ⊓ D t) = k-p-1)
    (hgb : rmRank (G ⊓ D b) = j)
    (hgt : ∀ t ∈ ktLabels i, t ≠ b → rmRank (G ⊓ D t) = k-p-1) : ¬ G ≤ K := by
  have jr : j ≤ rmRank H := hJ.ge.trans (Submodule.finrank_mono hle)
  rcases hu with ⟨hr,hk⟩|⟨hr,hk⟩
  · have hgh : rmRank (G ⊓ H) = j := by
      exact le_antisymm ((Submodule.finrank_mono (inf_le_inf_left G (hh b hb))).trans hgb.le)
        (hJ.ge.trans (Submodule.finrank_mono (le_inf hlg hle)))
    apply kt_outside (by omega : 0 < p) (by omega : j ≤ k-p-1) hb (kt_labels_count i)
      (by omega : rmRank K ≤ k-p-1+p) hr (by omega : rmRank G = k-p-1+1)
      (fun t ht => (hd t ht).trans (by omega)) hh hs _ hgb hgh hgt
    intro s h₁ t h₂ e
    exact (Submodule.eq_of_le_of_finrank_eq (le_inf (hh s h₁) (hh t h₂))
      (hr.trans (hx s h₁ t h₂ e).symm)).ge
  · intro h
    have hle' : rmRank (G ⊔ D b) ≤ rmRank K := Submodule.finrank_mono (sup_le h (hs b hb))
    have hdim : rmRank (G ⊔ D b) + rmRank (G ⊓ D b) = rmRank G + rmRank (D b) :=
      Submodule.finrank_sup_add_finrank_inf_eq _ _
    rw [hgb,hG,hd b hb] at hdim
    omega

theorem kt_separating_half (hp : 2 ≤ p) (hpk : p ≤ k) (hj : j+1 ≤ k-p)
    (hjk : j+3 ≤ k) (hkn : k+2 ≤ n) (hm : InRM (n-k) n W)
    (hw : W.card + 2^(j+1) = 2^(k+1)) (hr : rmRank (rmPeriods W) = j)
    (hi : u i = 1) (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0)
    (hn : ∀ t, t ≠ 0 → (rmSlice W a L t).Nonempty)
    (hu : (rmSlice W a L u).card + 2^(j+1) = 2*2^(k-p))
    (ha : ∀ t, t ≠ 0 → t ≠ u → IsAffinePlane n (k-p) (rmSlice W a L t))
    (hu' : ∀ x ∈ ktHalf W a L i, ∀ y ∈ ktHalf W a L i, toZMod x - toZMod y ∈ U)
    (hcase : (rmRank (rmPeriods (ktHalf W a L i)) = k-p-1 ∧ rmRank U + (k-p-1) = 2*(k-1)) ∨
      (rmRank (rmPeriods (ktHalf W a L i)) < k-p-1 ∧ rmRank U = k+1)) :
    KTTwoPlanes k j W := by
  let S := ktLabels i
  let D := fun t => rmPeriods (rmSlice W a L t)
  let H := rmPeriods (ktHalf W a L i)
  let K := U ⊓ LinearMap.ker L
  have ht (t) (ht : t ∈ S) := (kt_labels_mem.mp ht).1
  have ht0 (t) (ht : t ∈ S) := (kt_labels_mem.mp ht).2
  have htu (t) (h : t ∈ S) : t ≠ u := by
    intro e; have h' := ht0 t h; rw [e,hi] at h'; exact one_ne_zero h'
  have hA (t) (h : t ∈ S) := ha t (ht t h) (htu t h)
  have hs (t) (h : t ∈ S) : D t ≤ K := by
    have hmem (x) (hx : x ∈ rmSlice W a L t) : x ∈ ktHalf W a L i := by
      obtain ⟨hw',et⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hw',by rw [et,ht0 t h]⟩
    refine le_inf ?_ (kt_slice_kernel (hn t (ht t h)) (a := a) (b := t)
      (fun _ hx => (Finset.mem_filter.mp hx).2))
    obtain ⟨x,hx⟩ := hn t (ht t h)
    intro v hv
    have hh := (rmPeriods_iff _ (ofZMod v)).mpr (by rw [rm_tz]; exact hv :
      toZMod (ofZMod v) ∈ rmPeriods (rmSlice W a L t))
    have ev := hu' _ (hmem _ ((hh x).mp hx)) _ (hmem _ hx)
    rwa [toZMod_flip,add_sub_cancel_left,rm_tz] at ev
  have hnS : S.Nonempty := by
    have hc := kt_labels_count i
    have hle : 2^2 ≤ (2:ℕ)^p := Nat.pow_le_pow_right (by decide) hp
    apply Finset.card_pos.mp; unfold S; omega
  obtain ⟨b,hb⟩ := hnS
  let c := b+u
  have hc : c ≠ 0 := rm_add_ne_zero (htu b hb)
  have hcu : c ≠ u := fun e => ht b hb (add_right_cancel (e.trans (zero_add u).symm))
  have hci : c i = 1 := by simp [c,ht0 b hb,hi]
  have hct (t) (h : t ∈ S) : c ≠ t := fun e => zero_ne_one ((ht0 t h).symm.trans ((congrFun e.symm i).trans hci))
  have hcb : c+b = u := by unfold c; rw [add_comm b u,add_assoc,zmod2_add_self,add_zero]
  have hcommon (s t) (hs0 : s ≠ 0) (ht' : t ∈ S) (hsu : s ≠ u) (hst : s ≠ t)
      (hu' : s+t ≠ u) : rmRank (D s ⊓ D t) = k-p-1 := by
    apply rm_pair_rank (by omega) hpk hkn hm he hs0 (ht t ht') hst
      (ha s hs0 hsu) (hA t ht') (by omega)
    rw [affine_plane_card (ha _ (rm_add_ne_zero hst) hu'),show k-p-1+1=k-p by omega,two_mul]
  have hsep : ¬ D c ≤ K := by
    refine kt_separate hp hpk hj hb (kt_half_kernel hp hn hu') hcase hr
      (kt_half_periods he hn hb).1 (kt_period_slices he hn c) (rm_plane_dir (ha c hc hcu)).1
      (fun t h => (rm_plane_dir (hA t h)).1) (fun _ h => (kt_half_periods he hn h).2)
      hs ?_ ?_ ?_
    · intro s h t h' hst
      refine hcommon s t (ht _ h) h' (htu _ h) hst ?_
      intro e
      have hh := congrFun e i
      rw [Pi.add_apply,ht0 s h,ht0 t h',hi,zero_add] at hh
      exact zero_ne_one hh
    · apply rm_pair_rank (by omega) hpk hkn hm he hc (ht _ hb) (hct _ hb) (ha c hc hcu) (hA b hb) hj
      rw [hcb]; exact hu
    · intro t h e
      exact hcommon c t hc h hcu (hct _ h) (fun hh => e (add_left_cancel (hh.trans hcb.symm)))
  have hker : D c ≤ LinearMap.ker L :=
    kt_slice_kernel (hn _ hc) (a := a) (b := c) (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hnu : ¬ D c ≤ U := fun h => hsep (le_inf h hker)
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ D c, v ∉ U := by
    by_contra! e
    exact hnu (fun _ h => e _ h)
  obtain ⟨x,hx⟩ := hn b (ht b hb)
  obtain ⟨y,hy⟩ := hn c hc
  let z := flip (ofZMod v) y
  have hz : z ∈ rmSlice W a L c :=
    ((rmPeriods_iff _ (ofZMod v)).mpr (by rw [rm_tz]; exact hv) y).mp hy
  obtain ⟨hx,ex⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,ey⟩ := Finset.mem_filter.mp hy
  obtain ⟨hz,ez⟩ := Finset.mem_filter.mp hz
  let f : RMVec n →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i).comp L
  have hf (t) : f (toZMod t - toZMod x) = L (toZMod t - a) i := by
    change L (toZMod t - toZMod x) i = _
    rw [←sub_sub_sub_cancel_right (toZMod t) (toZMod x) a,map_sub,Pi.sub_apply,ex,ht0 b hb,sub_zero]
  apply kt_halves hjk (by omega) hm hw hr f x y z hx hy hz (by rw [hf,ey,hci]; exact one_ne_zero)
    (by rw [hf,ez,hci]; exact one_ne_zero) U
  · intro t ht h
    rw [hf] at h
    exact hu' _ (Finset.mem_filter.mpr ⟨ht,h⟩) _ (Finset.mem_filter.mpr ⟨hx,by rw [ex,ht0 b hb]⟩)
  · unfold z
    rwa [toZMod_flip,add_sub_cancel_left,rm_tz]
end


theorem kt_typeA {n k j : ℕ} {W : Finset (Cube n)}
    (hjk : j+2 ≤ k) (hk : k ≤ n) (hm : InRM (n-k) n W)
    (hw : W.card + 2^(j+1) = 2^(k+1)) (hr : rmRank (rmPeriods W) = j) :
    KTTwoPlanes k j W := by
  rcases hjk.eq_or_lt with e|hjk
  · subst k; exact kt_second_weight hk hm hw
  have lt : 2^(j+1) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0 < (2:ℕ)^(j+1) := by positivity
  have hlo : 2^k < W.card := by rw [pow_succ _ k] at hw; omega
  have hkn := rm_strict_dim hk hm hlo (by omega)
  obtain ⟨p,a,L,u,hp,hpk,hu,he,_,hj,hsize,ha,_⟩ := rm_layers hk hm hlo hw
  have hn (t) (ht : t ≠ 0) : (rmSlice W a L t).Nonempty := by
    rw [← Finset.card_pos]
    by_cases h : t = u
    · have hd : (2:ℕ)^(j+1) ≤ 2^(k-p) := Nat.pow_le_pow_right (by decide) hj
      rw [h]; omega
    · rw [affine_plane_card (ha t ht h)]; positivity
  by_cases ep : p = 1
  · subst p
    exact kt_two_labels (by omega) hk hm hw hr he hn
  have hp2 : 2 ≤ p := by omega
  obtain ⟨i,hi⟩ := rm_bit hu
  let Y := ktHalf W a L i
  have hY : InRM (n-(k-1)) n Y := by
    rw [show n-(k-1) = n-k+1 by omega]
    exact rm_cut hm a ((LinearMap.proj i).comp L)
  have eY : Y.card + 2^(k-p-1+1) = 2^(k-1+1) := by
    rw [show k-p-1+1=k-p by omega,show k-1+1=k by omega]
    apply kt_half_weight he hpk
    intro t h
    refine ha t (kt_labels_mem.mp h).1 ?_
    intro e
    have e' := (kt_labels_mem.mp h).2
    rw [e,hi] at e'; exact one_ne_zero e'
  have hlow : k-p-1+2 ≤ k-1 := by omega
  have hkn' : k-1 ≤ n := by omega
  rcases (kt_rank_upper hlow hkn' hY eY).eq_or_lt with hrY|hrY
  · obtain ⟨U,hd,hs⟩ := kt_two_span (kt_typeA hlow hkn' hY eY hrY)
    exact kt_separating_half hp2 hpk hj (by omega) hkn hm hw hr hi he hn hsize ha hs (Or.inl ⟨hrY,hd⟩)
  · obtain ⟨P,hp',hs⟩ := kt_low_rank_plane hlow hkn' hY eY hrY
    have hd : rmRank (rmPeriods P) = k+1 := ((rm_plane_dir hp').1).trans (by omega)
    have e (x) (hx : x ∈ Y) (y) (hy : y ∈ Y) : toZMod x - toZMod y ∈ rmPeriods P :=
      ((rm_plane_dir hp').2 y (hs hy) x).mp (hs hx)
    exact kt_separating_half hp2 hpk hj (by omega) hkn hm hw hr hi he hn hsize ha e (Or.inr ⟨hrY,hd⟩)
termination_by k
decreasing_by omega

theorem kasami_tokura : KasamiTokuraStatement := by
  intro n k W hk hkn hm hn hlt
  obtain ⟨j,hj,hwt⟩ := rm_small_weight_even hk hkn hn hm hlt
  have lt : 2^j < (2:ℕ)^k := Nat.pow_lt_pow_right (by decide) hj
  have hw : W.card + 2^(j+1) = 2^(k+1) := by rw [pow_succ,pow_succ]; omega
  by_cases e : k = j+1
  · left
    apply rm_minimum_plane hkn hn hm
    rw [←e,pow_succ] at hw; omega
  have hjk : j+2 ≤ k := by omega
  right
  rcases kt_rank_dichotomy hjk hkn hm hw with hr|⟨hd,hd',hr,P,hp,hs⟩
  · left
    have hA := kt_typeA hjk hkn hm hw hr
    obtain ⟨U,hU,_⟩ := kt_two_span hA
    have hu : rmRank U ≤ n := (Submodule.finrank_le U).trans (Module.finrank_fin_fun _).le
    obtain ⟨A,B,ha,hb,hc,he⟩ := hA
    exact ⟨A,B,k-j,by omega,by omega,by omega,ha,hb,
      Finset.card_pos.mp (by rw [hc]; positivity),by rwa [show k-(k-j)=j by omega],he⟩
  · right
    have hdim : k+2 ≤ n := by
      have e := Finset.card_le_univ P
      rw [affine_plane_card hp,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at e
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
    refine ⟨by omega,by omega,k-j,P,rmPeriods W,hd,hd',hp,hs,?_,?_,rmPeriods_iff W⟩
    · rw [show k+1-(k-j)=j+1 by omega]; omega
    · change rmRank (rmPeriods W) = _
      omega

theorem gaps_via_kasami_tokura : GapsStatement := gaps_theorem_conditional kasami_tokura

-- AXIOMS
#print axioms kt_two_span
#print axioms kt_separate
#print axioms kt_separating_half
#print axioms kt_typeA
#print axioms kasami_tokura
#print axioms gaps_via_kasami_tokura
end GapsVerification
