module

public import KTThree

@[expose] public section
namespace GapsVerification
section
variable {n l k j p : ℕ} {W : Finset (Cube n)} {a : RMVec n}

lemma kt_fixed_layers {L : RMVec n →ₗ[ZMod 2] RMVec (p+1)}
    (hp : p ≤ k) (hk : k ≤ n) (hm : InRM (n-k) n W)
    (hw : W.card + 2^(j+1) = 2^(k+1)) (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0)
    (hn : ∀ t, t ≠ 0 → (rmSlice W a L t).Nonempty) :
    ∃ u, u ≠ 0 ∧ (rmSlice W a L u).card + 2^(j+1) = 2*2^(k-p) ∧
      ∀ t, t ≠ 0 → t ≠ u → IsAffinePlane n (k-p) (rmSlice W a L t) := by
  classical
  let S := (Finset.univ : Finset (RMVec (p+1))).erase 0
  let f := fun t => (rmSlice W a L t).card
  have hc : S.card+1 = 2^(p+1) := by
    unfold S
    rw [Finset.card_erase_add_one (Finset.mem_univ _),Finset.card_univ]
    simp [RMVec]
  have hs : S.Nonempty := Finset.card_pos.mp (by
    have : 1 < (2:ℕ)^(p+1) := one_lt_pow₀ (by decide) (by omega)
    omega)
  have hsum : W.card = ∑ t ∈ S, f t := by
    change W.card = ∑ v ∈ S, (W.filter (fun x => L (toZMod x - a) = v)).card
    apply Finset.card_eq_sum_card_fiberwise
    exact fun x hx => Finset.mem_erase.mpr ⟨he x hx,Finset.mem_univ _⟩
  have hc' (t) (ht : t ∈ S) : InRM (n-(k-p)) n (rmSlice W a L t) := by
    rw [show n-(k-p)=n-k+p by omega]
    exact rm_empty_slice hm a L he (Finset.mem_erase.mp ht).1
  have hn' (t) (ht : t ∈ S) := hn t (Finset.mem_erase.mp ht).1
  have e : 2^(p+1)*2^(k-p) = (2:ℕ)^(k+1) := by rw [←pow_add,show p+1+(k-p)=k+1 by omega]
  have hpos : 0 < (2:ℕ)^(j+1) := by positivity
  obtain ⟨u,hu,ht,_,eq⟩ := rm_max_layer S f (2^(k-p)) _ hs hc
    (fun v hv => rm_weight_lower_bound (by omega : k-p ≤ n) (hn' v hv) (hc' v hv))
    (fun v hv => rm_first_gap (by omega : k-p ≤ n) (hn' v hv) (hc' v hv))
    (by rw [←hsum,e]; omega)
  rw [←hsum,e] at eq
  refine ⟨u,(Finset.mem_erase.mp hu).1,?_,?_⟩
  · change f u + _ = _; omega
  · intro t ht0 htu
    have h : t ∈ S := Finset.mem_erase.mpr ⟨ht0,Finset.mem_univ _⟩
    exact rm_minimum_plane (by omega : k-p ≤ n) (hn' t h) (hc' t h)
      (ht t (Finset.mem_erase.mpr ⟨htu,h⟩))

theorem kt_two_labels {L : RMVec n →ₗ[ZMod 2] RMVec 2} (hj : j+3 ≤ k)
    (hk : k ≤ n) (hm : InRM (n-k) n W) (hw : W.card + 2^(j+1) = 2^(k+1))
    (hr : rmRank (rmPeriods W) = j)
    (he : ∀ x ∈ W, L (toZMod x - a) ≠ 0) (hn : ∀ t, t ≠ 0 → (rmSlice W a L t).Nonempty) :
    KTTwoPlanes k j W := by
  obtain ⟨u,hu,hsize,ha⟩ := kt_fixed_layers (by omega : 1 ≤ k) hk hm hw he hn
  obtain ⟨b,hb,hbu⟩ := rm_other_label (by decide : 0 < 1) hu
  let c := b+u
  have hc : c ≠ 0 := rm_add_ne_zero hbu
  have hbc : b ≠ c := fun e => hu (add_left_cancel (e.symm.trans (add_zero b).symm))
  have hcu : c ≠ u := fun e => hb (add_right_cancel (e.trans (zero_add u).symm))
  have hsum : b+c = u := by unfold c; rw [← add_assoc,zmod2_add_self,zero_add]
  have lt : 2^(j+1) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0 < (2:ℕ)^(j+1) := by positivity
  have hkn := rm_strict_dim hk hm (by rw [pow_succ _ k] at hw; omega) (by omega)
  have hi := rm_pair_rank (by decide : 0 < 1) (by omega) hkn hm he hb hc hbc
    (ha b hb hbu) (ha c hc hcu) (by omega : j+1 ≤ k-1) (by rw [hsum]; exact hsize)
  have eq := Submodule.eq_of_le_of_finrank_eq
    (le_inf (kt_period_slices he hn b) (kt_period_slices he hn c)) (hr.trans hi.symm)
  have hca : InRM (n-(k-1)) n (rmSlice W a L b) := by
    rw [show n-(k-1)=n-k+1 by omega]
    exact rm_empty_slice hm a L he hb
  have ek : k-1+1 = k := by omega
  have hh := kt_three_planes (by omega : j+2 ≤ k-1) (by omega : k-1+2 ≤ n)
    (by rw [ek]; exact hm : InRM (n-(k-1+1)) n W) (by rw [ek]; exact hw) hr
    (ha b hb hbu) (ha c hc hcu) hca eq
  rwa [ek] at hh

def ktBitPair (f g : RMVec n →ₗ[ZMod 2] ZMod 2) : RMVec n →ₗ[ZMod 2] RMVec 2 :=
  LinearMap.pi (fun i => if i = 0 then f else g)

theorem kt_halves (hj : j+3 ≤ k)
    (hk : k ≤ n) (hm : InRM (n-k) n W) (hw : W.card + 2^(j+1) = 2^(k+1))
    (hr : rmRank (rmPeriods W) = j)
    (f : RMVec n →ₗ[ZMod 2] ZMod 2) (x y z : Cube n) (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (hyf : f (toZMod y - toZMod x) ≠ 0) (hzf : f (toZMod z - toZMod x) ≠ 0)
    (U : Submodule (ZMod 2) (RMVec n))
    (hu : ∀ t ∈ W, f (toZMod t - toZMod x) = 0 → toZMod t - toZMod x ∈ U)
    (hne : toZMod z - toZMod y ∉ U) : KTTwoPlanes k j W := by
  obtain ⟨g,hg,hgk⟩ := Submodule.exists_le_ker_of_notMem hne
  let L := ktBitPair f g
  let a := toZMod x + (toZMod z - toZMod y)
  have one : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
  have hf : f (toZMod z - toZMod y) = 0 := by
    rw [← sub_sub_sub_cancel_right (toZMod z) (toZMod y) (toZMod x),map_sub,
      one _ hzf,one _ hyf,sub_self]
  have e0 (t) : L (toZMod t - a) 0 = f (toZMod t - toZMod x) := by
    change f (toZMod t - a) = _
    rw [show toZMod t - a = (toZMod t - toZMod x) - (toZMod z - toZMod y) by unfold a; abel,
      map_sub,hf,sub_zero]
  have e1 (t) (ht : t ∈ W) (h : f (toZMod t - toZMod x) = 0) : L (toZMod t - a) 1 = 1 := by
    have h0 : g (toZMod t - toZMod x) = 0 := hgk (hu t ht h)
    change g (toZMod t - a) = _
    rw [show toZMod t - a = (toZMod t - toZMod x) - (toZMod z - toZMod y) by unfold a; abel,
      map_sub,h0,one _ hg]
    decide
  have he (t) (ht : t ∈ W) : L (toZMod t - a) ≠ 0 := by
    intro h
    have e : f (toZMod t - toZMod x) = 0 := (e0 t).symm.trans (congrFun h 0)
    have ne := e1 t ht e
    rw [h] at ne
    exact zero_ne_one ne
  apply kt_two_labels hj hk hm hw hr he
  intro t ht
  let F := fun t => L (toZMod t - a)
  have hxy : F x ≠ F y := by
    intro e
    apply hyf
    rw [←e0,←show L (toZMod x - a) = L (toZMod y - a) from e,e0,sub_self,map_zero]
  have hxz : F x ≠ F z := by
    intro e
    apply hzf
    rw [←e0,←show L (toZMod x - a) = L (toZMod z - a) from e,e0,sub_self,map_zero]
  have hyz : F y ≠ F z := by
    intro e
    apply hg
    rw [←sub_sub_sub_cancel_right (toZMod z) (toZMod y) a,map_sub]
    exact sub_eq_zero.mpr (congrFun e.symm 1)
  have cases' : ∀ (b c d v : RMVec 2), b ≠ 0 → c ≠ 0 → d ≠ 0 →
      b ≠ c → b ≠ d → c ≠ d → v ≠ 0 → v = b ∨ v = c ∨ v = d := by
    intro b c d v hb hc hd hbc hbd hcd hv
    have eq : ({0,b,c,d} : Finset (RMVec 2)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [RMVec,Ne.symm hb,Ne.symm hc,Ne.symm hd,hbc,hbd,hcd]
    have mem : v ∈ ({0,b,c,d} : Finset (RMVec 2)) := by rw [eq]; exact Finset.mem_univ _
    simpa [hv] using mem
  rcases cases' (F x) (F y) (F z) t (he x hx) (he y hy) (he z hz) hxy hxz hyz ht with e|e|e
  · exact ⟨x,Finset.mem_filter.mpr ⟨hx,e.symm⟩⟩
  · exact ⟨y,Finset.mem_filter.mpr ⟨hy,e.symm⟩⟩
  · exact ⟨z,Finset.mem_filter.mpr ⟨hz,e.symm⟩⟩
end

-- AXIOMS
#print axioms kt_fixed_layers
#print axioms kt_two_labels
#print axioms kt_halves
end GapsVerification
