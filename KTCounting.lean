module

public import KTProjection

@[expose] public section
namespace GapsVerification
section
variable {n l j p : ℕ} {α : Type} [DecidableEq α]
    {H K G : Submodule (ZMod 2) (RMVec n)}
    {D : α → Submodule (ZMod 2) (RMVec n)} {S : Finset α} {b : α}

lemma kt_dirs_subset (h : H ≤ K) : rmDirs H ⊆ rmDirs K :=
  fun v hv => (rmDirs_mem _ _).mpr (h ((rmDirs_mem _ _).mp hv))

lemma kt_partition (hh : ∀ t ∈ S, H ≤ D t)
    (hx : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → D s ⊓ D t ≤ H) :
    (S.biUnion (fun t => rmDirs (D t) \ rmDirs H)).card =
      ∑ t ∈ S, ((2:ℕ)^rmRank (D t) - 2^rmRank H) := by
  have hd : (↑S : Set α).PairwiseDisjoint (fun t => rmDirs (D t) \ rmDirs H) := by
    intro s hs t ht e
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨hv₁,hv₂⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hw₁,_⟩ := Finset.mem_sdiff.mp hw
    exact hv₂ ((rmDirs_mem _ _).mpr (hx s hs t ht e
      ⟨(rmDirs_mem _ _).mp hv₁,(rmDirs_mem _ _).mp hw₁⟩))
  rw [Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.card_sdiff_of_subset (kt_dirs_subset (hh t ht)),rmDirs_card,rmDirs_card]

lemma kt_cover (hn : S.Nonempty) (hc : S.card+1 = 2^p) (hK : rmRank K ≤ l+p)
    (hH : rmRank H = l) (hd : ∀ t ∈ S, rmRank (D t) = l+1)
    (hh : ∀ t ∈ S, H ≤ D t) (hs : ∀ t ∈ S, D t ≤ K)
    (hx : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → D s ⊓ D t ≤ H)
    (v : RMVec n) (hv : v ∈ K) (hne : v ∉ H) : ∃ t ∈ S, v ∈ D t := by
  let R := S.biUnion (fun t => rmDirs (D t) \ rmDirs H)
  have sub : R ⊆ rmDirs K \ rmDirs H := by
    intro u hu
    obtain ⟨t,ht,h⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨e,f⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_sdiff.mpr ⟨kt_dirs_subset (hs t ht) e,f⟩
  obtain ⟨s,hss⟩ := hn
  have eq : R = rmDirs K \ rmDirs H := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_sdiff_of_subset (kt_dirs_subset ((hh s hss).trans (hs s hss))),rmDirs_card,rmDirs_card]
    unfold R
    rw [kt_partition hh hx]
    have he (t) (ht : t ∈ S) : (2:ℕ)^rmRank (D t) - 2^rmRank H = 2^l := by
      rw [hd t ht,hH,pow_succ]; omega
    rw [Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul]
    have hle : (2:ℕ)^rmRank K ≤ 2^(l+p) := Nat.pow_le_pow_right (by decide) hK
    rw [pow_add,←hc,mul_add,mul_one,mul_comm] at hle
    change 2^rmRank K - 2^rmRank H ≤ _
    rw [hH]; omega
  have h : ofZMod v ∈ R := by rw [eq,Finset.mem_sdiff,rmDirs_mem,rmDirs_mem,rm_tz]; exact ⟨hv,hne⟩
  obtain ⟨t,ht,e⟩ := Finset.mem_biUnion.mp h
  have hv' := (rmDirs_mem _ _).mp (Finset.mem_sdiff.mp e).1
  rw [rm_tz] at hv'
  exact ⟨t,ht,hv'⟩

theorem kt_outside (hp : 0 < p) (hj : j ≤ l) (hb : b ∈ S) (hc : S.card+1 = 2^p)
    (hK : rmRank K ≤ l+p) (hH : rmRank H = l) (hG : rmRank G = l+1)
    (hd : ∀ t ∈ S, rmRank (D t) = l+1)
    (hh : ∀ t ∈ S, H ≤ D t) (hs : ∀ t ∈ S, D t ≤ K)
    (hx : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → D s ⊓ D t ≤ H)
    (hgb : rmRank (G ⊓ D b) = j) (hgh : rmRank (G ⊓ H) = j)
    (hgt : ∀ t ∈ S, t ≠ b → rmRank (G ⊓ D t) = l) : ¬ G ≤ K := by
  intro h
  have h' (t) (ht : t ∈ S) : G ⊓ H ≤ G ⊓ D t := inf_le_inf_left _ (hh t ht)
  have h'' (s) (hs' : s ∈ S) (t) (ht : t ∈ S) (e : s ≠ t) :
      (G ⊓ D s) ⊓ (G ⊓ D t) ≤ G ⊓ H := by
    rw [← inf_inf_distrib_left]
    exact inf_le_inf_left _ (hx s hs' t ht e)
  have hsum := kt_partition (D := fun t => G ⊓ D t) h' h''
  have he : S.biUnion (fun t => rmDirs (G ⊓ D t) \ rmDirs (G ⊓ H)) =
      rmDirs G \ rmDirs (G ⊓ H) := by
    ext v
    simp only [Finset.mem_biUnion,Finset.mem_sdiff,rmDirs_mem,Submodule.mem_inf]
    constructor
    · rintro ⟨_,_,⟨e,_⟩,hn⟩; exact ⟨e,hn⟩
    · rintro ⟨e,hn⟩
      obtain ⟨t,ht,et⟩ := kt_cover ⟨b,hb⟩ hc hK hH hd hh hs hx _ (h e) (fun h0 => hn ⟨e,h0⟩)
      exact ⟨t,ht,⟨e,et⟩,hn⟩
  rw [he,Finset.card_sdiff_of_subset (kt_dirs_subset inf_le_left),rmDirs_card,rmDirs_card] at hsum
  change (2:ℕ)^rmRank G - 2^rmRank (G ⊓ H) = _ at hsum
  rw [hG,hgh,← Finset.sum_erase_add _ _ hb,hgb,Nat.sub_self,add_zero] at hsum
  have et (t) (ht : t ∈ S.erase b) : (2:ℕ)^rmRank (G ⊓ D t) - 2^j = 2^l - 2^j := by
    rw [hgt t (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1]
  rw [Finset.sum_congr rfl et,Finset.sum_const,smul_eq_mul] at hsum
  have heven : 2 ∣ (S.erase b).card := by
    have e := Finset.card_erase_add_one hb
    have hdiv : 2 ∣ (2:ℕ)^p := dvd_pow_self _ (by omega)
    omega
  have hpow := Nat.pow_dvd_pow 2 hj
  have ht : 2^(j+1) ∣ (2:ℕ)^(l+1) - 2^j := by
    rw [hsum,pow_succ,mul_comm]
    exact Nat.mul_dvd_mul heven (Nat.dvd_sub hpow (dvd_refl _))
  have le : (2:ℕ)^j ≤ 2^(l+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hdv : 2^(j+1) ∣ (2:ℕ)^j := by
    apply (Nat.dvd_add_iff_right ht).mpr
    rw [Nat.sub_add_cancel le]
    exact Nat.pow_dvd_pow 2 (by omega)
  exact (Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega))) hdv
end

-- AXIOMS
#print axioms kt_dirs_subset
#print axioms kt_partition
#print axioms kt_cover
#print axioms kt_outside
end GapsVerification
