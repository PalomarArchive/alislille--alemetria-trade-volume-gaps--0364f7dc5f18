module

public import KTPolar

@[expose] public section
namespace GapsVerification
section
variable {n k : ℕ} {W P : Finset (Cube n)}
    {a : Cube n} {U : Submodule KBit (KVec n)}

def ktPoint (a : Cube n) (x : U) := ofZMod (toZMod a + x.val)
def ktIndicator (W : Finset (Cube n)) (a : Cube n) (x : U) : KBit :=
  if ktPoint a x ∈ W then 1 else 0

lemma kt_point_add (a : Cube n) (x v : U) :
    ktPoint a (x+v) = flip (ofZMod v.val) (ktPoint a x) := by
  apply toZMod_inj
  unfold ktPoint
  rw [toZMod_flip,kt_of,kt_of,kt_of,Submodule.coe_add,add_assoc]

lemma kt_indicator_diff (W : Finset (Cube n)) (a : Cube n) (x v : U) :
    ktIndicator (symmDiff W (rmShift (ofZMod v.val) W)) a x =
      ktIndicator W a (x+v) - ktIndicator W a x := by
  unfold ktIndicator
  rw [kt_point_add]
  by_cases h : ktPoint a x ∈ W <;> by_cases h' : flip (ofZMod v.val) (ktPoint a x) ∈ W <;>
    simp [Finset.mem_symmDiff,rmShift_mem,h,h']

lemma kt_point_mem (ha : ∀ x, x ∈ P ↔ toZMod x - toZMod a ∈ U) (x : U) :
    ktPoint a x ∈ P := by
  rw [ha,ktPoint,kt_of,add_sub_cancel_left]
  exact x.property

lemma kt_point_onto (ha : ∀ x, x ∈ P ↔ toZMod x - toZMod a ∈ U) {x : Cube n} (hx : x ∈ P) :
    ∃ z : U, ktPoint a z = x := by
  refine ⟨⟨_,(ha x).mp hx⟩,toZMod_inj ?_⟩
  rw [ktPoint,kt_of]
  exact add_sub_cancel _ _

theorem kt_flat_quad (hkn : k+2 ≤ n) (hm : InRM (n-k) n W)
    (hlt : W.card < 2^(k+1)) (hs : W ⊆ P) (hd : rmRank U = k+2)
    (ha : ∀ x, x ∈ P ↔ toZMod x - toZMod a ∈ U) :
    ktQuad (fun x : U => ktIndicator W a x) ∧
    ∀ v : U, ∃ x : U, ktIndicator W a (x+v) = ktIndicator W a x := by
  have hp : P.card = 2^(k+2) := affine_plane_card ⟨a,U,hd,ha⟩
  have hper (x : U) := (affine_plane_period_iff ha (ofZMod x.val)).mpr (by rw [kt_of]; exact x.property)
  constructor
  · intro u x y
    let D := symmDiff W (rmShift (ofZMod u.val) W)
    let T := symmDiff D (rmShift (ofZMod y.val) D)
    have hD : InRM (n-(k+1)) n D := rm_derivative_code (by omega : k < n) hm _
    have hT : T ⊆ P := rm_diff_inside (rm_diff_inside hs (hper u)) (hper y)
    have eq : T = ∅ ∨ T = P := by
      rcases rm_derivative_bound (by omega : k+1 ≤ n) hD (ofZMod y.val) with h|h
      · left
        have e : rmShift (ofZMod y.val) D = D := Finset.ext fun z => (rmShift_mem _ _ _).trans (h z).symm
        simp [T,e]
      · right
        exact Finset.eq_of_subset_of_card_le hT (by rw [hp]; exact h)
    have hc : ktIndicator T a x = ktIndicator T a (0 : U) := by
      rcases eq with e|e
      · simp [ktIndicator,e]
      · simp [ktIndicator,e,kt_point_mem ha]
    unfold T D at hc
    simp only [kt_indicator_diff,zero_add] at hc
    unfold ktPolar
    linear_combination hc
  · intro v
    let D := symmDiff W (rmShift (ofZMod v.val) W)
    have hlt' : D.card < P.card := by
      have h := symmDiff_card_eq W (rmShift (ofZMod v.val) W)
      rw [rmShift_card] at h
      unfold D
      rw [hp,pow_succ _ (k+1)]
      omega
    obtain ⟨x,hx,hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
    obtain ⟨z,rfl⟩ := kt_point_onto ha hx
    refine ⟨z,sub_eq_zero.mp ?_⟩
    rw [← kt_indicator_diff]
    exact if_neg hx'

theorem kt_flat_coords (hkn : k+2 ≤ n) (hm : InRM (n-k) n W)
    (hlt : W.card < 2^(k+1)) (hp : IsAffinePlane n (k+2) P) (hs : W ⊆ P) :
    ∃ (d r : ℕ) (b : KVec n) (L : KPair d r →ₗ[KBit] KVec n),
      2*d+r = k+2 ∧ Function.Injective L ∧ ktB b L W := by
  classical
  have hpc := affine_plane_card hp
  obtain ⟨a,U,hd,ha⟩ := hp
  letI : Fintype U := Fintype.ofFinite U
  obtain ⟨hf,hno⟩ := kt_flat_quad hkn hm hlt hs hd ha
  obtain ⟨d,r,b,c,M,hM,he⟩ := kt_quadratic_normal (fun x : U => ktIndicator W a x) hf hno
  let z := toZMod a + b.val
  let L := U.subtype.comp M
  have hi : Function.Injective L := U.subtype_injective.comp hM.1
  have hdim : 2*d+r = k+2 :=
    (kt_pair_dim d r).symm.trans ((LinearEquiv.ofBijective M hM).finrank_eq.trans hd)
  have eq (p) : toZMod (ktPoint a (b + M p)) = z + L p := by
    rw [ktPoint,kt_of,Submodule.coe_add,←add_assoc]; rfl
  have him (x) (hx : x ∈ P) : ∃ p, toZMod x = z + L p := by
    obtain ⟨t,rfl⟩ := kt_point_onto ha hx
    obtain ⟨p,ep⟩ := hM.2 (t-b)
    exact ⟨p,by rw [← eq,ep,add_sub_cancel]⟩
  have hm' (x) (p) (e : toZMod x = z + L p) :
      x ∈ P ∧ (x ∈ W ↔ ktQ p + c = 1) := by
    have ex := toZMod_inj (e.trans (eq p).symm)
    rw [ex]
    refine ⟨kt_point_mem ha _,?_⟩
    have hh : ktIndicator W a (b + M p) = ktQ p + c := he p
    rw [←hh]
    simp [ktIndicator]
  have hc : c = 0 := by
    by_contra hn
    have h1 : c = 1 := ((by decide : ∀ z : KBit, z=0 ∨ z=1) _).resolve_left hn
    have hB : ktB z L (P \ W) := by
      intro x
      rw [Finset.mem_sdiff]
      constructor
      · rintro ⟨hx,hx'⟩
        obtain ⟨p,e⟩ := him x hx
        refine ⟨p,e,?_⟩
        have hne : ktQ p + 1 ≠ 1 := by simpa only [h1] using (hm' x p e).2.not.mp hx'
        exact (by decide : ∀ q : KBit, q+1 ≠ 1 → q=1) _ hne
      · rintro ⟨p,e,hq⟩
        refine ⟨(hm' x p e).1,?_⟩
        rw [(hm' x p e).2,hq,h1]
        decide
    have hcard := normalFormB_weight hi hB hdim
    rw [Finset.card_sdiff_of_subset hs,hpc,pow_succ _ (k+1)] at hcard
    have : 0 < (2:ℕ)^(k+1-d) := by positivity
    omega
  refine ⟨d,r,z,L,hdim,hi,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨p,e⟩ := him x (hs hx)
    exact ⟨p,e,by simpa [hc] using (hm' x p e).2.mp hx⟩
  · rintro ⟨p,e,hq⟩
    exact (hm' x p e).2.mpr (by rw [hc,add_zero,hq])
end


theorem kasami_tokura_normal_form : KTNormalFormStatement := by
  intro n k W hk hkn hm hn hlt
  rcases kasami_tokura n k W hk hkn hm hn hlt with
    h | ⟨A,B,d,hd,hd' ,hdn,ha,hb,_,hc,he⟩ | ⟨h2,h4,ν,P,_,hv,hvk,hp,hs,hw,_,_⟩
  · exact Or.inl (kt_minimum_coords h)
  · have e : d+(k-d) = k := Nat.add_sub_of_le hd'
    obtain ⟨b,L,hi,hA⟩ := kt_A_coords (d := d) (r := k-d)
      (by rwa [e] : IsAffinePlane n (d+(k-d)) A)
      (by rwa [e] : IsAffinePlane n (d+(k-d)) B) hc he
    exact Or.inr (Or.inl ⟨d,b,L,hd,hd',hdn,hi,hA⟩)
  · obtain ⟨d,r,b,L,hd,hi,hB⟩ := kt_flat_coords (by omega) hm hlt hp hs
    have hw' := normalFormB_weight hi hB hd
    have e₁ : (2:ℕ)^(k+1-d) ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have e₂ : (2:ℕ)^(k+1-ν) ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have eq := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (show (2:ℕ)^(k+1-d) = 2^(k+1-ν) by omega)
    have hr : r = k+2-2*d := by omega
    subst r
    exact Or.inr (Or.inr ⟨d,b,L,h2,by omega,by omega,hi,hB⟩)

theorem gaps_via_normal_form : GapsStatement :=
  gaps_from_classical_normal_form kasami_tokura_normal_form

-- AXIOMS
#print axioms kt_point_add
#print axioms kt_indicator_diff
#print axioms kt_point_mem
#print axioms kt_point_onto
#print axioms kt_flat_quad
#print axioms kt_flat_coords
#print axioms kasami_tokura_normal_form
#print axioms gaps_via_normal_form
end GapsVerification
