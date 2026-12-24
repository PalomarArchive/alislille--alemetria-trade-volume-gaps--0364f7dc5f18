module

public import KTInduction

@[expose] public section
namespace GapsVerification
section
variable {n k d r : ℕ} {U V H : Submodule KBit (KVec n)} {W A B : Finset (Cube n)}

lemma kt_parameter (h : rmRank U = d) :
    ∃ L : KVec d →ₗ[KBit] KVec n, Function.Injective L ∧ ∀ v, v ∈ U ↔ ∃ x, L x = v := by
  let e := LinearEquiv.ofFinrankEq (R := KBit) (KVec d) U
    ((Module.finrank_fin_fun KBit).trans h.symm)
  refine ⟨U.subtype.comp e.toLinearMap, U.subtype_injective.comp e.injective,?_⟩
  intro v
  constructor
  · intro hv
    obtain ⟨x,ex⟩ := e.surjective ⟨v,hv⟩
    exact ⟨x,congrArg Subtype.val ex⟩
  · rintro ⟨x,rfl⟩
    exact (e x).property

lemma kt_minimum_coords (ha : IsAffinePlane n k W) :
    ∃ (b : KVec n) (L : KVec k →ₗ[KBit] KVec n),
      Function.Injective L ∧ ∀ x, x ∈ W ↔ ktImage b L x := by
  obtain ⟨z,U,hd,hU⟩ := ha
  obtain ⟨L,hi,h⟩ := kt_parameter hd
  refine ⟨toZMod z,L,hi,fun x => ?_⟩
  rw [hU,h]
  exact ⟨fun ⟨p,e⟩ => ⟨p,by rw [e,add_sub_cancel]⟩,
    fun ⟨p,e⟩ => ⟨p,by rw [e,add_sub_cancel_left]⟩⟩

lemma kt_complement (he : H ≤ U) (hH : rmRank H = r) (hU : rmRank U = d+r) :
    ∃ T, Disjoint H T ∧ H ⊔ T = U ∧ rmRank T = d := by
  obtain ⟨P,hP⟩ := H.exists_isCompl
  let T := U ⊓ P
  have ht : Disjoint H T := hP.disjoint.mono_right inf_le_right
  have eq : H ⊔ T = U := by
    apply le_antisymm (sup_le he inf_le_left)
    intro x hx
    have h : x ∈ H ⊔ P := by rw [hP.sup_eq_top]; trivial
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr ⟨u,hu,v,⟨by simpa using U.sub_mem hx (he hu),hv⟩,rfl⟩
  have e := Submodule.finrank_sup_add_finrank_inf_eq H T
  rw [eq,ht.eq_bot,finrank_bot,add_zero] at e
  change rmRank U = rmRank H + rmRank T at e
  rw [hH,hU] at e
  exact ⟨T,ht,eq,by omega⟩

lemma kt_param_pair (hU : rmRank U = d+r) (hV : rmRank V = d+r)
    (hH : rmRank (U ⊓ V) = r) :
    ∃ L : KPair d r →ₗ[KBit] KVec n, Function.Injective L ∧
      (∀ v, v ∈ U ↔ ∃ x z, L ((x,0),z) = v) ∧ (∀ v, v ∈ V ↔ ∃ y z, L ((0,y),z) = v) := by
  let H := U ⊓ V
  obtain ⟨T,hT,eT,dT⟩ := kt_complement (H := H) inf_le_left hH hU
  obtain ⟨P,hP,eP,dP⟩ := kt_complement (H := H) inf_le_right hH hV
  obtain ⟨X,iX,mX⟩ := kt_parameter dT
  obtain ⟨Y,iY,mY⟩ := kt_parameter dP
  obtain ⟨Z,iZ,mZ⟩ := kt_parameter hH
  let L : KPair d r →ₗ[KBit] KVec n :=
    { toFun := fun t => Z t.2 + X t.1.1 + Y t.1.2
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,map_add]; abel
      map_smul' := by intros; simp [smul_add] }
  have m (x y z) : L ((x,y),z) = Z z + X x + Y y := rfl
  have h₁ (v) : v ∈ U ↔ ∃ x z, L ((x,0),z) = v := by
    rw [← eT,Submodule.mem_sup]
    constructor
    · rintro ⟨u,hu,w,hw,rfl⟩
      obtain ⟨x,rfl⟩ := (mX _).mp hw
      obtain ⟨z,rfl⟩ := (mZ _).mp hu
      exact ⟨x,z,by rw [m,map_zero,add_zero]⟩
    · rintro ⟨x,z,rfl⟩
      exact ⟨_,(mZ _).mpr ⟨z,rfl⟩,_,(mX _).mpr ⟨x,rfl⟩,by rw [m,map_zero,add_zero]⟩
  have h₂ (v) : v ∈ V ↔ ∃ y z, L ((0,y),z) = v := by
    rw [← eP,Submodule.mem_sup]
    constructor
    · rintro ⟨u,hu,w,hw,rfl⟩
      obtain ⟨y,rfl⟩ := (mY _).mp hw
      obtain ⟨z,rfl⟩ := (mZ _).mp hu
      exact ⟨y,z,by rw [m,map_zero,add_zero]⟩
    · rintro ⟨y,z,rfl⟩
      exact ⟨_,(mZ _).mpr ⟨z,rfl⟩,_,(mY _).mpr ⟨y,rfl⟩,by rw [m,map_zero,add_zero]⟩
  refine ⟨L,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_),h₁,h₂⟩
  rintro ⟨⟨x,y⟩,z⟩ e
  rw [m] at e
  have ey : Y y = -(Z z + X x) := eq_neg_of_add_eq_zero_right e
  have hy : Y y ∈ H := by
    refine ⟨?_,(h₂ _).mpr ⟨y,0,by rw [m,map_zero,map_zero,zero_add,zero_add]⟩⟩
    rw [ey]
    exact U.neg_mem ((h₁ _).mpr ⟨x,z,by rw [m,map_zero,add_zero]⟩)
  have y0 : Y y = 0 := Submodule.disjoint_def.mp hP _ hy ((mY _).mpr ⟨y,rfl⟩)
  rw [y0,add_zero] at e
  have hx : X x ∈ H := by
    rw [eq_neg_of_add_eq_zero_right e]
    exact H.neg_mem ((mZ _).mpr ⟨z,rfl⟩)
  have x0 := Submodule.disjoint_def.mp hT _ hx ((mX _).mpr ⟨x,rfl⟩)
  rw [x0,add_zero] at e
  have ex : x = 0 := iX (x0.trans (map_zero X).symm)
  have ey0 : y = 0 := iY (y0.trans (map_zero Y).symm)
  have ez : z = 0 := iZ (e.trans (map_zero Z).symm)
  rw [ex,ey0,ez]; rfl

theorem kt_A_coords (ha : IsAffinePlane n (d+r) A) (hb : IsAffinePlane n (d+r) B)
    (hc : (A ∩ B).card = 2^r) (he : W = symmDiff A B) :
    ∃ (b : KVec n) (L : KPair d r →ₗ[KBit] KVec n),
      Function.Injective L ∧ ktA b L W := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by rw [hc]; positivity)
  obtain ⟨ha',hb'⟩ := Finset.mem_inter.mp hz
  have hi : IsAffinePlane n (rmRank (rmPeriods A ⊓ rmPeriods B)) (A ∩ B) := by
    refine ⟨z,_,rfl,fun x => ?_⟩
    rw [Finset.mem_inter,(rm_plane_dir ha).2 z ha',(rm_plane_dir hb).2 z hb']
    rfl
  have eq := Nat.pow_right_injective (by decide : 2 ≤ 2) ((affine_plane_card hi).symm.trans hc)
  obtain ⟨L,hL,hu,hv⟩ := kt_param_pair (rm_plane_dir ha).1 (rm_plane_dir hb).1 eq
  refine ⟨toZMod z,L,hL,?_⟩
  intro x
  rw [he,Finset.mem_symmDiff,(rm_plane_dir ha).2 z ha',(rm_plane_dir hb).2 z hb',hu,hv]
  constructor
  · rintro (⟨⟨t,s,e⟩,h⟩|⟨⟨t,s,e⟩,h⟩)
    · refine ⟨((t,0),s),by rw [e,add_sub_cancel],Or.inr ⟨rfl,?_⟩⟩
      change t ≠ 0; rintro rfl; exact h ⟨0,s,e⟩
    · refine ⟨((0,t),s),by rw [e,add_sub_cancel],Or.inl ⟨rfl,?_⟩⟩
      change t ≠ 0; rintro rfl; exact h ⟨0,s,e⟩
  · rintro ⟨⟨⟨t,w⟩,s⟩,e,h⟩
    rw [e,add_sub_cancel_left]
    change (t = 0 ∧ w ≠ 0) ∨ (w = 0 ∧ t ≠ 0) at h
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · right
      refine ⟨⟨w,s,rfl⟩,?_⟩
      rintro ⟨t,v,e⟩
      exact h (congrArg (fun p : KPair d r => p.1.2) (hL e).symm)
    · left
      refine ⟨⟨t,s,rfl⟩,?_⟩
      rintro ⟨w,v,e⟩
      exact h (congrArg (fun p : KPair d r => p.1.1) (hL e).symm)
end

-- AXIOMS
#print axioms kt_parameter
#print axioms kt_minimum_coords
#print axioms kt_complement
#print axioms kt_param_pair
#print axioms kt_A_coords
end GapsVerification
