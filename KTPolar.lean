module

public import KTParam

@[expose] public section
namespace GapsVerification
section
variable {V : Type} [AddCommGroup V] [Module KBit V]

def ktPolar (f : V → KBit) (u x : V) : KBit := f (x+u) - f x - (f u - f 0)
def ktQuad (f : V → KBit) : Prop := ∀ u x y, ktPolar f u (x+y) = ktPolar f u x + ktPolar f u y

lemma kt_sym (f : V → KBit) (u v : V) : ktPolar f u v = ktPolar f v u := by
  unfold ktPolar; rw [add_comm v u]; abel

lemma kt_alt (f : V → KBit) (u : V) : ktPolar f u u = 0 := by
  have he : u+u = 0 := by
    have h := add_smul (1:KBit) 1 u
    rw [show (1:KBit)+1 = 0 by decide,zero_smul,one_smul] at h
    exact h.symm
  unfold ktPolar
  rw [he]
  exact (by decide : ∀ a b : KBit, a-b-(b-a)=0) _ _

def ktCov {f : V → KBit} (hf : ktQuad f) (u : V) : V →ₗ[KBit] KBit where
  toFun := ktPolar f u
  map_add' := hf u
  map_smul' := by
    intro c x
    rcases (by decide : ∀ c : KBit, c=0 ∨ c=1) c with rfl|rfl
    · simp [ktPolar]
    · simp

lemma kt_plane_split {f : V → KBit} (hf : ktQuad f) (u v : V) (he : ktPolar f u v = 1) :
    ∃ (T : Submodule KBit V) (e : (T × KBit × KBit) ≃ₗ[KBit] V) (α β : KBit),
      v ∉ T ∧ ∀ (x : T) (s t : KBit), f (e (x,s,t)) = f x + s*α + t*β + s*t := by
  let A := ktCov hf u
  let B := ktCov hf v
  have au : A u = 0 := kt_alt f u
  have av : A v = 1 := he
  have bu : B u = 1 := (kt_sym _ _ _).trans he
  have bv : B v = 0 := kt_alt f v
  let T := A.ker ⊓ B.ker
  have ha (x : T) : A x = 0 := x.property.1
  have hb (x : T) : B x = 0 := x.property.2
  let E : (T × KBit × KBit) →ₗ[KBit] V :=
    { toFun := fun p => p.1.val + p.2.1 • u + p.2.2 • v
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_smul]; abel
      map_smul' := by intros; simp [smul_add,smul_smul] }
  have ei : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,s,t⟩ h
    change x.val + s • u + t • v = 0 at h
    have e1 := congrArg A h
    have e2 := congrArg B h
    simp only [map_add,map_smul,ha,hb,au,av,bu,bv,smul_eq_mul,mul_zero,mul_one,
      zero_add,add_zero,map_zero] at e1 e2
    rw [e1,e2,zero_smul,zero_smul,add_zero,add_zero] at h
    have ex : x = 0 := Subtype.ext h
    rw [ex,e1,e2]; rfl
  have es : Function.Surjective E := by
    intro y
    let x := y - B y • u - A y • v
    have hx : x ∈ T := by
      change A x = 0 ∧ B x = 0
      simp [x,au,av,bu,bv]
    refine ⟨(⟨x,hx⟩,B y,A y),?_⟩
    change x + B y • u + A y • v = y
    unfold x; abel
  refine ⟨T,LinearEquiv.ofBijective E ⟨ei,es⟩,f u - f 0,f v - f 0,?_,?_⟩
  · exact fun h => zero_ne_one ((show A v = 0 from h.1).symm.trans av)
  intro x s t
  change f (x.val + s • u + t • v) = _
  have h₁ : f (x.val+u) - f x.val - (f u - f 0) = 0 := ha x
  have h₂ : f (x.val+v) - f x.val - (f v - f 0) = 0 := hb x
  have h₃ : f (x.val+u+v) - f (x.val+u) - (f v - f 0) = 1 := by
    change B (x.val + u) = 1
    rw [map_add,hb,bu,zero_add]
  rcases (by decide : ∀ z : KBit, z=0 ∨ z=1) s with rfl|rfl <;>
    rcases (by decide : ∀ z : KBit, z=0 ∨ z=1) t with rfl|rfl <;> simp
  · linear_combination h₂
  · linear_combination h₁
  · linear_combination h₃ + h₁

lemma kt_extend_pair {d r : ℕ} (L : KPair d r →ₗ[KBit] V) (hi : Function.Bijective L) :
    ∃ M : KPair (d+1) r →ₗ[KBit] (V × KBit × KBit), Function.Bijective M ∧
      ∀ (x y : KVec (d+1)) (z : KVec r),
        M ((x,y),z) = (L (((fun i => x i.succ),(fun i => y i.succ)),z),x 0,y 0) := by
  let M : KPair (d+1) r →ₗ[KBit] (V × KBit × KBit) :=
    { toFun := fun p => (L (((fun i => p.1.1 i.succ),(fun i => p.1.2 i.succ)),p.2),p.1.1 0,p.1.2 0)
      map_add' := by
        rintro ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩
        apply Prod.ext
        · exact L.map_add (((fun i => x i.succ),(fun i => y i.succ)),z)
            (((fun i => u i.succ),(fun i => v i.succ)),w)
        · rfl
      map_smul' := by
        rintro c ⟨⟨x,y⟩,z⟩
        apply Prod.ext
        · exact L.map_smul c (((fun i => x i.succ),(fun i => y i.succ)),z)
        · rfl }
  refine ⟨M,⟨?_,?_⟩,fun _ _ _ => rfl⟩
  · rintro ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩ h
    have he : (((fun i : Fin d => x i.succ),(fun i : Fin d => y i.succ)),z) =
        (((fun i => u i.succ),(fun i => v i.succ)),w) := hi.1 (congrArg Prod.fst h)
    have e0 : (x 0,y 0) = (u 0,v 0) := congrArg Prod.snd h
    have hz : z = w := congrArg Prod.snd he
    refine Prod.ext (Prod.ext ?_ ?_) hz
    · funext i
      exact Fin.cases (congrArg Prod.fst e0) (fun t => congrFun (congrArg Prod.fst (congrArg Prod.fst he)) t) i
    · funext i
      exact Fin.cases (congrArg Prod.snd e0) (fun t => congrFun (congrArg Prod.snd (congrArg Prod.fst he)) t) i
  · rintro ⟨a,s,t⟩
    obtain ⟨⟨⟨x,y⟩,z⟩,e⟩ := hi.2 a
    refine ⟨((Fin.cons s x,Fin.cons t y),z),?_⟩
    simp [M,e]
end


lemma kt_pair_dim (d r : ℕ) : Module.finrank KBit (KPair d r) = 2*d+r := by
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_fin_fun,two_mul]

theorem kt_quadratic_normal {V : Type} [AddCommGroup V] [Module KBit V] [Fintype V]
    (f : V → KBit) (hf : ktQuad f) (hno : ∀ v, ∃ x, f (x+v) = f x) :
    ∃ (d r : ℕ) (b : V) (c : KBit) (L : KPair d r →ₗ[KBit] V), Function.Bijective L ∧
      ∀ p, f (b + L p) = ktQ p + c := by
  classical
  by_cases h : ∀ u v, ktPolar f u v = 0
  · have hconst (w) : f w = f 0 := by
      obtain ⟨x,hx⟩ := hno w
      have e := h w x
      unfold ktPolar at e
      rw [hx,sub_self,zero_sub,neg_eq_zero,sub_eq_zero] at e
      exact e
    let r := Module.finrank KBit V
    let e := LinearEquiv.ofFinrankEq (R := KBit) (KPair 0 r) V
      (by rw [kt_pair_dim]; simp [r])
    refine ⟨0,r,0,f 0,e.toLinearMap,e.bijective,fun p => ?_⟩
    rw [hconst]
    simp [ktQ]
  push Not at h
  obtain ⟨u,v,h⟩ := h
  have h1 : ktPolar f u v = 1 := ((by decide : ∀ a : KBit, a = 0 ∨ a = 1) _).resolve_left h
  obtain ⟨T,e,α,β,hv,he⟩ := kt_plane_split hf u v h1
  let f' : T → KBit := fun x => f (e (x,0,0))
  have he' (x : T) (s t : KBit) : f (e (x,s,t)) = f' x + s*α + t*β + s*t := by
    unfold f'
    rw [he x s t,he x 0 0]
    simp
  have hf' : ktQuad f' := by
    intro x y z
    have h' := hf (e (x,0,0)) (e (y,0,0)) (e (z,0,0))
    simpa only [ktPolar,f',←map_add,Prod.mk_add_mk,add_zero,← map_zero e,
      Prod.mk_zero_zero] using h'
  have no' (w : T) : ∃ x, f' (x+w) = f' x := by
    obtain ⟨x,hx⟩ := hno (e (w,0,0))
    obtain ⟨⟨y,s,t⟩,rfl⟩ := e.surjective x
    rw [←map_add,show (y,s,t)+(w,0,0)=(y+w,s,t) by simp,he' _ s t,he' _ s t] at hx
    exact ⟨y,add_right_cancel (add_right_cancel (add_right_cancel hx))⟩
  letI : Fintype T := Fintype.ofFinite T
  have smaller : Fintype.card T < Fintype.card V :=
    Fintype.card_lt_of_injective_not_surjective T.subtype T.subtype_injective
      (fun hs => by obtain ⟨x,rfl⟩ := hs v; exact hv x.property)
  obtain ⟨d,r,b,c,L,hi,hl⟩ := kt_quadratic_normal f' hf' no'
  obtain ⟨M,hm,em⟩ := kt_extend_pair L hi
  refine ⟨d+1,r,e (b,β,α),c+α*β,e.toLinearMap.comp M,e.bijective.comp hm,?_⟩
  rintro ⟨⟨x,y⟩,z⟩
  change f (e (b,β,α) + e (M ((x,y),z))) = _
  rw [← map_add,em]
  simp only [Prod.mk_add_mk,he',hl]
  unfold ktQ
  rw [Fin.sum_univ_succ]
  have bit : ∀ a b s t : KBit, (b+s)*a+(a+t)*b+(b+s)*(a+t) = s*t+a*b := by decide
  simp only
  linear_combination bit α β (x 0) (y 0)
termination_by Fintype.card V
decreasing_by exact smaller

-- AXIOMS
#print axioms kt_sym
#print axioms kt_alt
#print axioms kt_plane_split
#print axioms kt_extend_pair
#print axioms kt_pair_dim
#print axioms kt_quadratic_normal
end GapsVerification
