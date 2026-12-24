module

public import KTBridge

@[expose] public section

namespace GapsVerification

lemma kt_Q_generates {d r : ℕ} (hd : 2 ≤ d) (U : Submodule KBit (KPair d r))
    (h : ∀ p q : KPair d r, ktQ p = 1 → ktQ q = 1 → q - p ∈ U) :
    ∀ v, v ∈ U := by
  let e := fun (i : Fin d) => (Pi.single i (1:KBit) : KVec d)
  have he (i : Fin d) : ktQ ((e i,e i),(0:KVec r)) = 1 := by
    simp [ktQ, e, Pi.single_apply]
  have pair (i : Fin d) : ∃ j : Fin d, j ≠ i := by
    haveI : Nontrivial (Fin d) := ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩
    exact exists_ne i
  have L (i : Fin d) (a : KBit) : ((Pi.single i a,0),0) ∈ U := by
    obtain ⟨j,hj⟩ := pair i
    have q := h _ (((e j + Pi.single i a), e j),0) (he j) (by
      simp [ktQ, e, add_mul, Finset.sum_add_distrib, Pi.single_apply, hj, Ne.symm hj])
    simpa using q
  have R (i : Fin d) (a : KBit) : ((0,Pi.single i a),0) ∈ U := by
    obtain ⟨j,hj⟩ := pair i
    have q := h _ ((e j, (e j + Pi.single i a)),0) (he j) (by
      simp [ktQ, e, mul_add, Finset.sum_add_distrib, Pi.single_apply, hj, Ne.symm hj])
    simpa using q
  rintro ⟨⟨a,c⟩,z⟩
  let i : Fin d := ⟨0,by omega⟩
  have hz : ((0 : KVec d × KVec d),z) ∈ U := by
    have q := h _ ((e i,e i),z) (he i) (he i)
    simpa using q
  let I := LinearMap.inl KBit (KVec d × KVec d) (KVec r)
  let A := I.comp (LinearMap.inl KBit (KVec d) (KVec d))
  let B := I.comp (LinearMap.inr KBit (KVec d) (KVec d))
  have ha : A a ∈ U := by
    rw [← Finset.univ_sum_single a, map_sum]
    exact U.sum_mem fun j _ => L j (a j)
  have hc : B c ∈ U := by
    rw [← Finset.univ_sum_single c, map_sum]
    exact U.sum_mem fun j _ => R j (c j)
  change ((a,0),0) ∈ U at ha
  change ((0,c),0) ∈ U at hc
  simpa using U.add_mem (U.add_mem ha hc) hz

theorem normalFormB_affine_hull {n d r : ℕ} {b : KVec n}
    {L : KPair d r →ₗ[KBit] KVec n} {W : Finset (Cube n)}
    (hi : Function.Injective L) (hb : ktB b L W) (hd : 2 ≤ d) :
    ∃ P, IsAffinePlane n (2*d+r) P ∧ W ⊆ P ∧
      ∀ (s : ℕ) (A : Finset (Cube n)), IsAffinePlane n s A → W ⊆ A → P ⊆ A ∧ 2*d+r ≤ s := by
  obtain ⟨P,hp,hs,hm⟩ := normalFormB_plane hi hb
  refine ⟨P,hp,hs,?_⟩
  intro s A hA hw
  have hc := affine_plane_card hA
  obtain ⟨x₀,U,_,ha⟩ := hA
  have hq (p : KPair d r) (e : ktQ p = 1) : b + L p - toZMod x₀ ∈ U := by
    have t := (ha _).mp (hw ((ktB_eval hi hb p).mpr e))
    rwa [kt_of] at t
  have hdir : ∀ v, L v ∈ U := by
    apply kt_Q_generates hd (U.comap L)
    intro p q ep eq
    change L (q-p) ∈ U
    rw [map_sub, show L q - L p = (b+L q-toZMod x₀) - (b+L p-toZMod x₀) by abel]
    exact U.sub_mem (hq q eq) (hq p ep)
  let i : Fin d := ⟨0,by omega⟩
  let p : KPair d r := ((Pi.single i 1, Pi.single i 1),0)
  have hpq : ktQ p = 1 := by simp [ktQ,p,Pi.single_apply]
  have sub : P ⊆ A := by
    intro x hx
    obtain ⟨v,e⟩ := (hm x).mp hx
    rw [ha,e,show b+L v-toZMod x₀ = (b+L p-toZMod x₀) + L (v-p) by rw [map_sub]; abel]
    exact U.add_mem (hq p hpq) (hdir _)
  refine ⟨sub, ?_⟩
  have hle := Finset.card_le_card sub
  rw [hc,affine_plane_card hp] at hle
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

-- AXIOMS
#print axioms kt_Q_generates
#print axioms normalFormB_affine_hull
end GapsVerification
