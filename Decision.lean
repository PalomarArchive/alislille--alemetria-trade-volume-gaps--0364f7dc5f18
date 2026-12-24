module

public import Mathlib.Data.Set.Basic

@[expose] public section

namespace Observations
variable {H Y Z A : Type}
def Feasible (E : H → Y → Prop) (D : H → A → Prop) : Prop :=
  ∃ f : Y → A, ∀ h y, E h y → D h (f y)
def Compatible (E : H → Y → Prop) (S : Set H) : Prop :=
  ∃ y, ∀ h ∈ S, E h y
theorem decision_criterion (E : H → Y → Prop) (D : H → A → Prop) :
    Feasible E D ↔ ∀ S : Set H, Compatible E S → ∃ a, ∀ h ∈ S, D h a := by
  constructor
  · rintro ⟨f, hf⟩ S ⟨y, hy⟩
    exact ⟨f y, fun h hh => hf h y (hy h hh)⟩
  · intro hc
    have hd : ∀ y, ∃ a, ∀ h, E h y → D h a := fun y =>
      hc {h | E h y} ⟨y, fun _ he => he⟩
    exact ⟨fun y => Classical.choose (hd y), fun h y => Classical.choose_spec (hd y) h⟩

theorem transfer (E : H → Y → Prop) (F : H → Z → Prop) (D : H → A → Prop)
    (h : ∀ S : Set H, Compatible F S → Compatible E S) (he : Feasible E D) :
    Feasible F D :=
  (decision_criterion F D).mpr fun S hs => (decision_criterion E D).mp he S (h S hs)

theorem converse (E : H → Y → Prop) (F : H → Z → Prop)
    (total : ∀ h, ∃ y, E h y)
    (allD : ∀ (A : Type) (D : H → A → Prop), (∀ h, ∃ a, D h a) →
       Feasible E D → Feasible F D) (S : Set H) (hf : Compatible F S) :
    Compatible E S := by
  -- The identity decoder solves the task whose admissible answers are E h.
  have h := allD Y E total ⟨id, fun _ _ he => he⟩
  exact (decision_criterion F E).mp h S hf
#print axioms decision_criterion
#print axioms transfer
#print axioms converse
end Observations
