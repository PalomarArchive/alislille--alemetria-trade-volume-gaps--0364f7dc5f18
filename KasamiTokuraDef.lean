module

public import ReedMuller

@[expose] public section

/-!
# Classical Kasami-Tokura Classification Statement (Stage A Interface)

This module states the classical Kasami-Tokura theorem for binary Reed-Muller
codes `RM (n - k) n` of weight `< 2^{k+1}`, in the form used in Section 4.1
of Blinkova (2026) (and Ghorbani-Kamali-Khosrovshahi-Krotov 2020, Lemma 13).

This is an explicit strengthened interface to the classical classification:
the type B period-subspace characterization and its dimension remain hypotheses.
Their derivation from a primary-source normal-form statement has not yet been
formalized. The coordinate projection is no longer a hypothesis; the main theorem
uses `affine_plane_exists_inj_proj` separately. This file is a definition, not a proof.
-/

namespace GapsVerification

def KasamiTokuraStatement : Prop :=
  ∀ (n k : ℕ) (W : Finset (Cube n)),
    0 < k → k ≤ n →
    InRM (n - k) n W → W.Nonempty → W.card < 2 ^ (k + 1) →
    -- Case 1: Minimal weight (affine k-plane)
    IsAffinePlane n k W ∨
    -- Case 2: Type A (symmetric difference of two affine k-planes)
    (∃ (A B : Finset (Cube n)) (μ : ℕ),
      2 ≤ μ ∧ μ ≤ k ∧ μ ≤ n - k ∧
      IsAffinePlane n k A ∧ IsAffinePlane n k B ∧
      (A ∩ B).Nonempty ∧ (A ∩ B).card = 2 ^ (k - μ) ∧
      W = symmDiff A B) ∨
    -- Case 3: Type B (quadratic form of rank 2ν in an affine (k+2)-plane)
    (2 ≤ n - k ∧ 4 ≤ k ∧
      ∃ (ν : ℕ) (P : Finset (Cube n))
        (H : Submodule (ZMod 2) (Fin n → ZMod 2)),
        3 ≤ ν ∧ 2 * ν ≤ k + 2 ∧
        IsAffinePlane n (k + 2) P ∧ W ⊆ P ∧
        W.card = 2 ^ (k + 1) - 2 ^ (k + 1 - ν) ∧
        Module.finrank (ZMod 2) H = k + 2 - 2 * ν ∧
        (∀ u : Cube n, (∀ x : Cube n, x ∈ W ↔ flip u x ∈ W) ↔ toZMod u ∈ H))

end GapsVerification
