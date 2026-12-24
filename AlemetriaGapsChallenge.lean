module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-! # Alemetria Gaps and Kasami–Tokura: independent audit target

For `k ≥ 1` and strength `t = k - 1`, the classical simple-trade small-volume spectrum is
covered by Krotov (2018, DOI 10.1002/jcd.21592), and discussed by Ghorbani,
Kamali, Khosrovshahi and Krotov (2020, DOI 10.37236/8367). The necessity
statement here permits arbitrary integer multiplicities; attainment gives
simple witnesses of common block size. The possible volumes in the simple
case were already known. The classical Kasami–Tokura classification is
separated from the CP43 coordinate normal form, as specified below.
-/

namespace GapsVerification
open scoped BigOperators

/-- The n-dimensional binary cube. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- Vanishing integer projection sums on sets of fewer than k coordinates. -/
def IsTrade {n : ℕ} (k : ℕ) (g : Cube n → ℤ) : Prop :=
  ∀ (S : Finset (Fin n)) (a : Cube n), S.card < k →
    (∑ x ∈ Finset.univ.filter (fun x : Cube n => ∀ i ∈ S, x i = a i), g x) = 0

/-- The sum of absolute signed multiplicities, twice the trade volume. -/
def twiceVolume {n : ℕ} (g : Cube n → ℤ) : ℤ :=
  ∑ x : Cube n, |g x|

/-- The necessity part of the small-volume Gaps theorem. -/
def GapsStatement : Prop :=
  ∀ (n k : ℕ) (g : Cube n → ℤ),
    0 < k → IsTrade k g → (∃ x, g x ≠ 0) →
    twiceVolume g < 2 * (2 : ℤ)^k →
    ∃ j : ℕ, j < k ∧ twiceVolume g = 2 * ((2 : ℤ)^k - (2 : ℤ)^j)

/-- Translate a point of the binary cube by a bit vector. -/
def flip (u x : Cube n) : Cube n := fun i => Bool.xor (x i) (u i)

/-- Interpret a Boolean coordinate as an element of the binary field. -/
def boolToZMod (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Interpret the coordinates of a cube point in the binary field. -/
def toZMod {n : ℕ} (x : Cube n) : Fin n → ZMod 2 := fun i => boolToZMod (x i)

/-- Dimension of a linear subspace of the binary coordinate space. -/
noncomputable def submoduleFinrank (n : ℕ) (H : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) H

/-- Membership in a translate of a binary linear subspace of specified dimension. -/
def IsAffinePlane (n d : ℕ) (A : Finset (Cube n)) : Prop :=
  ∃ (x₀ : Cube n) (U : Submodule (ZMod 2) (Fin n → ZMod 2)),
    submoduleFinrank n U = d ∧
    ∀ x : Cube n, x ∈ A ↔ toZMod x - toZMod x₀ ∈ U

/-- Membership of a support in the stated binary Reed–Muller code, using the parity form of the degree condition. -/
def InRM (m n : ℕ) (W : Finset (Cube n)) : Prop :=
  ∀ I : Finset (Fin n), m < I.card →
    Even ((Finset.univ.filter (fun x : Cube n => (∀ j : Fin n, j ∉ I → x j = false) ∧ x ∈ W)).card)

/-- The low-weight classification interface used in the CP43 proof, including its type B period condition. -/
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
    -- Case 3: Type B (support in an affine (k+2)-plane, exact weight,
    -- and its full translation-period subspace of dimension k+2−2ν).
    -- The explicit quadratic representation is stated in kasami_tokura_normal_form.
    (2 ≤ n - k ∧ 4 ≤ k ∧
      ∃ (ν : ℕ) (P : Finset (Cube n))
        (H : Submodule (ZMod 2) (Fin n → ZMod 2)),
        3 ≤ ν ∧ 2 * ν ≤ k + 2 ∧
        IsAffinePlane n (k + 2) P ∧ W ⊆ P ∧
        W.card = 2 ^ (k + 1) - 2 ^ (k + 1 - ν) ∧
        submoduleFinrank n H = k + 2 - 2 * ν ∧
        (∀ u : Cube n, (∀ x : Cube n, x ∈ W ↔ flip u x ∈ W) ↔ toZMod u ∈ H))

/-- The binary field. -/
abbrev KBit := ZMod 2

/-- A finite-dimensional coordinate space over the binary field. -/
abbrev KVec (d : ℕ) := Fin d → KBit

/-- Two d-coordinate factors and an r-coordinate factor over the binary field. -/
abbrev KPair (d r : ℕ) := (KVec d × KVec d) × KVec r

/-- The quadratic expression used in the coordinate normal-form statement. -/
def ktQ {d r : ℕ} (p : KPair d r) : KBit := ∑ i, p.1.1 i * p.1.2 i

/-- Membership in the image of the supplied affine parametrization. -/
def ktImage {E : Type} [AddCommGroup E] [Module KBit E] {n : ℕ}
    (b : KVec n) (L : E →ₗ[KBit] KVec n) (x : Cube n) : Prop :=
  ∃ p, toZMod x = b + L p

/-- The type A support in the coordinate normal-form statement. -/
def ktA {n d r : ℕ} (b : KVec n) (L : KPair d r →ₗ[KBit] KVec n)
    (W : Finset (Cube n)) : Prop :=
  ∀ x, x ∈ W ↔ ∃ p, toZMod x = b + L p ∧
    ((p.1.1 = 0 ∧ p.1.2 ≠ 0) ∨ (p.1.2 = 0 ∧ p.1.1 ≠ 0))

/-- The type B support in the coordinate normal-form statement. -/
def ktB {n d r : ℕ} (b : KVec n) (L : KPair d r →ₗ[KBit] KVec n)
    (W : Finset (Cube n)) : Prop :=
  ∀ x, x ∈ W ↔ ∃ p, toZMod x = b + L p ∧ ktQ p = 1

/-- The coordinate normal-form statement as formalized in CP43. -/
def KTNormalFormStatement : Prop :=
  ∀ (n k : ℕ) (W : Finset (Cube n)),
    0 < k → k ≤ n → InRM (n-k) n W → W.Nonempty → W.card < 2^(k+1) →
    (∃ (b : KVec n) (L : KVec k →ₗ[KBit] KVec n),
      Function.Injective L ∧ ∀ x, x ∈ W ↔ ktImage b L x) ∨
    (∃ (d : ℕ) (b : KVec n) (L : KPair d (k-d) →ₗ[KBit] KVec n),
      2 ≤ d ∧ d ≤ k ∧ d ≤ n-k ∧ Function.Injective L ∧ ktA b L W) ∨
    (∃ (d : ℕ) (b : KVec n) (L : KPair d (k+2-2*d) →ₗ[KBit] KVec n),
      2 ≤ n-k ∧ 3 ≤ d ∧ 2*d ≤ k+2 ∧ Function.Injective L ∧ ktB b L W)

/-- Necessity for the small-volume spectrum. -/
theorem gaps_theorem : GapsStatement := by sorry

/-- Each listed volume is attained with equal-size blocks. -/
theorem gaps_reachability_constant_weight (k j : ℕ) (hk : 0 < k) (hj : j < k) :
    ∃ (n : ℕ) (w : ℕ) (G : Cube n → ℤ),
      IsTrade k G ∧ (∃ x, G x ≠ 0) ∧
      (∀ x, G x = 0 ∨ G x = 1 ∨ G x = -1) ∧
      (∀ x, G x ≠ 0 → (Finset.univ.filter (fun i : Fin n => x i = true)).card = w) ∧
      twiceVolume G = 2 * ((2 : ℤ) ^ k - (2 : ℤ) ^ j) := by sorry

/-- The classification interface in the CP43 development. -/
theorem kasami_tokura : KasamiTokuraStatement := by sorry

/-- The coordinate normal form in the CP43 development. -/
theorem kasami_tokura_normal_form : KTNormalFormStatement := by sorry

/-- An alternative proof of the same Gaps necessity statement. -/
theorem gaps_via_kasami_tokura : GapsStatement := by sorry

/-- A second route to the same Gaps necessity statement. -/
theorem gaps_via_normal_form : GapsStatement := by sorry

end GapsVerification
