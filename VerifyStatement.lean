import KTNormal
import RMFinish
import Reachability
open GapsVerification

#print GapsStatement
#print IsTrade
#print twiceVolume
#print gaps_theorem
#check gaps_theorem_conditional
#check gaps_from_classical_normal_form
#check gaps_reachability
#check gaps_reachability_constant_weight
#print axioms gaps_theorem
#print axioms gaps_theorem_conditional
#print axioms gaps_reachability
#print axioms gaps_reachability_constant_weight

-- Сверка с развёрнутой формулировкой без ссылок на определения проекта.
example : ∀ (n k : ℕ) (g : (Fin n → Bool) → ℤ),
    0 < k →
    (∀ (S : Finset (Fin n)) (a : Fin n → Bool), S.card < k →
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ i ∈ S, x i = a i), g x) = 0) →
    (∃ x, g x ≠ 0) →
    (∑ x : Fin n → Bool, |g x|) < 2 * (2 : ℤ)^k →
    ∃ j : ℕ, j < k ∧ (∑ x : Fin n → Bool, |g x|) = 2 * ((2 : ℤ)^k - (2 : ℤ)^j) :=
  GapsVerification.gaps_theorem

#print KasamiTokuraStatement
#print KTNormalFormStatement
#print ktA
#print ktB
#print ktQ
#check kasami_tokura
#check kasami_tokura_normal_form
#print gaps_via_kasami_tokura
#print gaps_via_normal_form
#print axioms kasami_tokura
#print axioms kasami_tokura_normal_form
#print axioms gaps_via_kasami_tokura
#print axioms gaps_via_normal_form
example : KasamiTokuraStatement := kasami_tokura
example : KTNormalFormStatement := kasami_tokura_normal_form
example : GapsStatement := gaps_via_kasami_tokura
example : GapsStatement := gaps_via_normal_form
