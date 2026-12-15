-- This module provides the empty iterative type, the code of ⊥* in Vⁿ,
-- i.e. part of Proposition 35 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.Empty where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Empty as ⊥
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.IterativeTypes.Base

private
  variable
    ℓ : Level
    n : ℕ

private opaque
  isOfHLevelFunElementsEmpty : isOfHLevelFun (suc n) {A = ⊥* {ℓ}} (⊥.rec* {A = V[ n ] {ℓ}})
  isOfHLevelFunElementsEmpty {n = n} =
    isOfHLevel→isOfHLevelFun (suc n) (isProp→isOfHLevelSuc n isProp⊥*) (isOfHLevelVⁿ n) ⊥.rec*

emptyⁿ : V[ n ] {ℓ}
emptyⁿ = supⁿ ((⊥* , ⊥.rec*) , isOfHLevelFunElementsEmpty)

ElⁿemptyⁿIs⊥* : Elⁿ (emptyⁿ {n = n} {ℓ}) ≡ ⊥*
ElⁿemptyⁿIs⊥* = refl

∉emptyⁿ : (z : V[ n ] {ℓ}) → ¬ z ∈ⁿ emptyⁿ
∉emptyⁿ z (a , _) = ⊥.rec* a

isContrEmptyⁿ≡emptyⁿ : isContr (emptyⁿ {n = n} {ℓ} ≡ emptyⁿ)
isContrEmptyⁿ≡emptyⁿ = refl , isOfHLevelRespectEquiv 1 (invEquiv (≡Vⁿ-≃-≃Vⁿ _ _))
  (isPropΠ λ z → isOfHLevel≃ 1 (λ w → ⊥.rec (∉emptyⁿ z w)) (λ w → ⊥.rec (∉emptyⁿ z w))) refl
