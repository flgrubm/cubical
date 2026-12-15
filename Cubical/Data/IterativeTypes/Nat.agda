-- This module provides the natural numbers in Vⁿ via Zermelo's encoding 0 = ∅, suc k = {k},
-- i.e. part of Proposition 35 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.Nat where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding
open import Cubical.Data.Nat
open import Cubical.Data.Empty as ⊥

open import Cubical.Data.IterativeTypes.Base
open import Cubical.Data.IterativeTypes.Empty
open import Cubical.Data.IterativeTypes.Singleton

private
  variable
    ℓ : Level
    n : ℕ

zermeloⁿ : ℕ → V[ n ] {ℓ}
zermeloⁿ zero = emptyⁿ
zermeloⁿ (suc k) = singletonⁿ (zermeloⁿ k)

zermeloⁿ≡zermeloⁿ : (k m : ℕ) → (zermeloⁿ {n = n} {ℓ = ℓ} k ≡ zermeloⁿ m) ≃ (k ≡ m)
zermeloⁿ≡zermeloⁿ zero zero = isContr→Equiv isContrEmptyⁿ≡emptyⁿ (refl , isSetℕ 0 0 refl)
zermeloⁿ≡zermeloⁿ zero (suc m) =
  ⊥.uninhabEquiv (λ p → singletonⁿ≢emptyⁿ (zermeloⁿ m) (sym p)) znots
zermeloⁿ≡zermeloⁿ (suc k) zero = ⊥.uninhabEquiv (singletonⁿ≢emptyⁿ (zermeloⁿ k)) snotz
zermeloⁿ≡zermeloⁿ (suc k) (suc m) =
  singletonⁿ≡singletonⁿ (zermeloⁿ k) (zermeloⁿ m)
  ∙ₑ zermeloⁿ≡zermeloⁿ k m
  ∙ₑ propBiimpl→Equiv (isSetℕ k m) (isSetℕ (suc k) (suc m)) (cong suc) injSuc

opaque
  isEmbeddingZermeloⁿ : isEmbedding (zermeloⁿ {n = n} {ℓ = ℓ})
  isEmbeddingZermeloⁿ = pathsEquiv→isEmbedding zermeloⁿ≡zermeloⁿ

private opaque
  isOfHLevelFunNatElements : isOfHLevelFun (suc n) {A = ℕ* {ℓ}} (zermeloⁿ {n = n} {ℓ = ℓ} ∘ lower)
  isOfHLevelFunNatElements {n = n} =
    isEmbedding→isOfHLevelFun n
      (isEmbedding-∘ isEmbeddingZermeloⁿ (isEquiv→isEmbedding (isoToIsEquiv (invIso LiftIso))))

ℕⁿ : V[ n ] {ℓ}
ℕⁿ = supⁿ ((ℕ* , zermeloⁿ ∘ lower) , isOfHLevelFunNatElements)

ElⁿℕⁿIsℕ* : Elⁿ (ℕⁿ {n = n} {ℓ}) ≡ ℕ*
ElⁿℕⁿIsℕ* = refl
