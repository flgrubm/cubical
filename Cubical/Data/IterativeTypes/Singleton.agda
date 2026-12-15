-- This module provides singletons {x} in Vⁿ and the unit type {∅},
-- i.e. part of Proposition 35 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.Singleton where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Functions.Embedding
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.IterativeTypes.Base
open import Cubical.Data.IterativeTypes.Empty

private
  variable
    ℓ : Level
    n : ℕ

private opaque
  isOfHLevelFunConst : (x : V[ n ] {ℓ}) → isOfHLevelFun (suc n) {A = Unit* {ℓ}} (λ _ → x)
  isOfHLevelFunConst {n = n} x =
    isOfHLevel→isOfHLevelFun (suc n) (isContr→isOfHLevel (suc n) isContrUnit*) (isOfHLevelVⁿ n) _

singletonⁿ : V[ n ] {ℓ} → V[ n ] {ℓ}
singletonⁿ x = supⁿ ((Unit* , λ _ → x) , isOfHLevelFunConst x)

ElⁿsingletonⁿIsUnit* : (x : V[ n ] {ℓ}) → Elⁿ (singletonⁿ x) ≡ Unit*
ElⁿsingletonⁿIsUnit* x = refl

∈singletonⁿ-≃ : (z x : V[ n ] {ℓ}) → (z ∈ⁿ singletonⁿ x) ≃ (x ≡ z)
∈singletonⁿ-≃ z x = Σ-contractFst isContrUnit*

singletonⁿ≡singletonⁿ : (x y : V[ n ] {ℓ}) → (singletonⁿ x ≡ singletonⁿ y) ≃ (x ≡ y)
singletonⁿ≡singletonⁿ x y =
  ≡Vⁿ-≃-≡Equiv (singletonⁿ x) (singletonⁿ y)
  ∙ₑ Σ-contractFst (isOfHLevel≃ 0 isContrUnit* isContrUnit*)
  ∙ₑ invEquiv funExtEquiv
  ∙ₑ Π-contractDom isContrUnit*

opaque
  isEmbeddingSingletonⁿ : isEmbedding (singletonⁿ {n = n} {ℓ = ℓ})
  isEmbeddingSingletonⁿ = pathsEquiv→isEmbedding singletonⁿ≡singletonⁿ

singletonⁿ≢emptyⁿ : (x : V[ n ] {ℓ}) → ¬ singletonⁿ x ≡ emptyⁿ
singletonⁿ≢emptyⁿ x p = Unit*≢⊥* (cong Elⁿ p)

-- the unit type

unitⁿ : V[ n ] {ℓ}
unitⁿ = singletonⁿ emptyⁿ

ElⁿunitⁿIsUnit* : Elⁿ (unitⁿ {n = n} {ℓ}) ≡ Unit*
ElⁿunitⁿIsUnit* = refl
