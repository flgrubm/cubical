-- This module provides the code for the universe of ℓ-small iterative n-types in Vⁿ one universe
-- level up, i.e. Proposition 33 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.Universes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Functions.Embedding
open import Cubical.Data.Nat using (ℕ ; suc)

open import Cubical.Data.IterativeTypes.Base
open import Cubical.Data.IterativeTypes.Properties

private
  variable
    ℓ : Level
    n : ℕ

private opaque
  isOfHLevelFunLift-Vⁿ : isOfHLevelFun (suc n) (lift-Vⁿ {n = n} {ℓ = ℓ} (ℓ-suc ℓ))
  isOfHLevelFunLift-Vⁿ {n = n} = isEmbedding→isOfHLevelFun n (isEmbedding-lift-Vⁿ _)

universeⁿ : V[ n ] {ℓ-suc ℓ}
universeⁿ {n = n} {ℓ = ℓ} = supⁿ ((V[ n ] {ℓ} , lift-Vⁿ (ℓ-suc ℓ)) , isOfHLevelFunLift-Vⁿ)

ElⁿuniverseⁿIsVⁿ : Elⁿ (universeⁿ {n = n} {ℓ = ℓ}) ≡ V[ n ] {ℓ}
ElⁿuniverseⁿIsVⁿ = refl

∈universeⁿ-≃ : {z : V[ n ] {ℓ-suc ℓ}}
             → (z ∈ⁿ universeⁿ) ≃ fiber (lift-Vⁿ {n = n} {ℓ = ℓ} (ℓ-suc ℓ)) z
∈universeⁿ-≃ = idEquiv _
