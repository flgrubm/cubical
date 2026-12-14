-- This module provides the embedding of Vⁿ into Vⁿ one universe level up and V[ 0 ] ≃ V⁰,
-- i.e. the map in the proof of Proposition 33 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Sigma

open import Cubical.Data.IterativeMultisets.Base
  renaming (index to index-∞ ; elements to elements-∞)
open import Cubical.Data.IterativeMultisets.Properties using (isEmbedding-lift-V∞)
open import Cubical.Data.IterativeSets.Base
  using (V⁰ ; isIterativeSet ; isPropIsIterativeSet)
open import Cubical.Data.IterativeTypes.Base

private
  variable
    ℓ : Level
    n : ℕ

-- raising the universe level (the map in the proof of Proposition 33)

isIterativeLift : (ℓ' : Level) (n : ℕ) (x : V∞ {ℓ}) → isIterative n x
                → isIterative n (lift-V∞ ℓ' x)
isIterativeLift ℓ' n (sup-∞ A f) (hf , its) .fst =
  isOfHLevelFunComp (suc n) (isEmbedding→isOfHLevelFun n (isEmbedding-lift-V∞ ℓ'))
    (isOfHLevelFunComp (suc n) hf
      (isEmbedding→isOfHLevelFun n (isEquiv→isEmbedding (isoToIsEquiv (invIso LiftIso)))))
isIterativeLift ℓ' n (sup-∞ A f) (hf , its) .snd a =
  isIterativeLift ℓ' n (f (a .lower)) (its (a .lower))

lift-Vⁿ : (ℓ' : Level) → V[ n ] {ℓ} → V[ n ] {ℓ-max ℓ ℓ'}
lift-Vⁿ ℓ' x .fst = lift-V∞ ℓ' (x .fst)
lift-Vⁿ {n = n} ℓ' x .snd = isIterativeLift ℓ' n (x .fst) (x .snd)

isEmbedding-lift-Vⁿ : (ℓ' : Level) → isEmbedding (lift-Vⁿ {n = n} {ℓ = ℓ} ℓ')
isEmbedding-lift-Vⁿ {n = n} ℓ' =
  isEmbeddingSndΣProp (isPropIsIterative n) (lift-Vⁿ ℓ')
    (isEmbedding-∘ (isEmbedding-lift-V∞ ℓ') (Vⁿ↪V∞ {n = n} .snd))

-- V[ 0 ] is the type of iterative sets

isIterative0→isIterativeSet : (x : V∞ {ℓ}) → isIterative 0 x → isIterativeSet x
isIterative0→isIterativeSet (sup-∞ A f) (hf , its) =
  hasPropFibers→isEmbedding hf , λ a → isIterative0→isIterativeSet (f a) (its a)

isIterativeSet→isIterative0 : (x : V∞ {ℓ}) → isIterativeSet x → isIterative 0 x
isIterativeSet→isIterative0 (sup-∞ A f) (iE , its) =
  isEmbedding→hasPropFibers iE , λ a → isIterativeSet→isIterative0 (f a) (its a)

V[0]≃V⁰ : V[ 0 ] {ℓ} ≃ V⁰ {ℓ}
V[0]≃V⁰ = Σ-cong-equiv-snd λ x →
  propBiimpl→Equiv (isPropIsIterative 0 x) (isPropIsIterativeSet x)
    (isIterative0→isIterativeSet x) (isIterativeSet→isIterative0 x)
