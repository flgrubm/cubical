-- This module provides that 𝒱 is cartesian closed and that El⁰F is a cartesian closed functor,
-- i.e. part of Theorem 37 of https://doi.org/10.1017/S0960129524000288

module Cubical.Categories.Instances.IterativeSets.CartesianClosed where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.FiniteLimits
open import Cubical.Categories.Instances.Sets.CartesianClosed
open import Cubical.Categories.Exponentials
open import Cubical.Categories.CartesianClosed
open import Cubical.Categories.CartesianClosed.Functor

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Pi

open import Cubical.Categories.Instances.IterativeSets.Base
open import Cubical.Categories.Instances.IterativeSets.Limits

private
  variable
    ℓ : Level

isExponentialSET→⁰ : (x y : V⁰ {ℓ})
                   → isExponential (SET ℓ) BinProductsSET {El⁰F ⟅ x ⟆} {El⁰F ⟅ y ⟆}
                       {El⁰F ⟅ x →⁰ y ⟆} λ (f , a) → f a
isExponentialSET→⁰ x y {z} = ExponentialsSET (El⁰F ⟅ x ⟆) (El⁰F ⟅ y ⟆) .Exponential.univProp {z}

open Exponential

Exponentials𝒱 : Exponentials (𝒱 {ℓ}) BinProducts𝒱
Exponentials𝒱 x y .expOb = x →⁰ y
Exponentials𝒱 x y .expEval (f , a) = f a
Exponentials𝒱 x y .univProp {z} = isExponentialSET→⁰ x y {El⁰F ⟅ z ⟆}

open CartesianClosed

CartesianClosed𝒱 : CartesianClosed (𝒱 {ℓ})
CartesianClosed𝒱 .terminal = Terminal𝒱
CartesianClosed𝒱 .binProducts = BinProducts𝒱
CartesianClosed𝒱 .exponentials = Exponentials𝒱

-- the comparison maps are identities
open isCartesianClosedFunctor

isCartesianClosedEl⁰F : isCartesianClosedFunctor CartesianClosed𝒱 CartesianClosedSET (El⁰F {ℓ})
isCartesianClosedEl⁰F .presTerminal = isTerminalSETunit⁰
isCartesianClosedEl⁰F .presBinProducts _ _ = isiso (λ c → c) refl refl
isCartesianClosedEl⁰F .presExponentials _ _ = isiso (λ φ → φ) refl refl
