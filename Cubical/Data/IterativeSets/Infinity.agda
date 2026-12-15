-- This module provides the axiom of infinity for iterative sets, i.e. ℕ⁰ contains ∅,
-- is closed under suc⁰ and is the least such set

module Cubical.Data.IterativeSets.Infinity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Nat

private
  variable
    ℓ : Level

empty⁰∈⁰ℕ⁰ : empty⁰ {ℓ} ∈⁰ ℕ⁰ {ℓ}
empty⁰∈⁰ℕ⁰ = lift zero , refl

suc⁰∈⁰ℕ⁰ : {x : V⁰ {ℓ}} → x ∈⁰ ℕ⁰ {ℓ} → suc⁰ x ∈⁰ ℕ⁰ {ℓ}
suc⁰∈⁰ℕ⁰ (lift n , p) = lift (suc n) , cong suc⁰ p

ℕ⁰-least : (y : V⁰ {ℓ}) → empty⁰ ∈⁰ y → ((z : V⁰ {ℓ}) → z ∈⁰ y → suc⁰ z ∈⁰ y)
         → (z : V⁰ {ℓ}) → z ∈⁰ ℕ⁰ {ℓ} → z ∈⁰ y
ℕ⁰-least y h₀ hₛ z (lift n , p) = subst (_∈⁰ y) p (go n)
  where
    go : (n : ℕ) → vonNeumannEncoding (lift n) ∈⁰ y
    go zero = h₀
    go (suc n) = hₛ _ (go n)
