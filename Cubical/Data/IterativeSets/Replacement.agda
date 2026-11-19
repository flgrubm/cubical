-- This module provides the membership characterisation of replacement of iterative sets,
-- i.e. z ∈⁰ replacementV⁰ f is equivalent to z being in the image of f

module Cubical.Data.IterativeSets.Replacement where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Replacement

open import Cubical.Data.IterativeSets.Base

private
  variable
    ℓ : Level

∈replacementV⁰-≃ : {A : Type ℓ} (f : A → V⁰ {ℓ}) (z : V⁰ {ℓ})
                 → (z ∈⁰ replacementV⁰ f) ≃ ∥ fiber f z ∥₁
∈replacementV⁰-≃ f z = propBiimpl→Equiv (isProp∈⁰ {x = replacementV⁰ f} {z = z}) squash₁ fwd bwd
  where
    fwd : z ∈⁰ replacementV⁰ f → ∥ fiber f z ∥₁
    fwd (r , p) = PT.map (λ (a , q) → a , cong (unrep V⁰UARel f) q ∙ p)
                         (isSurjectiveRep V⁰UARel f r)

    bwd : ∥ fiber f z ∥₁ → z ∈⁰ replacementV⁰ f
    bwd = PT.rec (isProp∈⁰ {x = replacementV⁰ f} {z = z}) (λ (a , p) → rep a , p)
