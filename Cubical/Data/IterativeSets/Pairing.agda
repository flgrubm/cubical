-- This module provides unordered pairs {x , y} of arbitrary iterative sets, obtained by
-- replacement over Bool*, i.e. without the hypothesis x ≢ y of unorderedPair⁰

module Cubical.Data.IterativeSets.Pairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool
open import Cubical.Data.Sum
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.PropositionalTruncation as PT

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Replacement
open import Cubical.Data.IterativeSets.UnorderedPair.Base

private
  variable
    ℓ : Level
    x y z : V⁰ {ℓ}

pairElements : (x y : V⁰ {ℓ}) → Bool* {ℓ} → V⁰ {ℓ}
pairElements x y (lift false) = x
pairElements x y (lift true) = y

private
  fiberPairElements-≃ : fiber (pairElements x y) z ≃ ((x ≡ z) ⊎ (y ≡ z))
  fiberPairElements-≃ {x = x} {y = y} {z = z} = isoToEquiv isom
    where
      isom : Iso (fiber (pairElements x y) z) ((x ≡ z) ⊎ (y ≡ z))
      isom .Iso.fun (lift false , p) = inl p
      isom .Iso.fun (lift true , p) = inr p
      isom .Iso.inv (inl p) = lift false , p
      isom .Iso.inv (inr p) = lift true , p
      isom .Iso.sec (inl _) = refl
      isom .Iso.sec (inr _) = refl
      isom .Iso.ret (lift false , _) = refl
      isom .Iso.ret (lift true , _) = refl

⁅_,_⁆⁰ : V⁰ {ℓ} → V⁰ {ℓ} → V⁰ {ℓ}
⁅ x , y ⁆⁰ = replacementV⁰ (pairElements x y)

∈⁅⁆⁰-≃ : {x y z : V⁰ {ℓ}} → (z ∈⁰ ⁅ x , y ⁆⁰) ≃ ∥ (x ≡ z) ⊎ (y ≡ z) ∥₁
∈⁅⁆⁰-≃ {x = x} {y = y} {z = z} =
  (z ∈⁰ ⁅ x , y ⁆⁰)
    ≃⟨ ∈replacementV⁰-≃ (pairElements x y) z ⟩
  ∥ fiber (pairElements x y) z ∥₁
    ≃⟨ propTrunc≃ fiberPairElements-≃ ⟩
  ∥ (x ≡ z) ⊎ (y ≡ z) ∥₁ ■

-- for distinct x and y this is the pair of unorderedPair⁰
⁅⁆⁰≡unorderedPair⁰ : {x y : V⁰ {ℓ}} (x≢y : ¬ (x ≡ y)) → ⁅ x , y ⁆⁰ ≡ unorderedPair⁰ x y x≢y
⁅⁆⁰≡unorderedPair⁰ {x = x} {y = y} x≢y = invEq ≡V⁰-≃-≃V⁰' λ z →
  (z ∈⁰ ⁅ x , y ⁆⁰)
    ≃⟨ ∈⁅⁆⁰-≃ ⟩
  ∥ (x ≡ z) ⊎ (y ≡ z) ∥₁
    ≃⟨ propTruncIdempotent≃ (isProp⊎ (isSetV⁰ x z) (isSetV⁰ y z)
                                      (λ p q → x≢y (p ∙ sym q))) ⟩
  (x ≡ z) ⊎ (y ≡ z)
    ≃⟨ invEquiv (unorderedPair⁰-is-unordered-pair {x≢y = x≢y}) ⟩
  (z ∈⁰ unorderedPair⁰ x y x≢y) ■
