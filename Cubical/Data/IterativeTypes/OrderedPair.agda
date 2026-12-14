-- This module provides Wiener's ordered pairs ⟨ x , y ⟩ = {{{x}, ∅}, {{y}}} in Vⁿ as an embedding,
-- i.e. Theorem 7 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.OrderedPair where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Functions.Embedding
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.IterativeTypes.Base
open import Cubical.Data.IterativeTypes.Empty
open import Cubical.Data.IterativeTypes.Singleton
open import Cubical.Data.IterativeTypes.UnorderedPair

private
  variable
    ℓ : Level
    n : ℕ

leftⁿ : V[ n ] {ℓ} → V[ n ] {ℓ}
leftⁿ x = pairⁿ (singletonⁿ x) emptyⁿ (singletonⁿ≢emptyⁿ x)

rightⁿ : V[ n ] {ℓ} → V[ n ] {ℓ}
rightⁿ y = singletonⁿ (singletonⁿ y)

leftⁿ≢rightⁿ : (x y : V[ n ] {ℓ}) → ¬ leftⁿ x ≡ rightⁿ y
leftⁿ≢rightⁿ x y p =
  singletonⁿ≢emptyⁿ y (subst (emptyⁿ ∈ⁿ_) p (lift false , refl) .snd)

-- opaque to speed up typechecking of the modules using it
opaque
  ⟨_,_⟩ⁿ : V[ n ] {ℓ} → V[ n ] {ℓ} → V[ n ] {ℓ}
  ⟨ x , y ⟩ⁿ = pairⁿ (leftⁿ x) (rightⁿ y) (leftⁿ≢rightⁿ x y)

leftⁿ≡leftⁿ : (x x' : V[ n ] {ℓ}) → (leftⁿ x ≡ leftⁿ x') ≃ (x ≡ x')
leftⁿ≡leftⁿ x x' =
  pairⁿ≡pairⁿ _ _ _ _ (singletonⁿ≢emptyⁿ x) (singletonⁿ≢emptyⁿ x')
    (singletonⁿ≢emptyⁿ x) (λ p → singletonⁿ≢emptyⁿ x' (sym p))
  ∙ₑ Σ-contractSnd (λ _ → isContrEmptyⁿ≡emptyⁿ)
  ∙ₑ singletonⁿ≡singletonⁿ x x'

rightⁿ≡rightⁿ : (y y' : V[ n ] {ℓ}) → (rightⁿ y ≡ rightⁿ y') ≃ (y ≡ y')
rightⁿ≡rightⁿ y y' =
  singletonⁿ≡singletonⁿ (singletonⁿ y) (singletonⁿ y') ∙ₑ singletonⁿ≡singletonⁿ y y'

opaque
  unfolding ⟨_,_⟩ⁿ

  ⟨⟩ⁿ≡⟨⟩ⁿ : (x y x' y' : V[ n ] {ℓ}) → (⟨ x , y ⟩ⁿ ≡ ⟨ x' , y' ⟩ⁿ) ≃ ((x ≡ x') × (y ≡ y'))
  ⟨⟩ⁿ≡⟨⟩ⁿ x y x' y' =
    pairⁿ≡pairⁿ _ _ _ _ (leftⁿ≢rightⁿ x y) (leftⁿ≢rightⁿ x' y')
      (leftⁿ≢rightⁿ x y') (λ p → leftⁿ≢rightⁿ x' y (sym p))
    ∙ₑ ≃-× (leftⁿ≡leftⁿ x x') (rightⁿ≡rightⁿ y y')

opaque
  isEmbedding⟨⟩ⁿ : isEmbedding (uncurry (⟨_,_⟩ⁿ {n = n} {ℓ = ℓ}))
  isEmbedding⟨⟩ⁿ = pathsEquiv→isEmbedding λ (x , y) (x' , y') → ⟨⟩ⁿ≡⟨⟩ⁿ x y x' y' ∙ₑ ΣPath≃PathΣ
