-- This module provides the code for the universe of ℓ-small iterative multisets in V∞, and
-- shows that V∞ is neither ℓ-small nor a set

module Cubical.Data.IterativeMultisets.Universes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Smallness
open import Cubical.Functions.Embedding
open import Cubical.Functions.Surjection
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥ using (isProp⊥)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.IterativeMultisets.Base
open import Cubical.Data.IterativeMultisets.Properties

private
  variable
    ℓ : Level

-- the code for the universe

universe-∞ : V∞ {ℓ-suc ℓ}
universe-∞ {ℓ} = sup-∞ (V∞ {ℓ}) (lift-V∞ (ℓ-suc ℓ))

index-universe-∞IsV∞ : index (universe-∞ {ℓ}) ≡ V∞ {ℓ}
index-universe-∞IsV∞ = refl

isProp∈universe-∞ : {z : V∞ {ℓ-suc ℓ}} → isProp (z ∈∞ universe-∞)
isProp∈universe-∞ {ℓ} {z} = isEmbedding→hasPropFibers (isEmbedding-lift-V∞ (ℓ-suc ℓ)) z

-- a multiset of all ℓ-small multisets would be an element of itself

¬Surjection-V∞ : {A : Type ℓ} (f : A → V∞ {ℓ}) → ¬ isSurjection f
¬Surjection-V∞ {A = A} f surj = PT.rec isProp⊥ ∈∞-irrefl (surj (sup-∞ A f))

¬isSmallV∞ : ¬ is[ ℓ ]Small (V∞ {ℓ})
¬isSmallV∞ (A , e) = ¬Surjection-V∞ (e .fst) (isEquiv→isSurjection (e .snd))

-- the multiset with two copies of the empty set has a non-trivial automorphism

¬isSetV∞ : ¬ isSet (V∞ {ℓ})
¬isSetV∞ {ℓ} isSetV∞ = true*≢false* (cong (λ s → s .fst .fst true*) id≡not)
  where
    x : V∞ {ℓ}
    x = sup-∞ Bool* (λ _ → emptySet-∞)

    id≡not : Path ((index x , elements x) ≡Equiv (index x , elements x))
                  (idEquiv Bool* , refl) (Lift≃Lift notEquiv , refl)
    id≡not = isOfHLevelRespectEquiv 1 ≡V∞-≃-≡Equiv (isSetV∞ x x) _ _
