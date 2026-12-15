-- This module provides propositions as iterative sets and the proposition ∥ x ∥⁰ that x is
-- inhabited, i.e. a proposition is encoded by {∅} if it holds and by ∅ otherwise

module Cubical.Data.IterativeSets.Proposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Functions.Embedding
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁ ; squash₁)

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Identity

private
  variable
    ℓ : Level

private
  opaque
    isEmbedding-const : (P : hProp ℓ) → isEmbedding (λ (_ : ⟨ P ⟩) → empty⁰ {ℓ})
    isEmbedding-const P = isEmbedding-isProp→isSet (P .snd) isSetV⁰ _

prop⁰ : hProp ℓ → V⁰ {ℓ}
prop⁰ {ℓ} P = fromEmb E
  where
    E : Embedding (V⁰ {ℓ}) ℓ
    E .fst = ⟨ P ⟩
    E .snd .fst _ = empty⁰
    E .snd .snd = isEmbedding-const P

El⁰prop⁰IsProp : {P : hProp ℓ} → El⁰ (prop⁰ P) ≡ ⟨ P ⟩
El⁰prop⁰IsProp = refl

opaque
  isEmbedding-prop⁰ : isEmbedding (prop⁰ {ℓ})
  isEmbedding-prop⁰ = injEmbedding isSetV⁰ (λ p → Σ≡Prop (λ _ → isPropIsProp) (cong El⁰ p))

∥_∥⁰ : V⁰ {ℓ} → V⁰ {ℓ}
∥ x ∥⁰ = prop⁰ (∥ El⁰ x ∥₁ , squash₁)

El⁰∥∥⁰Is∥El⁰∥₁ : {x : V⁰ {ℓ}} → El⁰ ∥ x ∥⁰ ≡ ∥ El⁰ x ∥₁
El⁰∥∥⁰Is∥El⁰∥₁ = refl

Id⁰≡prop⁰ : (x : V⁰ {ℓ}) (a b : El⁰ x) → Id⁰ x a b ≡ prop⁰ ((a ≡ b) , isSetEl⁰ x a b)
Id⁰≡prop⁰ x a b = cong fromEmb (ΣPathP (refl , Σ≡Prop (λ _ → isPropIsEmbedding) refl))
