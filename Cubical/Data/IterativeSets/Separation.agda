-- This module provides restricted separation and images of maps for iterative sets,
-- i.e. the subsets of x of elements satisfying a family of propositions or lying in an image

module Cubical.Data.IterativeSets.Separation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Embedding
open import Cubical.Functions.Image
open import Cubical.Functions.Logic using (⇔toPath)
open import Cubical.Data.Sigma

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Subset

private
  variable
    ℓ : Level

module _ (x : V⁰ {ℓ}) (P : El⁰ x → hProp ℓ) where

  private
    m : (Σ[ a ∈ El⁰ x ] ⟨ P a ⟩) ↪ El⁰ x
    m = EmbeddingΣProp (λ a → P a .snd)

  sep⁰ : V⁰ {ℓ}
  sep⁰ = sub⁰ x m

  El⁰sep⁰IsΣ : El⁰ sep⁰ ≡ (Σ[ a ∈ El⁰ x ] ⟨ P a ⟩)
  El⁰sep⁰IsΣ = refl

  ∈sep⁰-≃ : {z : V⁰ {ℓ}} → (z ∈⁰ sep⁰) ≃ (Σ[ p ∈ z ∈⁰ x ] ⟨ P (p .fst) ⟩)
  ∈sep⁰-≃ {z} = compEquiv (∈sub⁰-≃ {x = x} m)
    (Σ-cong-equiv-snd λ p → invEquiv (fiberProjEquiv (El⁰ x) (λ a → ⟨ P a ⟩) (p .fst)))

  sep⁰-⊆⁰ : sep⁰ ⊆⁰ x
  sep⁰-⊆⁰ = sub⁰-⊆⁰ {x = x} m

  ∈sep⁰-elements-≃ : (a : El⁰ x) → (elements x a ∈⁰ sep⁰) ≃ ⟨ P a ⟩
  ∈sep⁰-elements-≃ a = propBiimpl→Equiv (isProp∈⁰ {x = sep⁰}) (P a .snd)
    (λ ((b , h) , q) → subst (λ c → ⟨ P c ⟩) (isEmbedding→Inj (isEmbedding-elements x) b a q) h)
    (λ h → (a , h) , refl)

opaque
  isEmbedding-sep⁰ : (x : V⁰ {ℓ}) → isEmbedding (sep⁰ x)
  isEmbedding-sep⁰ x = injEmbedding isSetV⁰ inj
    where
      inj : {P Q : El⁰ x → hProp _} → sep⁰ x P ≡ sep⁰ x Q → P ≡ Q
      inj {P} {Q} p = funExt λ a → ⇔toPath {P = P a} {Q = Q a}
        (λ h → ∈sep⁰-elements-≃ x Q a .fst
          (≡V⁰-≃-≃V⁰ .fst p .fst _ (invEq (∈sep⁰-elements-≃ x P a) h)))
        (λ h → ∈sep⁰-elements-≃ x P a .fst
          (≡V⁰-≃-≃V⁰ .fst p .snd _ (invEq (∈sep⁰-elements-≃ x Q a) h)))

-- the image of a map into x
image⁰ : (x : V⁰ {ℓ}) {A : Type ℓ} → (A → El⁰ x) → V⁰ {ℓ}
image⁰ x f = sub⁰ x (imageInclusion f)

El⁰image⁰IsImage : {x : V⁰ {ℓ}} {A : Type ℓ} {f : A → El⁰ x} → El⁰ (image⁰ x f) ≡ Image f
El⁰image⁰IsImage = refl

∈image⁰-≃ : (x : V⁰ {ℓ}) {A : Type ℓ} (f : A → El⁰ x) {z : V⁰ {ℓ}}
          → (z ∈⁰ image⁰ x f) ≃ (Σ[ p ∈ z ∈⁰ x ] isInImage f (p .fst))
∈image⁰-≃ x f = ∈sep⁰-≃ x (λ b → isInImage f b , isPropIsInImage f b)
