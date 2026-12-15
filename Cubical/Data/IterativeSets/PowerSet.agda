-- This module provides the set Ω⁰ of propositions and power sets of iterative sets,
-- i.e. the elements of ℘⁰ x are the subsets of x, raised by one universe level

module Cubical.Data.IterativeSets.PowerSet where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure using (⟨_⟩)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Smallness
open import Cubical.Foundations.Powerset using (ℙ)
open import Cubical.Functions.Embedding
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Universes
open import Cubical.Data.IterativeSets.Subset
open import Cubical.Data.IterativeSets.Separation
open import Cubical.Data.IterativeSets.Proposition

private
  variable
    ℓ : Level

-- the set of propositions

private
  opaque
    isEmbedding-lift-prop⁰ : isEmbedding (λ (P : hProp ℓ) → lift-V⁰ (ℓ-suc ℓ) (prop⁰ P))
    isEmbedding-lift-prop⁰ = isEmbedding-∘ (isEmbedding-lift-V⁰ _) isEmbedding-prop⁰

Ω⁰ : V⁰ {ℓ-suc ℓ}
Ω⁰ {ℓ} = fromEmb (hProp ℓ , (λ P → lift-V⁰ (ℓ-suc ℓ) (prop⁰ P)) , isEmbedding-lift-prop⁰)

El⁰Ω⁰IsHProp : El⁰ (Ω⁰ {ℓ}) ≡ hProp ℓ
El⁰Ω⁰IsHProp = refl

∈Ω⁰-≃ : {z : V⁰ {ℓ-suc ℓ}} → (z ∈⁰ Ω⁰ {ℓ}) ≃ (Σ[ P ∈ hProp ℓ ] lift-V⁰ (ℓ-suc ℓ) (prop⁰ P) ≡ z)
∈Ω⁰-≃ = idEquiv _

-- the power set

private
  opaque
    isEmbedding-lift-sep⁰ : (x : V⁰ {ℓ})
                          → isEmbedding (λ (P : El⁰ x → hProp ℓ) → lift-V⁰ (ℓ-suc ℓ) (sep⁰ x P))
    isEmbedding-lift-sep⁰ x = isEmbedding-∘ (isEmbedding-lift-V⁰ _) (isEmbedding-sep⁰ x)

℘⁰ : V⁰ {ℓ} → V⁰ {ℓ-suc ℓ}
℘⁰ {ℓ} x = fromEmb (ℙ (El⁰ x) , (λ P → lift-V⁰ (ℓ-suc ℓ) (sep⁰ x P)) , isEmbedding-lift-sep⁰ x)

El⁰℘⁰Isℙ : {x : V⁰ {ℓ}} → El⁰ (℘⁰ x) ≡ ℙ (El⁰ x)
El⁰℘⁰Isℙ = refl

-- every subset of x is separated by a small proposition
module _ (x : V⁰ {ℓ}) where

  private
    isSmall∈⁰ : (w y : V⁰ {ℓ}) → is[ ℓ ]Small (w ∈⁰ y)
    isSmall∈⁰ w y = isSmallΣ (isSmallEl⁰ y) (λ b → isLocallySmallV (elements y b) w)

    mem⁰ : V⁰ {ℓ} → El⁰ x → hProp ℓ
    mem⁰ y a .fst = isSmall∈⁰ (elements x a) y .fst
    mem⁰ y a .snd = isOfHLevelRespectEquiv 1 (invEquiv (isSmall∈⁰ (elements x a) y .snd))
                      (isProp∈⁰ {x = y})

    mem⁰-≃ : (y : V⁰ {ℓ}) (a : El⁰ x) → ⟨ mem⁰ y a ⟩ ≃ (elements x a ∈⁰ y)
    mem⁰-≃ y a = isSmall∈⁰ (elements x a) y .snd

    sep⁰-mem⁰ : (y : V⁰ {ℓ}) → y ⊆⁰ x → sep⁰ x (mem⁰ y) ≡ y
    sep⁰-mem⁰ y y⊆x = ⊆⁰-antisym sep⊆y y⊆sep
      where
        sep⊆y : sep⁰ x (mem⁰ y) ⊆⁰ y
        sep⊆y z ((a , h) , q) = subst (λ w → w ∈⁰ y) q (mem⁰-≃ y a .fst h)

        y⊆sep : y ⊆⁰ sep⁰ x (mem⁰ y)
        y⊆sep z zy = go z zy (y⊆x z zy)
          where
            go : (z : V⁰ {ℓ}) → z ∈⁰ y → z ∈⁰ x → z ∈⁰ sep⁰ x (mem⁰ y)
            go z zy (a , q) = (a , invEq (mem⁰-≃ y a) (subst (λ w → w ∈⁰ y) (sym q) zy)) , q

  ∈℘⁰-≃ : {z : V⁰ {ℓ-suc ℓ}}
        → (z ∈⁰ ℘⁰ x) ≃ (Σ (fiber (lift-V⁰ {ℓ} (ℓ-suc ℓ)) z) λ (y , _) → y ⊆⁰ x)
  ∈℘⁰-≃ {z} = propBiimpl→Equiv (isProp∈⁰ {x = ℘⁰ x})
    (isPropΣ (isEmbedding→hasPropFibers (isEmbedding-lift-V⁰ _) z)
             (λ (y , _) → isProp⊆⁰ {x = y} {y = x}))
    (λ (P , q) → (sep⁰ x P , q) , sep⁰-⊆⁰ x P)
    (λ ((y , q) , y⊆x) → mem⁰ y , cong (lift-V⁰ (ℓ-suc ℓ)) (sep⁰-mem⁰ y y⊆x) ∙ q)

  -- the elements of ℘⁰ x are the raised subsets of x
  lift∈℘⁰-≃ : (y : V⁰ {ℓ}) → (lift-V⁰ (ℓ-suc ℓ) y ∈⁰ ℘⁰ x) ≃ (y ⊆⁰ x)
  lift∈℘⁰-≃ y = compEquiv ∈℘⁰-≃ (Σ-contractFst
    (inhProp→isContr (y , refl) (isEmbedding→hasPropFibers (isEmbedding-lift-V⁰ _) _)))

-- propositions are the subsets of the unit set

sep⁰-unit⁰ : (Q : El⁰ (unit⁰ {ℓ}) → hProp ℓ) → sep⁰ unit⁰ Q ≡ prop⁰ (Q tt*)
sep⁰-unit⁰ Q = ⊆⁰-antisym (λ z ((_ , h) , q) → h , q) (λ z (h , q) → (tt* , h) , q)

Ω⁰≡℘⁰unit⁰ : Ω⁰ {ℓ} ≡ ℘⁰ unit⁰
Ω⁰≡℘⁰unit⁰ {ℓ} = ⊆⁰-antisym
  (λ z (P , q) → (λ _ → P) , cong (lift-V⁰ (ℓ-suc ℓ)) (sep⁰-unit⁰ (λ _ → P)) ∙ q)
  (λ z (Q , q) → Q tt* , cong (lift-V⁰ (ℓ-suc ℓ)) (sym (sep⁰-unit⁰ Q)) ∙ q)
