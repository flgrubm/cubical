-- This module provides the subset relation on iterative sets and the subsets sub⁰ x m of x,
-- i.e. the sets whose elements are the images of an embedding m into El⁰ x

module Cubical.Data.IterativeSets.Subset where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Embedding
open import Cubical.Data.Sigma
open import Cubical.Relation.Binary.Order.Poset.Base

open import Cubical.Data.IterativeSets.Base

private
  variable
    ℓ : Level
    x y z : V⁰ {ℓ}

infix 4 _⊆⁰_

_⊆⁰_ : V⁰ {ℓ} → V⁰ {ℓ} → Type (ℓ-suc ℓ)
x ⊆⁰ y = (z : V⁰) → z ∈⁰ x → z ∈⁰ y

isProp⊆⁰ : isProp (x ⊆⁰ y)
isProp⊆⁰ {y = y} = isPropΠ2 λ _ _ → isProp∈⁰ {x = y}

⊆⁰-refl : x ⊆⁰ x
⊆⁰-refl _ mem = mem

⊆⁰-trans : x ⊆⁰ y → y ⊆⁰ z → x ⊆⁰ z
⊆⁰-trans xy yz w mem = yz w (xy w mem)

⊆⁰-antisym : x ⊆⁰ y → y ⊆⁰ x → x ≡ y
⊆⁰-antisym xy yx = ≃V⁰-≃-≡V⁰ .fst (xy , yx)

isPoset⊆⁰ : IsPoset {A = V⁰ {ℓ}} _⊆⁰_
isPoset⊆⁰ = isposet isSetV⁰ (λ x y → isProp⊆⁰ {x = x} {y = y}) (λ x → ⊆⁰-refl {x = x})
  (λ x y z → ⊆⁰-trans {x = x} {y = y} {z = z}) (λ x y → ⊆⁰-antisym {x = x} {y = y})

V⁰Poset : ∀ ℓ → Poset (ℓ-suc ℓ) (ℓ-suc ℓ)
V⁰Poset ℓ = poset (V⁰ {ℓ}) _⊆⁰_ isPoset⊆⁰

-- the subset of x with the elements elements x (m a) for a : A
sub⁰ : (x : V⁰ {ℓ}) {A : Type ℓ} → A ↪ El⁰ x → V⁰ {ℓ}
sub⁰ {ℓ} x {A} m = fromEmb E
  where
    E : Embedding (V⁰ {ℓ}) ℓ
    E .fst = A
    E .snd = compEmbedding (Embedding-elements x) m

El⁰sub⁰IsA : {x : V⁰ {ℓ}} {A : Type ℓ} {m : A ↪ El⁰ x} → El⁰ (sub⁰ x m) ≡ A
El⁰sub⁰IsA = refl

module _ {x : V⁰ {ℓ}} {A : Type ℓ} (m : A ↪ El⁰ x) where

  ∈sub⁰-≃ : (z ∈⁰ sub⁰ x m) ≃ (Σ[ p ∈ z ∈⁰ x ] fiber (m .fst) (p .fst))
  ∈sub⁰-≃ {z = z} = propBiimpl→Equiv
    (isProp∈⁰ {x = sub⁰ x m} {z = z})
    (isPropΣ (isProp∈⁰ {x = x} {z = z}) (λ p → isEmbedding→hasPropFibers (m .snd) (p .fst)))
    (λ (a , q) → (m .fst a , q) , (a , refl))
    (λ ((b , q) , (a , r)) → a , cong (elements x) r ∙ q)

  sub⁰-⊆⁰ : sub⁰ x m ⊆⁰ x
  sub⁰-⊆⁰ z mem = ∈sub⁰-≃ .fst mem .fst

  elements-∈sub⁰ : (a : A) → elements x (m .fst a) ∈⁰ sub⁰ x m
  elements-∈sub⁰ a = a , refl
