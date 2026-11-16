-- This module shows that the iterative sets are a retract of the iterative multisets,
-- i.e. every multiset has an underlying set, which forgets the multiplicities hereditarily

module Cubical.Data.IterativeSets.Retract where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Functions.Surjection
open import Cubical.HITs.Replacement

open import Cubical.Data.IterativeMultisets.Base using (V∞ ; sup-∞ ; ≡V∞-≃-≡Equiv)
open import Cubical.Data.IterativeSets.Base

private
  variable
    ℓ : Level

toV⁰ : V∞ {ℓ} → V⁰ {ℓ}
toV⁰ (sup-∞ A α) = replacementV⁰ (λ a → toV⁰ (α a))

private
  replacementV⁰-elements : (x : V⁰ {ℓ}) → x ≡ replacementV⁰ (elements x)
  replacementV⁰-elements x@(sup-∞ A α , _) =
    invEq ≡V⁰-≃-≡V∞ (invEq ≡V∞-≃-≡Equiv (e , refl))
    where
      e : A ≃ Replacement V⁰UARel (elements x)
      e .fst = rep
      e .snd = isEquivEmbeddingOntoReplacement V⁰UARel (Embedding-elements x)

  toV⁰-isIterativeSet : (x : V∞ {ℓ}) (its : isIterativeSet x) → toV⁰ x ≡ (x , its)
  toV⁰-isIterativeSet (sup-∞ A α) its =
    cong replacementV⁰ (funExt (λ a → toV⁰-isIterativeSet (α a) (its .snd a)))
    ∙ sym (replacementV⁰-elements (sup-∞ A α , its))

toV⁰-fst : (x : V⁰ {ℓ}) → toV⁰ (x .fst) ≡ x
toV⁰-fst x = toV⁰-isIterativeSet (x .fst) (x .snd)

isSurjection-toV⁰ : isSurjection (toV⁰ {ℓ})
isSurjection-toV⁰ = section→isSurjection {g = fst} toV⁰-fst
