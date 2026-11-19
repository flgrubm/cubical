-- This module provides the category 𝒱 of iterative sets and its full and faithful functor into
-- SET, i.e. Definition 35 and Lemma 36 of https://doi.org/10.1017/S0960129524000288

module Cubical.Categories.Instances.IterativeSets.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets

open import Cubical.Data.IterativeSets.Base

private
  variable
    ℓ : Level

open Category
open Functor

𝒱 : Category (ℓ-suc ℓ) ℓ
𝒱 {ℓ} .ob = V⁰ {ℓ}
𝒱 .Hom[_,_] x y = El⁰ x → El⁰ y
𝒱 .id a = a
𝒱 ._⋆_ f g a = g (f a)
𝒱 .⋆IdL _ = refl
𝒱 .⋆IdR _ = refl
𝒱 .⋆Assoc _ _ _ = refl
𝒱 .isSetHom {y = y} = isSet→ (isSetEl⁰ y)

El⁰F : Functor (𝒱 {ℓ}) (SET ℓ)
El⁰F .F-ob x = El⁰ x , isSetEl⁰ x
El⁰F .F-hom f = f
El⁰F .F-id = refl
El⁰F .F-seq _ _ = refl

isFullyFaithfulEl⁰F : isFullyFaithful (El⁰F {ℓ})
isFullyFaithfulEl⁰F _ _ = idIsEquiv _
