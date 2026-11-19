-- This module provides that the category 𝒱 of iterative sets is not univalent and its Rezk
-- completion, i.e. Sections 4 and 6.4 of https://doi.org/10.1017/S0960129524000288

module Cubical.Categories.Instances.IterativeSets.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Isomorphism using (F-Iso)
open import Cubical.Categories.Equivalence.WeakEquivalence
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.EssentialImage
open import Cubical.Categories.RezkCompletion.Base

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Properties

open import Cubical.Categories.Instances.IterativeSets.Base

private
  variable
    ℓ : Level

-- isomorphisms in 𝒱 are equivalences of the underlying types
CatIso𝒱≃Equiv : (x y : V⁰ {ℓ}) → CatIso 𝒱 x y ≃ (El⁰ x ≃ El⁰ y)
CatIso𝒱≃Equiv x y =
  compEquiv
    (F-Iso {F = El⁰F} {x = x} {y = y} ,
     isFullyFaithful→isEquivF-Iso {F = El⁰F} isFullyFaithfulEl⁰F x y)
    (isoToEquiv (compIso (invIso Iso-Iso-CatIso) (isSet→Iso-Iso-≃ (isSetEl⁰ x) (isSetEl⁰ y))))

¬isUnivalent𝒱 : ¬ isUnivalent (𝒱 {ℓ})
¬isUnivalent𝒱 univ = ¬univalentV⁰ λ x y →
  compEquiv (isUnivalent.univEquiv univ x y) (CatIso𝒱≃Equiv x y)

-- the Rezk completion of 𝒱 is its essential image in SET
Rezk𝒱 : Category (ℓ-suc ℓ) ℓ
Rezk𝒱 {ℓ} = EssentialImage (El⁰F {ℓ})

ToRezk𝒱 : Functor (𝒱 {ℓ}) Rezk𝒱
ToRezk𝒱 = ToEssentialImage El⁰F

isWeakEquivalenceToRezk𝒱 : isWeakEquivalence (ToRezk𝒱 {ℓ})
isWeakEquivalenceToRezk𝒱 .isWeakEquivalence.fullfaith =
  isFullyFaithfulToEssentialImage El⁰F isFullyFaithfulEl⁰F
isWeakEquivalenceToRezk𝒱 .isWeakEquivalence.esssurj =
  isEssentiallySurjToEssentialImage El⁰F

isRezkCompletionToRezk𝒱 : isRezkCompletion (ToRezk𝒱 {ℓ})
isRezkCompletionToRezk𝒱 = makeIsRezkCompletion
  (isUnivalentEssentialImage El⁰F isUnivalentSET) isWeakEquivalenceToRezk𝒱
