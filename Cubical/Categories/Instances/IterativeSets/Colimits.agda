-- This module provides the initial object and binary coproducts of 𝒱, preserved by El⁰F,
-- i.e. part of Theorem 37 of https://doi.org/10.1017/S0960129524000288

module Cubical.Categories.Instances.IterativeSets.Colimits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as ⊎
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Empty.Properties using (isContrΠ⊥*)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Initial
open import Cubical.Categories.Limits.BinCoproduct

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Sum

open import Cubical.Categories.Instances.IterativeSets.Base

private
  variable
    ℓ : Level

open Category

-- Each universal property is first shown in SET, for the image of the object under El⁰F, which
-- is the statement that El⁰F preserves it. As El⁰F is the identity on maps, the universal
-- property in 𝒱 is then the special case of objects in the image of El⁰F.

-- initial object
isInitialSETempty⁰ : isInitial (SET ℓ) (El⁰F ⟅ empty⁰ ⟆)
isInitialSETempty⁰ _ = isContrΠ⊥*

Initial𝒱 : Initial (𝒱 {ℓ})
Initial𝒱 = empty⁰ , λ z → isInitialSETempty⁰ (El⁰F ⟅ z ⟆)

preservesInitialEl⁰F : preservesInitial (El⁰F {ℓ})
preservesInitialEl⁰F x initX _ =
  (λ a → ⊥.rec* (toEmpty a)) , λ _ → funExt λ a → ⊥.rec* (toEmpty a)
  where
    toEmpty : El⁰ x → El⁰ empty⁰
    toEmpty = initX empty⁰ .fst

-- binary coproducts
module _ (x y : V⁰ {ℓ}) where
  isBinCoproductSET+⁰ : isBinCoproduct (SET ℓ) {El⁰F ⟅ x ⟆} {El⁰F ⟅ y ⟆} {El⁰F ⟅ x +⁰ y ⟆} inl inr
  isBinCoproductSET+⁰ {z} f₁ f₂ =
    (⊎.rec f₁ f₂ , refl , refl) ,
    λ (u , p , q) → Σ≡Prop
      (λ _ → isProp× (isSet→ (z .snd) _ _) (isSet→ (z .snd) _ _))
      (funExt (⊎.elim (λ a → sym (funExt⁻ p a)) (λ b → sym (funExt⁻ q b))))

open BinCoproduct

BinCoproducts𝒱 : BinCoproducts (𝒱 {ℓ})
BinCoproducts𝒱 x y .binCoprodOb = x +⁰ y
BinCoproducts𝒱 x y .binCoprodInj₁ = inl
BinCoproducts𝒱 x y .binCoprodInj₂ = inr
BinCoproducts𝒱 x y .univProp {z} = isBinCoproductSET+⁰ x y {El⁰F ⟅ z ⟆}
