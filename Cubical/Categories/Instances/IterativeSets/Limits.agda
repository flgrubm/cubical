-- This module provides the terminal object, binary products and pullbacks of 𝒱, preserved by El⁰F,
-- i.e. part of Theorem 37 of https://doi.org/10.1017/S0960129524000288

module Cubical.Categories.Instances.IterativeSets.Limits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (isContrUnit*)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Terminal
open import Cubical.Categories.Limits.BinProduct
open import Cubical.Categories.Limits.Pullback

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Identity

open import Cubical.Categories.Instances.IterativeSets.Base

private
  variable
    ℓ : Level

open Category

-- Each universal property is first shown in SET, for the image of the object under El⁰F, which
-- is the statement that El⁰F preserves it. As El⁰F is the identity on maps, the universal
-- property in 𝒱 is then the special case of objects in the image of El⁰F.

-- terminal object
isTerminalSETunit⁰ : isTerminal (SET ℓ) (El⁰F ⟅ unit⁰ ⟆)
isTerminalSETunit⁰ _ = isContrΠ λ _ → isContrUnit*

Terminal𝒱 : Terminal (𝒱 {ℓ})
Terminal𝒱 = unit⁰ , λ z → isTerminalSETunit⁰ (El⁰F ⟅ z ⟆)

preservesTerminalsEl⁰F : preservesTerminals (𝒱 {ℓ}) (SET ℓ) El⁰F
preservesTerminalsEl⁰F =
  preserveAnyTerminal→PreservesTerminals 𝒱 (SET _) El⁰F Terminal𝒱 isTerminalSETunit⁰

-- binary products
module _ (x y : V⁰ {ℓ}) where
  isBinProductSET×⁰ : isBinProduct (SET ℓ) {El⁰F ⟅ x ⟆} {El⁰F ⟅ y ⟆} {El⁰F ⟅ x ×⁰ y ⟆} fst snd
  isBinProductSET×⁰ {z} f₁ f₂ =
    ((λ c → f₁ c , f₂ c) , refl , refl) ,
    λ (u , p , q) → Σ≡Prop
      (λ _ → isProp× (isSet→ (isSetEl⁰ x) _ _) (isSet→ (isSetEl⁰ y) _ _))
      (funExt λ c → ΣPathP (sym (funExt⁻ p c) , sym (funExt⁻ q c)))

open BinProduct

BinProducts𝒱 : BinProducts (𝒱 {ℓ})
BinProducts𝒱 x y .binProdOb = x ×⁰ y
BinProducts𝒱 x y .binProdPr₁ = fst
BinProducts𝒱 x y .binProdPr₂ = snd
BinProducts𝒱 x y .univProp {z} = isBinProductSET×⁰ x y {El⁰F ⟅ z ⟆}

-- pullbacks
open Pullback

module _ (x y z : V⁰ {ℓ}) (f : El⁰ x → El⁰ z) (g : El⁰ y → El⁰ z) where
  pullback⁰ : V⁰ {ℓ}
  pullback⁰ = Σ⁰ (x ×⁰ y) (λ ab → Id⁰ z (f (fst ab)) (g (snd ab)))

  isPullbackSETpullback⁰ :
    isPullback (SET ℓ) (cospan (El⁰F ⟅ x ⟆) (El⁰F ⟅ z ⟆) (El⁰F ⟅ y ⟆) f g)
      {c = El⁰F ⟅ pullback⁰ ⟆} (λ c → c .fst .fst) (λ c → c .fst .snd) (funExt λ c → c .snd)
  isPullbackSETpullback⁰ {w} h k H =
    ((λ c → (h c , k c) , funExt⁻ H c) , refl , refl) ,
    λ (u , p , q) → Σ≡Prop (λ _ → isProp× (isSet→ (isSetEl⁰ x) _ _) (isSet→ (isSetEl⁰ y) _ _))
      (funExt λ c → Σ≡Prop (λ _ → isSetEl⁰ z _ _) (ΣPathP (funExt⁻ p c , funExt⁻ q c)))

Pullbacks𝒱 : Pullbacks (𝒱 {ℓ})
Pullbacks𝒱 (cospan x z y f g) .pbOb = pullback⁰ x y z f g
Pullbacks𝒱 (cospan x z y f g) .pbPr₁ c = c .fst .fst
Pullbacks𝒱 (cospan x z y f g) .pbPr₂ c = c .fst .snd
Pullbacks𝒱 (cospan x z y f g) .pbCommutes = funExt λ c → c .snd
Pullbacks𝒱 (cospan x z y f g) .univProp {w} = isPullbackSETpullback⁰ x y z f g {El⁰F ⟅ w ⟆}
