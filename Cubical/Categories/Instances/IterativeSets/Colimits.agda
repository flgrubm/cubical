-- This module provides the finite colimits of 𝒱, preserved by El⁰F,
-- i.e. part of Theorem 37 and Corollary 38 of https://doi.org/10.1017/S0960129524000288

module Cubical.Categories.Instances.IterativeSets.Colimits where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum using (inl ; inr)
open import Cubical.Data.Empty as ⊥

open import Cubical.HITs.SetQuotients using ([_] ; eq/)

open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.FiniteLimits
open import Cubical.Categories.Limits.Initial
open import Cubical.Categories.Limits.BinCoproduct
open import Cubical.Categories.Limits.Coequalizer
open import Cubical.Categories.Limits.Pushout
open import Cubical.Categories.Limits.Finite

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Sum
open import Cubical.Data.IterativeSets.Quotient

open import Cubical.Categories.Instances.IterativeSets.Base

private
  variable
    ℓ : Level

-- each universal property in 𝒱 is the one in SET of the image under El⁰F, which thus preserves it

-- initial object
isInitialSETempty⁰ : isInitial (SET ℓ) (El⁰F ⟅ empty⁰ ⟆)
isInitialSETempty⁰ = InitialSET .snd

Initial𝒱 : Initial (𝒱 {ℓ})
Initial𝒱 = empty⁰ , λ z → isInitialSETempty⁰ (El⁰F ⟅ z ⟆)

preservesInitialEl⁰F : preservesInitial (El⁰F {ℓ})
preservesInitialEl⁰F x initX _ =
  (λ a → ⊥.rec* (toEmpty a)) , λ _ → funExt λ a → ⊥.rec* (toEmpty a)
  where
    toEmpty : El⁰ x → El⁰ empty⁰
    toEmpty = initX empty⁰ .fst

-- binary coproducts
isBinCoproductSET+⁰ : (x y : V⁰ {ℓ})
                    → isBinCoproduct (SET ℓ) {El⁰F ⟅ x ⟆} {El⁰F ⟅ y ⟆} {El⁰F ⟅ x +⁰ y ⟆} inl inr
isBinCoproductSET+⁰ x y {z} = BinCoproductsSET (El⁰F ⟅ x ⟆) (El⁰F ⟅ y ⟆) .BinCoproduct.univProp {z}

open BinCoproduct

BinCoproducts𝒱 : BinCoproducts (𝒱 {ℓ})
BinCoproducts𝒱 x y .binCoprodOb = x +⁰ y
BinCoproducts𝒱 x y .binCoprodInj₁ = inl
BinCoproducts𝒱 x y .binCoprodInj₂ = inr
BinCoproducts𝒱 x y .univProp {z} = isBinCoproductSET+⁰ x y {El⁰F ⟅ z ⟆}

-- coequalizers
module _ (x y : V⁰ {ℓ}) (f g : El⁰ x → El⁰ y) where
  coequalizer⁰ : V⁰ {ℓ}
  coequalizer⁰ = y /⁰ coequalizerRel f g

  isCoequalizerSETcoequalizer⁰ :
    isCoequalizer (SET ℓ) {El⁰F ⟅ x ⟆} {El⁰F ⟅ y ⟆} f g {El⁰F ⟅ coequalizer⁰ ⟆} [_]
      (funExt λ a → eq/ _ _ (a , refl , refl))
  isCoequalizerSETcoequalizer⁰ {d} =
    CoequalizersSET {x = El⁰F ⟅ x ⟆} {y = El⁰F ⟅ y ⟆} f g .Coequalizer.univProp {d}

open Coequalizer

Coequalizers𝒱 : Coequalizers (𝒱 {ℓ})
Coequalizers𝒱 {x = x} {y = y} f g .coeqOb = coequalizer⁰ x y f g
Coequalizers𝒱 f g .coeqProj = [_]
Coequalizers𝒱 f g .coeqCommutes = funExt λ a → eq/ _ _ (a , refl , refl)
Coequalizers𝒱 {x = x} {y = y} f g .univProp {d} =
  isCoequalizerSETcoequalizer⁰ x y f g {El⁰F ⟅ d ⟆}

-- pushouts
module _ (x y z : V⁰ {ℓ}) (f : El⁰ z → El⁰ x) (g : El⁰ z → El⁰ y) where
  pushout⁰ : V⁰ {ℓ}
  pushout⁰ = (x +⁰ y) /⁰ pushoutRel f g

  isPushoutSETpushout⁰ :
    isPushout (SET ℓ) (span (El⁰F ⟅ x ⟆) (El⁰F ⟅ z ⟆) (El⁰F ⟅ y ⟆) f g)
      {c = El⁰F ⟅ pushout⁰ ⟆} (λ a → [ inl a ]) (λ b → [ inr b ])
      (funExt λ c → eq/ _ _ (c , refl , refl))
  isPushoutSETpushout⁰ {d} =
    PushoutsSET (span (El⁰F ⟅ x ⟆) (El⁰F ⟅ z ⟆) (El⁰F ⟅ y ⟆) f g) .Pushout.univProp {d}

open Pushout

Pushouts𝒱 : Pushouts (𝒱 {ℓ})
Pushouts𝒱 (span x z y f g) .poOb = pushout⁰ x y z f g
Pushouts𝒱 (span x z y f g) .poInj₁ a = [ inl a ]
Pushouts𝒱 (span x z y f g) .poInj₂ b = [ inr b ]
Pushouts𝒱 (span x z y f g) .poCommutes = funExt λ c → eq/ _ _ (c , refl , refl)
Pushouts𝒱 (span x z y f g) .univProp {d} = isPushoutSETpushout⁰ x y z f g {El⁰F ⟅ d ⟆}

-- finite colimits
open FinitelyCocomplete

FinitelyCocomplete𝒱 : FinitelyCocomplete (𝒱 {ℓ})
FinitelyCocomplete𝒱 .initial = Initial𝒱
FinitelyCocomplete𝒱 .binCoproducts = BinCoproducts𝒱
FinitelyCocomplete𝒱 .coequalizers = Coequalizers𝒱
