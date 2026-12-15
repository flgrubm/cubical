-- This module provides the finite limits of 𝒱, preserved by El⁰F,
-- i.e. part of Theorem 37 and Corollary 38 of https://doi.org/10.1017/S0960129524000288

module Cubical.Categories.Instances.IterativeSets.Limits where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.FiniteLimits
open import Cubical.Categories.Limits.Terminal
open import Cubical.Categories.Limits.BinProduct
open import Cubical.Categories.Limits.Equalizer
open import Cubical.Categories.Limits.Pullback
open import Cubical.Categories.Limits.Finite

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Identity

open import Cubical.Categories.Instances.IterativeSets.Base

private
  variable
    ℓ : Level

-- each universal property in 𝒱 is the one in SET of the image under El⁰F, which thus preserves it

-- terminal object
isTerminalSETunit⁰ : isTerminal (SET ℓ) (El⁰F ⟅ unit⁰ ⟆)
isTerminalSETunit⁰ = TerminalSET .snd

Terminal𝒱 : Terminal (𝒱 {ℓ})
Terminal𝒱 = unit⁰ , λ z → isTerminalSETunit⁰ (El⁰F ⟅ z ⟆)

preservesTerminalsEl⁰F : preservesTerminals (𝒱 {ℓ}) (SET ℓ) El⁰F
preservesTerminalsEl⁰F =
  preserveAnyTerminal→PreservesTerminals 𝒱 (SET _) El⁰F Terminal𝒱 isTerminalSETunit⁰

-- binary products
isBinProductSET×⁰ : (x y : V⁰ {ℓ})
                  → isBinProduct (SET ℓ) {El⁰F ⟅ x ⟆} {El⁰F ⟅ y ⟆} {El⁰F ⟅ x ×⁰ y ⟆} fst snd
isBinProductSET×⁰ x y {z} = BinProductsSET (El⁰F ⟅ x ⟆) (El⁰F ⟅ y ⟆) .BinProduct.univProp {z}

open BinProduct

BinProducts𝒱 : BinProducts (𝒱 {ℓ})
BinProducts𝒱 x y .binProdOb = x ×⁰ y
BinProducts𝒱 x y .binProdPr₁ = fst
BinProducts𝒱 x y .binProdPr₂ = snd
BinProducts𝒱 x y .univProp {z} = isBinProductSET×⁰ x y {El⁰F ⟅ z ⟆}

-- equalizers
module _ (x y : V⁰ {ℓ}) (f g : El⁰ x → El⁰ y) where
  equalizer⁰ : V⁰ {ℓ}
  equalizer⁰ = Σ⁰ x (λ a → Id⁰ y (f a) (g a))

  isEqualizerSETequalizer⁰ :
    isEqualizer (SET ℓ) {El⁰F ⟅ x ⟆} {El⁰F ⟅ y ⟆} f g {El⁰F ⟅ equalizer⁰ ⟆} fst (funExt snd)
  isEqualizerSETequalizer⁰ {d} =
    EqualizersSET {x = El⁰F ⟅ x ⟆} {y = El⁰F ⟅ y ⟆} f g .Equalizer.univProp {d}

open Equalizer

Equalizers𝒱 : Equalizers (𝒱 {ℓ})
Equalizers𝒱 {x = x} {y = y} f g .eqOb = equalizer⁰ x y f g
Equalizers𝒱 f g .eqIncl = fst
Equalizers𝒱 f g .eqCommutes = funExt snd
Equalizers𝒱 {x = x} {y = y} f g .univProp {d} = isEqualizerSETequalizer⁰ x y f g {El⁰F ⟅ d ⟆}

-- pullbacks
module _ (x y z : V⁰ {ℓ}) (f : El⁰ x → El⁰ z) (g : El⁰ y → El⁰ z) where
  pullback⁰ : V⁰ {ℓ}
  pullback⁰ = Σ⁰ (x ×⁰ y) (λ ab → Id⁰ z (f (fst ab)) (g (snd ab)))

  isPullbackSETpullback⁰ :
    isPullback (SET ℓ) (cospan (El⁰F ⟅ x ⟆) (El⁰F ⟅ z ⟆) (El⁰F ⟅ y ⟆) f g)
      {c = El⁰F ⟅ pullback⁰ ⟆} (λ c → c .fst .fst) (λ c → c .fst .snd) (funExt λ c → c .snd)
  isPullbackSETpullback⁰ {d} =
    PullbacksSET (cospan (El⁰F ⟅ x ⟆) (El⁰F ⟅ z ⟆) (El⁰F ⟅ y ⟆) f g) .Pullback.univProp {d}

open Pullback

Pullbacks𝒱 : Pullbacks (𝒱 {ℓ})
Pullbacks𝒱 (cospan x z y f g) .pbOb = pullback⁰ x y z f g
Pullbacks𝒱 (cospan x z y f g) .pbPr₁ c = c .fst .fst
Pullbacks𝒱 (cospan x z y f g) .pbPr₂ c = c .fst .snd
Pullbacks𝒱 (cospan x z y f g) .pbCommutes = funExt λ c → c .snd
Pullbacks𝒱 (cospan x z y f g) .univProp {w} = isPullbackSETpullback⁰ x y z f g {El⁰F ⟅ w ⟆}

-- finite limits
open FinitelyComplete

FinitelyComplete𝒱 : FinitelyComplete (𝒱 {ℓ})
FinitelyComplete𝒱 .terminal = Terminal𝒱
FinitelyComplete𝒱 .binProducts = BinProducts𝒱
FinitelyComplete𝒱 .equalizers = Equalizers𝒱
