-- This module provides binary coproducts in Vⁿ, encoding inl i as ⟨ ∅ , ã i ⟩ and inr j as
-- ⟨ {∅} , b̃ j ⟩, i.e. part of Proposition 35 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.Sum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding using (isEmbedding→isOfHLevelFun)
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum

open import Cubical.Data.IterativeTypes.Base
open import Cubical.Data.IterativeTypes.Empty
open import Cubical.Data.IterativeTypes.Singleton
open import Cubical.Data.IterativeTypes.OrderedPair

private
  variable
    ℓ ℓ' : Level
    n : ℕ

private
  tagged : (a b : V[ n ] {ℓ}) → Elⁿ a ⊎ Elⁿ b → V[ n ] {ℓ} × V[ n ] {ℓ}
  tagged a b (inl i) = emptyⁿ , elementsⁿ a i
  tagged a b (inr j) = unitⁿ , elementsⁿ b j

  fiberTagIso : {A : Type ℓ} {X Y : Type ℓ'} (c : X) (f : A → Y) (x : X) (y : Y)
              → Iso (fiber (λ a → c , f a) (x , y)) ((c ≡ x) × fiber f y)
  fiberTagIso c f x y .Iso.fun (a , p) = cong fst p , (a , cong snd p)
  fiberTagIso c f x y .Iso.inv (q , (a , r)) = a , ≡-× q r
  fiberTagIso c f x y .Iso.sec _ = refl
  fiberTagIso c f x y .Iso.ret _ = refl

private opaque
  isOfHLevelFunTagged : (a b : V[ n ] {ℓ}) → isOfHLevelFun (suc n) (tagged a b)
  isOfHLevelFunTagged {n = n} a b (x , y) =
    isOfHLevelRetractFromIso (suc n) (fiber⊎Iso (tagged a b) (x , y))
      (isOfHLevelDisjoint⊎ n
        (isOfHLevelRetractFromIso (suc n) (fiberTagIso emptyⁿ (elementsⁿ a) x y)
          (isOfHLevel× (suc n) (isOfHLevelVⁿ n emptyⁿ x) (isOfHLevelFunElementsⁿ a y)))
        (isOfHLevelRetractFromIso (suc n) (fiberTagIso unitⁿ (elementsⁿ b) x y)
          (isOfHLevel× (suc n) (isOfHLevelVⁿ n unitⁿ x) (isOfHLevelFunElementsⁿ b y)))
        λ (_ , p) (_ , q) → singletonⁿ≢emptyⁿ emptyⁿ (cong fst q ∙ sym (cong fst p)))

  isOfHLevelFunSumElements : (a b : V[ n ] {ℓ})
                           → isOfHLevelFun (suc n) (uncurry ⟨_,_⟩ⁿ ∘ tagged a b)
  isOfHLevelFunSumElements {n = n} a b =
    isOfHLevelFunComp (suc n) (isEmbedding→isOfHLevelFun n isEmbedding⟨⟩ⁿ)
      (isOfHLevelFunTagged a b)

_+ⁿ_ : V[ n ] {ℓ} → V[ n ] {ℓ} → V[ n ] {ℓ}
a +ⁿ b = supⁿ ((Elⁿ a ⊎ Elⁿ b , uncurry ⟨_,_⟩ⁿ ∘ tagged a b) , isOfHLevelFunSumElements a b)

Elⁿ+ⁿIs⊎ : (a b : V[ n ] {ℓ}) → Elⁿ (a +ⁿ b) ≡ Elⁿ a ⊎ Elⁿ b
Elⁿ+ⁿIs⊎ a b = refl
