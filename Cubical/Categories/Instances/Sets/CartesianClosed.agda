-- The category of sets is cartesian closed

module Cubical.Categories.Instances.Sets.CartesianClosed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Data.Sigma

open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.FiniteLimits
open import Cubical.Categories.Exponentials
open import Cubical.Categories.CartesianClosed

private
  variable
    ℓ : Level

open Exponential
open CartesianClosed

ExponentialsSET : Exponentials (SET ℓ) BinProductsSET
ExponentialsSET A B .expOb = (A .fst → B .fst) , isSet→ (B .snd)
ExponentialsSET A B .expEval (f , a) = f a
ExponentialsSET A B .univProp f =
  ((λ z a → f (z , a)) , refl) ,
  λ (g , p) → Σ≡Prop (λ _ → isSet→ (B .snd) _ _) λ i z a → p (~ i) (z , a)

CartesianClosedSET : CartesianClosed (SET ℓ)
CartesianClosedSET .terminal = TerminalSET
CartesianClosedSET .binProducts = BinProductsSET
CartesianClosedSET .exponentials = ExponentialsSET
