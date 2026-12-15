-- This module provides well-foundedness of membership of iterative multisets,
-- i.e. ∈-induction for V∞, and that membership has no cycles of length one or two

module Cubical.Data.IterativeMultisets.WellFounded where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma
open import Cubical.Data.W.W
open import Cubical.Induction.WellFounded
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.IterativeMultisets.Base

private
  variable
    ℓ ℓ' : Level

isWellFounded∈∞ : WellFounded (_∈∞_ {ℓ})
isWellFounded∈∞ = WInd _ _ (Acc _∈∞_) (λ {_} {f} h → acc λ _ (p , q) → subst (Acc _∈∞_) q (h p))

∈∞-ind : {P : V∞ {ℓ} → Type ℓ'} →
  ((x : V∞) → ((y : V∞) → y ∈∞ x → P y) → P x) → (x : V∞) → P x
∈∞-ind = WFI.induction isWellFounded∈∞

∈∞-no2cycle : {x y : V∞ {ℓ}} → ¬ (x ∈∞ y × y ∈∞ x)
∈∞-no2cycle {x = x} {y} =
  ∈∞-ind {P = λ x → (y : V∞) → ¬ (x ∈∞ y × y ∈∞ x)}
    (λ x h y (x∈y , y∈x) → h y y∈x x (y∈x , x∈y)) x y
