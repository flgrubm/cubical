-- This module provides well-foundedness of membership of iterative sets,
-- i.e. ∈-induction for V⁰, and that membership has no cycles of length one or two

module Cubical.Data.IterativeSets.WellFounded where

open import Cubical.Foundations.Prelude

open import Cubical.Data.Sigma
open import Cubical.Induction.WellFounded
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.IterativeMultisets.Base using (_∈∞_ ; sup-∞)
open import Cubical.Data.IterativeMultisets.WellFounded
open import Cubical.Data.IterativeSets.Base

private
  variable
    ℓ ℓ' : Level

private
  accV⁰ : (x : V⁰ {ℓ}) → Acc _∈∞_ (x .fst) → Acc _∈⁰_ x
  accV⁰ x@(sup-∞ _ _ , _) (acc r) = acc λ y (a , p) → accV⁰ y (r (y .fst) (a , cong fst p))

isWellFounded∈⁰ : WellFounded (_∈⁰_ {ℓ})
isWellFounded∈⁰ x = accV⁰ x (isWellFounded∈∞ (x .fst))

∈⁰-ind : {P : V⁰ {ℓ} → Type ℓ'} →
  ((x : V⁰) → ((y : V⁰) → y ∈⁰ x → P y) → P x) → (x : V⁰) → P x
∈⁰-ind = WFI.induction isWellFounded∈⁰

∈⁰-no2cycle : {x y : V⁰ {ℓ}} → ¬ (x ∈⁰ y × y ∈⁰ x)
∈⁰-no2cycle {x = x} {y} (x∈y , y∈x) =
  ∈∞-no2cycle (∈⁰≃∈∞ {x = y} {z = x} .fst x∈y , ∈⁰≃∈∞ {x = x} {z = y} .fst y∈x)
