-- This module provides binary unions x ∪₂⁰ y of iterative sets, defined as the union ∪⁰ of the
-- pair {x , y}, i.e. z ∈⁰ x ∪₂⁰ y is equivalent to z ∈⁰ x or z ∈⁰ y

module Cubical.Data.IterativeSets.BinaryUnion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Replacement as Rep

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Pairing
open import Cubical.Data.IterativeSets.Union

private
  variable
    ℓ : Level

infixr 25 _∪₂⁰_

_∪₂⁰_ : V⁰ {ℓ} → V⁰ {ℓ} → V⁰ {ℓ}
x ∪₂⁰ y = ∪⁰ ⁅ x , y ⁆⁰

∈∪₂⁰-≃ : {x y z : V⁰ {ℓ}} → (z ∈⁰ x ∪₂⁰ y) ≃ ∥ (z ∈⁰ x) ⊎ (z ∈⁰ y) ∥₁
∈∪₂⁰-≃ {x = x} {y = y} {z = z} =
  (z ∈⁰ x ∪₂⁰ y)
    ≃⟨ ∈∪⁰-≃ ⁅ x , y ⁆⁰ z ⟩
  ∃[ a ∈ index ⁅ x , y ⁆⁰ ] z ∈⁰ elements ⁅ x , y ⁆⁰ a
    ≃⟨ propBiimpl→Equiv squash₁ squash₁ fwd bwd ⟩
  ∥ (z ∈⁰ x) ⊎ (z ∈⁰ y) ∥₁ ■
  where
    step : (b : Bool*) → z ∈⁰ pairElements x y b → ∥ (z ∈⁰ x) ⊎ (z ∈⁰ y) ∥₁
    step (lift false) p = ∣ inl p ∣₁
    step (lift true) p = ∣ inr p ∣₁

    fwd : ∃[ a ∈ index ⁅ x , y ⁆⁰ ] z ∈⁰ elements ⁅ x , y ⁆⁰ a → ∥ (z ∈⁰ x) ⊎ (z ∈⁰ y) ∥₁
    fwd = ∃-rec squash₁ (Rep.elimProp V⁰UARel (pairElements x y) (λ _ → isPropΠ λ _ → squash₁) step)

    bwd : ∥ (z ∈⁰ x) ⊎ (z ∈⁰ y) ∥₁ → ∃[ a ∈ index ⁅ x , y ⁆⁰ ] z ∈⁰ elements ⁅ x , y ⁆⁰ a
    bwd = PT.rec squash₁ λ where
      (inl p) → ∣ rep (lift false) , p ∣₁
      (inr p) → ∣ rep (lift true) , p ∣₁
