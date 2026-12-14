-- This module provides the identity types of Vⁿ,
-- i.e. part of Proposition 35 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.Identity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ ; suc)

open import Cubical.Data.IterativeTypes.Base
open import Cubical.Data.IterativeTypes.Truncated

private
  variable
    ℓ : Level
    n : ℕ

Idⁿ : (x : V[ n ] {ℓ}) → Elⁿ x → Elⁿ x → V[ n ] {ℓ}
Idⁿ {n = n} x a b = fromHLevelⁿ (a ≡ b) (isOfHLevelPath' (suc n) (isOfHLevelElⁿ x) a b)

ElⁿIdⁿIs≡ : (x : V[ n ] {ℓ}) (a b : Elⁿ x) → Elⁿ (Idⁿ x a b) ≡ (a ≡ b)
ElⁿIdⁿIs≡ x a b = refl
