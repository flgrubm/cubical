-- This module provides codes in Vⁿ for all (n-1)-types, so every n-type has a code in Vⁿ⁺¹,
-- i.e. Proposition 36 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.Truncated where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ ; suc)

open import Cubical.Data.IterativeTypes.Base
open import Cubical.Data.IterativeTypes.Empty

private
  variable
    ℓ : Level
    n : ℕ

private opaque
  isOfHLevelFunConstEmpty : {A : Type ℓ} → isOfHLevel (suc n) A
                          → isOfHLevelFun (suc n) (λ (_ : A) → emptyⁿ {n = n} {ℓ})
  isOfHLevelFunConstEmpty {n = n} hA = isOfHLevel→isOfHLevelFun (suc n) hA (isOfHLevelVⁿ n) _

-- the code of an (n-1)-type, sending all its elements to ∅

fromHLevelⁿ : (A : Type ℓ) → isOfHLevel (suc n) A → V[ n ] {ℓ}
fromHLevelⁿ A hA = supⁿ ((A , λ _ → emptyⁿ) , isOfHLevelFunConstEmpty hA)

ElⁿfromHLevelⁿIsA : (A : Type ℓ) (hA : isOfHLevel (suc n) A) → Elⁿ (fromHLevelⁿ A hA) ≡ A
ElⁿfromHLevelⁿIsA A hA = refl
