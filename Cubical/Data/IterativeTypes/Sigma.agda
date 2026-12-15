-- This module provides Σ-types in Vⁿ, encoding (i , j) as ⟨ ã i , b̃ i j ⟩,
-- i.e. part of Proposition 35 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.Sigma where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding using (isEmbedding→isOfHLevelFun)
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Sigma

open import Cubical.Data.IterativeTypes.Base
open import Cubical.Data.IterativeTypes.OrderedPair

private
  variable
    ℓ ℓ' : Level
    n : ℕ

private
  fiberΣMapIso : {A : Type ℓ} {B : A → Type ℓ} {X Y : Type ℓ'}
                 (f : A → X) (g : (a : A) → B a → Y) (x : X) (y : Y)
               → Iso (fiber (λ (w : Σ A B) → f (w .fst) , g (w .fst) (w .snd)) (x , y))
                     (Σ[ u ∈ fiber f x ] fiber (g (u .fst)) y)
  fiberΣMapIso f g x y .Iso.fun ((a , b) , p) = (a , cong fst p) , (b , cong snd p)
  fiberΣMapIso f g x y .Iso.inv ((a , q) , (b , r)) = (a , b) , ≡-× q r
  fiberΣMapIso f g x y .Iso.sec _ = refl
  fiberΣMapIso f g x y .Iso.ret _ = refl

opaque
  isOfHLevelFunΣElements : (a : V[ n ] {ℓ}) (b : Elⁿ a → V[ n ] {ℓ})
    → isOfHLevelFun (suc n)
        (λ (w : Σ (Elⁿ a) (Elⁿ ∘ b)) → ⟨ elementsⁿ a (w .fst) , elementsⁿ (b (w .fst)) (w .snd) ⟩ⁿ)
  isOfHLevelFunΣElements {n = n} a b =
    isOfHLevelFunComp (suc n) (isEmbedding→isOfHLevelFun n isEmbedding⟨⟩ⁿ)
      λ (x , y) → isOfHLevelRetractFromIso (suc n) (fiberΣMapIso _ _ x y)
        (isOfHLevelΣ (suc n) (isOfHLevelFunElementsⁿ a x)
          λ u → isOfHLevelFunElementsⁿ (b (u .fst)) y)

Σⁿ : (a : V[ n ] {ℓ}) → (Elⁿ a → V[ n ] {ℓ}) → V[ n ] {ℓ}
Σⁿ a b = supⁿ ((Σ (Elⁿ a) (Elⁿ ∘ b) , _) , isOfHLevelFunΣElements a b)

ElⁿΣⁿIsΣ : (a : V[ n ] {ℓ}) (b : Elⁿ a → V[ n ] {ℓ}) → Elⁿ (Σⁿ a b) ≡ Σ (Elⁿ a) (Elⁿ ∘ b)
ElⁿΣⁿIsΣ a b = refl

_×ⁿ_ : V[ n ] {ℓ} → V[ n ] {ℓ} → V[ n ] {ℓ}
a ×ⁿ b = Σⁿ a λ _ → b

Elⁿ×ⁿIs× : (a b : V[ n ] {ℓ}) → Elⁿ (a ×ⁿ b) ≡ Elⁿ a × Elⁿ b
Elⁿ×ⁿIs× a b = refl
