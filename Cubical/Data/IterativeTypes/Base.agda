-- This module provides the hierarchy Vⁿ of iterative types, Sections 6 and 7 of
-- https://doi.org/10.1016/j.apal.2025.103662; V⁰ is the type of iterative sets.
module Cubical.Data.IterativeTypes.Base where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding
open import Cubical.Functions.Fibration
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Nat using (ℕ ; suc ; _+_)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.IterativeMultisets.Base
  renaming (index to index-∞ ; elements to elements-∞)

private
  variable
    ℓ ℓ' : Level
    n : ℕ

-- x is in Vⁿ when its element maps are hereditarily (n-1)-truncated (Definition 28)

isIterative : ℕ → V∞ {ℓ} → Type (ℓ-suc ℓ)
isIterative n (sup-∞ A f) = isOfHLevelFun (suc n) f × ((a : A) → isIterative n (f a))

isPropIsIterative : (n : ℕ) (x : V∞ {ℓ}) → isProp (isIterative n x)
isPropIsIterative n (sup-∞ A f) =
  isProp× (isPropIsOfHLevelFun (suc n) f) (isPropΠ λ a → isPropIsIterative n (f a))

V[_] : ℕ → {ℓ : Level} → Type (ℓ-suc ℓ)
V[ n ] {ℓ} = Σ[ x ∈ V∞ {ℓ} ] isIterative n x

Vⁿ↪V∞ : V[ n ] {ℓ} ↪ V∞ {ℓ}
Vⁿ↪V∞ = EmbeddingΣProp (isPropIsIterative _)

-- accessing the components

Elⁿ : V[ n ] {ℓ} → Type ℓ
Elⁿ = index-∞ ∘ fst

elementsⁿ : (x : V[ n ] {ℓ}) → Elⁿ x → V[ n ] {ℓ}
elementsⁿ (sup-∞ _ f , _) a .fst = f a
elementsⁿ (sup-∞ _ _ , its) a .snd = its .snd a

isOfHLevelFunElementsⁿ : (x : V[ n ] {ℓ}) → isOfHLevelFun (suc n) (elementsⁿ x)
isOfHLevelFunElementsⁿ {n = n} (sup-∞ _ _ , its) =
  isOfHLevelFunRightFactor (suc n) (Vⁿ↪V∞ {n = n} .snd) (its .fst)

_∈ⁿ_ : V[ n ] {ℓ} → V[ n ] {ℓ} → Type (ℓ-suc ℓ)
z ∈ⁿ x = fiber (elementsⁿ x) z

isOfHLevel∈ⁿ : (z x : V[ n ] {ℓ}) → isOfHLevel (suc n) (z ∈ⁿ x)
isOfHLevel∈ⁿ z x = isOfHLevelFunElementsⁿ x z

∈ⁿ-irrefl : (x : V[ n ] {ℓ}) → ¬ x ∈ⁿ x
∈ⁿ-irrefl (sup-∞ A f , _) (a , p) = ∈∞-irrefl {x = sup-∞ A f} (a , cong fst p)

-- Vⁿ is a fixed point of the functor Pⁿ (Theorem 13)

P[_] : ℕ → Type ℓ' → (ℓ : Level) → Type (ℓ-max ℓ' (ℓ-suc ℓ))
P[ n ] X ℓ = Σ[ F ∈ Fibration X ℓ ] isOfHLevelFun (suc n) (F .snd)

desupⁿ : V[ n ] {ℓ} → P[ n ] (V[ n ] {ℓ}) ℓ
desupⁿ x .fst .fst = Elⁿ x
desupⁿ x .fst .snd = elementsⁿ x
desupⁿ x .snd = isOfHLevelFunElementsⁿ x

supⁿ : P[ n ] (V[ n ] {ℓ}) ℓ → V[ n ] {ℓ}
supⁿ ((A , f) , _) .fst = sup-∞ A (fst ∘ f)
supⁿ {n = n} (_ , hf) .snd .fst =
  isOfHLevelFunComp (suc n) (isEmbedding→isOfHLevelFun n (Vⁿ↪V∞ {n = n} .snd)) hf
supⁿ ((_ , f) , _) .snd .snd a = f a .snd

desupⁿ-supⁿ : (F : P[ n ] (V[ n ] {ℓ}) ℓ) → desupⁿ (supⁿ F) ≡ F
desupⁿ-supⁿ {n = n} F@((A , f) , hf) i =
  (A , f) , isPropIsOfHLevelFun (suc n) f (isOfHLevelFunElementsⁿ (supⁿ F)) hf i

supⁿ-desupⁿ : (x : V[ n ] {ℓ}) → supⁿ (desupⁿ x) ≡ x
supⁿ-desupⁿ {n = n} x@(sup-∞ A f , hf , its) i =
  sup-∞ A f , isPropIsOfHLevelFun (suc n) f (supⁿ (desupⁿ x) .snd .fst) hf i , its

Iso-Vⁿ-Pⁿ : Iso (V[ n ] {ℓ}) (P[ n ] (V[ n ] {ℓ}) ℓ)
Iso-Vⁿ-Pⁿ .Iso.fun = desupⁿ
Iso-Vⁿ-Pⁿ .Iso.inv = supⁿ
Iso-Vⁿ-Pⁿ .Iso.sec = desupⁿ-supⁿ
Iso-Vⁿ-Pⁿ .Iso.ret = supⁿ-desupⁿ

Vⁿ≃Pⁿ : V[ n ] {ℓ} ≃ P[ n ] (V[ n ] {ℓ}) ℓ
Vⁿ≃Pⁿ = isoToEquiv Iso-Vⁿ-Pⁿ

-- extensionality

_≃Vⁿ_ : (x y : V[ n ] {ℓ}) → Type (ℓ-suc ℓ)
x ≃Vⁿ y = (z : V[ _ ]) → (z ∈ⁿ x) ≃ (z ∈ⁿ y)

≡Vⁿ-≃-≃Vⁿ : (x y : V[ n ] {ℓ}) → (x ≡ y) ≃ (x ≃Vⁿ y)
≡Vⁿ-≃-≃Vⁿ {n = n} x y =
  (x ≡ y)
    ≃⟨ congEquiv Vⁿ≃Pⁿ ⟩
  (desupⁿ x ≡ desupⁿ y)
    ≃⟨ invEquiv (Σ≡PropEquiv λ F → isPropIsOfHLevelFun (suc n) (F .snd)) ⟩
  (desupⁿ x .fst ≡ desupⁿ y .fst)
    ≃⟨ invEquiv (FibrationIP _ _) ⟩
  (x ≃Vⁿ y) ■

-- paths as equivalences of the index types commuting with the element maps

≡Vⁿ-≃-≡Equiv : (x y : V[ n ] {ℓ})
             → (x ≡ y) ≃ (Σ[ e ∈ Elⁿ x ≃ Elⁿ y ] elementsⁿ x ≡ elementsⁿ y ∘ equivFun e)
≡Vⁿ-≃-≡Equiv {n = n} x@(sup-∞ A f , _) y@(sup-∞ B g , _) =
  (x ≡ y)
    ≃⟨ invEquiv (Σ≡PropEquiv (isPropIsIterative n)) ⟩
  (sup-∞ A f ≡ sup-∞ B g)
    ≃⟨ ≡V∞-≃-≡Equiv ⟩
  (Σ[ e ∈ A ≃ B ] f ≡ g ∘ equivFun e)
    ≃⟨ Σ-cong-equiv-snd (λ e → ≡∘fst-≃-≡ (elementsⁿ x) (elementsⁿ y ∘ equivFun e)) ⟩
  (Σ[ e ∈ A ≃ B ] elementsⁿ x ≡ elementsⁿ y ∘ equivFun e) ■
  where
  ≡∘fst-≃-≡ : {C : Type ℓ} (F G : C → V[ n ] {ℓ}) → (fst ∘ F ≡ fst ∘ G) ≃ (F ≡ G)
  ≡∘fst-≃-≡ F G =
    invEquiv funExtEquiv
    ∙ₑ equivΠCod (λ c → Σ≡PropEquiv (isPropIsIterative n))
    ∙ₑ funExtEquiv

-- Vⁿ is an n-type (Proposition 29) and so is the decoding of each element (Proposition 30)

isOfHLevelVⁿ : (n : ℕ) → isOfHLevel (2 + n) (V[ n ] {ℓ})
isOfHLevelVⁿ n = isOfHLevelPath'⁻ (suc n) λ x y →
  isOfHLevelRespectEquiv (suc n) (invEquiv (≡Vⁿ-≃-≃Vⁿ x y))
    (isOfHLevelΠ (suc n) λ z → isOfHLevel≃ (suc n) (isOfHLevel∈ⁿ z x) (isOfHLevel∈ⁿ z y))

isOfHLevelElⁿ : (x : V[ n ] {ℓ}) → isOfHLevel (2 + n) (Elⁿ x)
isOfHLevelElⁿ {n = n} x =
  isOfHLevelRespectEquiv (2 + n) (invEquiv (totalEquiv (elementsⁿ x)))
    (isOfHLevelΣ (2 + n) (isOfHLevelVⁿ n) λ z → isOfHLevelSuc (suc n) (isOfHLevel∈ⁿ z x))

-- Vⁿ embeds into Vⁿ⁺¹ (Proposition 34)

isIterativeSuc : (n : ℕ) (x : V∞ {ℓ}) → isIterative n x → isIterative (suc n) x
isIterativeSuc n (sup-∞ A f) (hf , its) =
  isOfHLevelFunSuc (suc n) hf , λ a → isIterativeSuc n (f a) (its a)

Vⁿ→Vⁿ⁺¹ : V[ n ] {ℓ} → V[ suc n ] {ℓ}
Vⁿ→Vⁿ⁺¹ x .fst = x .fst
Vⁿ→Vⁿ⁺¹ {n = n} x .snd = isIterativeSuc n (x .fst) (x .snd)

isEmbeddingVⁿ→Vⁿ⁺¹ : isEmbedding (Vⁿ→Vⁿ⁺¹ {n = n} {ℓ = ℓ})
isEmbeddingVⁿ→Vⁿ⁺¹ {n = n} =
  isEmbeddingSndΣProp (isPropIsIterative (suc n)) Vⁿ→Vⁿ⁺¹ (Vⁿ↪V∞ {n = n} .snd)
