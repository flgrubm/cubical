-- This module provides unordered pairs {a, b} of distinct elements of Vⁿ and the booleans,
-- i.e. part of Proposition 35 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.UnorderedPair where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sigma
open import Cubical.Data.Sum
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.IterativeTypes.Base
open import Cubical.Data.IterativeTypes.Empty
open import Cubical.Data.IterativeTypes.Singleton

private
  variable
    ℓ ℓ' : Level
    n : ℕ

pairElements : (a b : V[ n ] {ℓ}) → Bool* {ℓ} → V[ n ] {ℓ}
pairElements a b (lift true) = a
pairElements a b (lift false) = b

private
  fiberPairElementsIso : (a b z : V[ n ] {ℓ})
                       → Iso (fiber (pairElements a b) z) ((a ≡ z) ⊎ (b ≡ z))
  fiberPairElementsIso a b z .Iso.fun (lift true , p) = inl p
  fiberPairElementsIso a b z .Iso.fun (lift false , p) = inr p
  fiberPairElementsIso a b z .Iso.inv (inl p) = lift true , p
  fiberPairElementsIso a b z .Iso.inv (inr p) = lift false , p
  fiberPairElementsIso a b z .Iso.sec (inl p) = refl
  fiberPairElementsIso a b z .Iso.sec (inr p) = refl
  fiberPairElementsIso a b z .Iso.ret (lift true , p) = refl
  fiberPairElementsIso a b z .Iso.ret (lift false , p) = refl

private opaque
  isOfHLevelFunPairElements : (a b : V[ n ] {ℓ}) → ¬ a ≡ b
                            → isOfHLevelFun (suc n) (pairElements a b)
  isOfHLevelFunPairElements {n = n} a b a≢b z =
    isOfHLevelRetractFromIso (suc n) (fiberPairElementsIso a b z)
      (isOfHLevelDisjoint⊎ n (isOfHLevelVⁿ n a z) (isOfHLevelVⁿ n b z)
        λ p q → a≢b (p ∙ sym q))

pairⁿ : (a b : V[ n ] {ℓ}) → ¬ a ≡ b → V[ n ] {ℓ}
pairⁿ a b a≢b = supⁿ ((Bool* , pairElements a b) , isOfHLevelFunPairElements a b a≢b)

ElⁿpairⁿIsBool* : (a b : V[ n ] {ℓ}) (a≢b : ¬ a ≡ b) → Elⁿ (pairⁿ a b a≢b) ≡ Bool*
ElⁿpairⁿIsBool* a b a≢b = refl

∈pairⁿ-≃ : (z a b : V[ n ] {ℓ}) (a≢b : ¬ a ≡ b) → (z ∈ⁿ pairⁿ a b a≢b) ≃ ((a ≡ z) ⊎ (b ≡ z))
∈pairⁿ-≃ z a b a≢b = isoToEquiv (fiberPairElementsIso a b z)

-- an equivalence of index types commuting with element maps that can only agree at equal
-- indices is the identity

private
  rigidΣ≃ : {A : Type ℓ} {X : Type ℓ'} → isSet A → (κ κ' : A → X)
          → ((t s : A) → κ t ≡ κ' s → s ≡ t)
          → (Σ[ e ∈ A ≃ A ] κ ≡ κ' ∘ equivFun e) ≃ (κ ≡ κ')
  rigidΣ≃ {A = A} {X = X} setA κ κ' tag = isoToEquiv isom
    where
    toId : (w : Σ[ e ∈ A ≃ A ] κ ≡ κ' ∘ equivFun e) → equivFun (w .fst) ≡ idfun A
    toId (e , p) = funExt λ t → tag t (equivFun e t) (funExt⁻ p t)

    isom : Iso (Σ[ e ∈ A ≃ A ] κ ≡ κ' ∘ equivFun e) (κ ≡ κ')
    isom .Iso.fun (e , p) = p ∙ cong (κ' ∘_) (toId (e , p))
    isom .Iso.inv q = idEquiv A , q
    isom .Iso.sec q =
      cong (λ h → q ∙ cong (κ' ∘_) h) (isSetΠ (λ _ → setA) _ _ (toId (idEquiv A , q)) refl)
      ∙ sym (rUnit q)
    isom .Iso.ret (e , p) =
      ΣPathP (equivEq (sym (toId (e , p))) , symP (compPath-filler p (cong (κ' ∘_) (toId (e , p)))))

  ΠBool*Iso : {A : Bool* {ℓ} → Type ℓ'} → Iso ((t : Bool*) → A t) (A (lift true) × A (lift false))
  ΠBool*Iso .Iso.fun h = h (lift true) , h (lift false)
  ΠBool*Iso .Iso.inv (x , y) (lift true) = x
  ΠBool*Iso .Iso.inv (x , y) (lift false) = y
  ΠBool*Iso .Iso.sec _ = refl
  ΠBool*Iso .Iso.ret h = funExt λ { (lift true) → refl ; (lift false) → refl }

-- pairs whose components cannot be swapped are equal exactly when their components are

pairⁿ≡pairⁿ : (a b a' b' : V[ n ] {ℓ}) (a≢b : ¬ a ≡ b) (a'≢b' : ¬ a' ≡ b')
            → ¬ a ≡ b' → ¬ b ≡ a'
            → (pairⁿ a b a≢b ≡ pairⁿ a' b' a'≢b') ≃ ((a ≡ a') × (b ≡ b'))
pairⁿ≡pairⁿ a b a' b' a≢b a'≢b' a≢b' b≢a' =
  ≡Vⁿ-≃-≡Equiv (pairⁿ a b a≢b) (pairⁿ a' b' a'≢b')
  ∙ₑ rigidΣ≃ (isOfHLevelLift 2 isSetBool) (pairElements a b) (pairElements a' b') tag
  ∙ₑ invEquiv funExtEquiv
  ∙ₑ isoToEquiv ΠBool*Iso
  where
  tag : (t s : Bool*) → pairElements a b t ≡ pairElements a' b' s → s ≡ t
  tag (lift true) (lift true) _ = refl
  tag (lift true) (lift false) p = ⊥.rec (a≢b' p)
  tag (lift false) (lift true) p = ⊥.rec (b≢a' p)
  tag (lift false) (lift false) _ = refl

-- the booleans

boolⁿ : V[ n ] {ℓ}
boolⁿ = pairⁿ unitⁿ emptyⁿ (singletonⁿ≢emptyⁿ emptyⁿ)

ElⁿboolⁿIsBool* : Elⁿ (boolⁿ {n = n} {ℓ}) ≡ Bool*
ElⁿboolⁿIsBool* = refl
