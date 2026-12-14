-- Exponentials

module Cubical.Categories.Exponentials where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.HITs.PropositionalTruncation.Base

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Limits.BinProduct

private
  variable
    ℓ ℓ' : Level

module _ (C : Category ℓ ℓ') (prod : BinProducts C) where

  open Category C
  open BinProducts C prod using (binProdOb ; binProdMap)

  -- x ⇒ y with ev : (x ⇒ y) × x → y is the exponential of y by x
  module _ {x y x⇒y : ob} (ev : C [ binProdOb x⇒y x , y ]) where

    isExponential : Type (ℓ-max ℓ ℓ')
    isExponential = ∀ {z} (f : C [ binProdOb z x , y ]) →
      ∃![ g ∈ C [ z , x⇒y ] ] binProdMap g id ⋆ ev ≡ f

    isPropIsExponential : isProp isExponential
    isPropIsExponential = isPropImplicitΠ λ _ → isPropΠ λ _ → isPropIsContr

  record Exponential (x y : ob) : Type (ℓ-max ℓ ℓ') where
    field
      expOb : ob
      expEval : C [ binProdOb expOb x , y ]
      univProp : isExponential expEval

    expArrow : {z : ob} → C [ binProdOb z x , y ] → C [ z , expOb ]
    expArrow f = univProp f .fst .fst

    expArrowEval : {z : ob} (f : C [ binProdOb z x , y ])
                 → binProdMap (expArrow f) id ⋆ expEval ≡ f
    expArrowEval f = univProp f .fst .snd

    expArrowUnique : {z : ob} {f : C [ binProdOb z x , y ]} {g : C [ z , expOb ]}
                   → binProdMap g id ⋆ expEval ≡ f → expArrow f ≡ g
    expArrowUnique p = cong fst (univProp _ .snd (_ , p))

  Exponentials : Type (ℓ-max ℓ ℓ')
  Exponentials = (x y : ob) → Exponential x y

  hasExponentials : Type (ℓ-max ℓ ℓ')
  hasExponentials = ∥ Exponentials ∥₁
