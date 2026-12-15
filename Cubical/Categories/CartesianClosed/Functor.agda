-- Cartesian closed and locally cartesian closed functors

module Cubical.Categories.CartesianClosed.Functor where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Limits.Terminal
open import Cubical.Categories.Limits.BinProduct
open import Cubical.Categories.Exponentials
open import Cubical.Categories.CartesianClosed.Base
open import Cubical.Categories.Instances.Slice.Functor using (_F/_)

private
  variable
    ℓC ℓC' ℓD ℓD' : Level

open Category
open Functor

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
         (ccC : CartesianClosed C) (ccD : CartesianClosed D) (F : Functor C D) where

  private
    module C = CartesianClosed ccC
    module D = CartesianClosed ccD
    module C× {x y : C .ob} = BinProduct (C.binProducts x y)
    module D× {x y : D .ob} = BinProduct (D.binProducts x y)
    module C⇒ {x y : C .ob} = Exponential (C.exponentials x y)
    module D⇒ {x y : D .ob} = Exponential (D.exponentials x y)

  -- the canonical comparison maps
  binProdComparison : (x y : C .ob)
                    → D [ F ⟅ C×.binProdOb {x} {y} ⟆ , D×.binProdOb {F ⟅ x ⟆} {F ⟅ y ⟆} ]
  binProdComparison x y = D×.binProdArrow (F ⟪ C×.binProdPr₁ ⟫) (F ⟪ C×.binProdPr₂ ⟫)

  expComparison : (x y : C .ob) → isIso D (binProdComparison (C⇒.expOb {x} {y}) x)
                → D [ F ⟅ C⇒.expOb {x} {y} ⟆ , D⇒.expOb {F ⟅ x ⟆} {F ⟅ y ⟆} ]
  expComparison x y i = D⇒.expArrow (i .isIso.inv ⋆⟨ D ⟩ F ⟪ C⇒.expEval ⟫)

  -- preservation of the terminal object, binary products and exponentials
  record isCartesianClosedFunctor : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) where
    field
      presTerminal : isTerminal D (F ⟅ terminalOb C C.terminal ⟆)
      presBinProducts : (x y : C .ob) → isIso D (binProdComparison x y)
      presExponentials : (x y : C .ob) → isIso D (expComparison x y (presBinProducts _ x))

module _ {C : Category ℓC ℓC'} {D : Category ℓD ℓD'}
         (lccC : LocallyCartesianClosed C) (lccD : LocallyCartesianClosed D) (F : Functor C D) where

  private
    module C = LocallyCartesianClosed lccC
    module D = LocallyCartesianClosed lccD

  -- preservation of the terminal object and of the structure of the slices
  record isLocallyCartesianClosedFunctor : Type (ℓ-max (ℓ-max ℓC ℓC') (ℓ-max ℓD ℓD')) where
    field
      presTerminal : isTerminal D (F ⟅ terminalOb C C.terminal ⟆)
      presSlices : (c : C .ob)
                 → isCartesianClosedFunctor (C.slices c) (D.slices (F ⟅ c ⟆)) (F F/ c)
