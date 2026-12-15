-- Cartesian closed and locally cartesian closed categories

module Cubical.Categories.CartesianClosed.Base where

open import Cubical.Foundations.Prelude

open import Cubical.Categories.Category
open import Cubical.Categories.Limits.Terminal
open import Cubical.Categories.Limits.BinProduct
open import Cubical.Categories.Exponentials
open import Cubical.Categories.Instances.Slice.Base using (SliceCat)

private
  variable
    ℓ ℓ' : Level

record CartesianClosed (C : Category ℓ ℓ') : Type (ℓ-max ℓ ℓ') where
  field
    terminal : Terminal C
    binProducts : BinProducts C
    exponentials : Exponentials C binProducts

-- a terminal object and cartesian closed slices
record LocallyCartesianClosed (C : Category ℓ ℓ') : Type (ℓ-max ℓ ℓ') where
  field
    terminal : Terminal C
    slices : (c : C .Category.ob) → CartesianClosed (SliceCat C c)
