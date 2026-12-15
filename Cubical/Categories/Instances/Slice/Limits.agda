-- Terminal objects and binary products in slice categories

module Cubical.Categories.Instances.Slice.Limits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Slice.Base
open import Cubical.Categories.Limits.Terminal
open import Cubical.Categories.Limits.BinProduct
open import Cubical.Categories.Limits.Pullback

private
  variable
    ℓ ℓ' : Level

module _ (C : Category ℓ ℓ') (c : C .Category.ob) where

  open Category C

  TerminalSlice : Terminal (SliceCat C c)
  TerminalSlice .fst = sliceob id
  TerminalSlice .snd (sliceob f) =
    slicehom f (⋆IdR f) , λ (slicehom _ p) → SliceHom-≡-intro' C c (sym p ∙ ⋆IdR _)

  -- binary products in the slice are pullbacks
  module _ (pullbacks : Pullbacks C) where

    open BinProduct

    BinProductsSlice : BinProducts (SliceCat C c)
    BinProductsSlice (sliceob f) (sliceob g) = prod
      where
        module C/c = Category (SliceCat C c)
        module P = Pullback (pullbacks (cospan _ _ _ f g))

        prod : BinProduct (SliceCat C c) (sliceob f) (sliceob g)
        prod .binProdOb = sliceob (P.pbPr₁ ⋆ f)
        prod .binProdPr₁ = slicehom P.pbPr₁ refl
        prod .binProdPr₂ = slicehom P.pbPr₂ (sym P.pbCommutes)
        prod .univProp (slicehom h p) (slicehom k q) =
          (slicehom hk (sym (⋆Assoc _ _ _) ∙ cong (_⋆ f) (sym hk₁) ∙ p) ,
           SliceHom-≡-intro' C c (sym hk₁) , SliceHom-≡-intro' C c (sym hk₂)) ,
          λ (u , r , s) → Σ≡Prop
            (λ _ → isProp× (C/c.isSetHom _ _) (C/c.isSetHom _ _))
            (SliceHom-≡-intro' C c
              (P.pullbackArrowUnique (cong S-hom (sym r)) (cong S-hom (sym s))))
          where
            up = P.univProp h k (p ∙ sym q)
            hk = up .fst .fst
            hk₁ = up .fst .snd .fst
            hk₂ = up .fst .snd .snd
