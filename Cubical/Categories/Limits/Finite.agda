-- Finitely complete and finitely cocomplete categories

module Cubical.Categories.Limits.Finite where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Limits.Terminal
open import Cubical.Categories.Limits.Initial
open import Cubical.Categories.Limits.BinProduct
open import Cubical.Categories.Limits.BinCoproduct
open import Cubical.Categories.Limits.Equalizer
open import Cubical.Categories.Limits.Coequalizer
open import Cubical.Categories.Limits.Pullback
open import Cubical.Categories.Limits.Pushout

private
  variable
    ℓ ℓ' : Level

module _ (C : Category ℓ ℓ') where

  open Category C

  -- finite limits are given by a terminal object, binary products and equalizers
  record FinitelyComplete : Type (ℓ-max ℓ ℓ') where
    field
      terminal : Terminal C
      binProducts : BinProducts C
      equalizers : Equalizers C

  -- finite colimits are given by an initial object, binary coproducts and coequalizers
  record FinitelyCocomplete : Type (ℓ-max ℓ ℓ') where
    field
      initial : Initial C
      binCoproducts : BinCoproducts C
      coequalizers : Coequalizers C

module _ {C : Category ℓ ℓ'} where

  open Category C

  -- the pullback of s₁ and s₂ is the equalizer of π₁ ⋆ s₁ and π₂ ⋆ s₂
  module _ (fc : FinitelyComplete C) where

    open FinitelyComplete fc
    open Pullback

    FinitelyComplete→Pullbacks : Pullbacks C
    FinitelyComplete→Pullbacks (cospan l m r s₁ s₂) = pb
      where
        module P = BinProduct (binProducts l r)
        module E = Equalizer (equalizers (P.binProdPr₁ ⋆ s₁) (P.binProdPr₂ ⋆ s₂))

        pb : Pullback C (cospan l m r s₁ s₂)
        pb .pbOb = E.eqOb
        pb .pbPr₁ = E.eqIncl ⋆ P.binProdPr₁
        pb .pbPr₂ = E.eqIncl ⋆ P.binProdPr₂
        pb .pbCommutes = ⋆Assoc _ _ _ ∙ E.eqCommutes ∙ sym (⋆Assoc _ _ _)
        pb .univProp {d} h k H =
          (E.equalizerArrow hk Hhk ,
           sym P.binProdArrowPr₁ ∙ cong (_⋆ P.binProdPr₁) (E.equalizerArrowIncl hk Hhk)
             ∙ ⋆Assoc _ _ _ ,
           sym P.binProdArrowPr₂ ∙ cong (_⋆ P.binProdPr₂) (E.equalizerArrowIncl hk Hhk)
             ∙ ⋆Assoc _ _ _) ,
          λ (u , p , q) → Σ≡Prop (λ _ → isProp× (isSetHom _ _) (isSetHom _ _))
            (E.equalizerArrowUnique
              (P.binProdArrowUnique (⋆Assoc _ _ _ ∙ sym p) (⋆Assoc _ _ _ ∙ sym q)))
          where
            hk : C [ d , P.binProdOb ]
            hk = P.binProdArrow h k

            Hhk : hk ⋆ (P.binProdPr₁ ⋆ s₁) ≡ hk ⋆ (P.binProdPr₂ ⋆ s₂)
            Hhk = sym (⋆Assoc _ _ _) ∙ cong (_⋆ s₁) P.binProdArrowPr₁ ∙ H
                ∙ cong (_⋆ s₂) (sym P.binProdArrowPr₂) ∙ ⋆Assoc _ _ _

  -- the pushout of s₁ and s₂ is the coequalizer of s₁ ⋆ ι₁ and s₂ ⋆ ι₂
  module _ (fc : FinitelyCocomplete C) where

    open FinitelyCocomplete fc
    open Pushout

    FinitelyCocomplete→Pushouts : Pushouts C
    FinitelyCocomplete→Pushouts (span l m r s₁ s₂) = po
      where
        module S = BinCoproduct (binCoproducts l r)
        module Q = Coequalizer (coequalizers (s₁ ⋆ S.binCoprodInj₁) (s₂ ⋆ S.binCoprodInj₂))

        po : Pushout C (span l m r s₁ s₂)
        po .poOb = Q.coeqOb
        po .poInj₁ = S.binCoprodInj₁ ⋆ Q.coeqProj
        po .poInj₂ = S.binCoprodInj₂ ⋆ Q.coeqProj
        po .poCommutes = sym (⋆Assoc _ _ _) ∙ Q.coeqCommutes ∙ ⋆Assoc _ _ _
        po .univProp {d} h k H =
          (Q.coequalizerArrow hk Hhk ,
           sym hk₁ ∙ cong (S.binCoprodInj₁ ⋆_) (Q.coequalizerArrowProj hk Hhk)
             ∙ sym (⋆Assoc _ _ _) ,
           sym hk₂ ∙ cong (S.binCoprodInj₂ ⋆_) (Q.coequalizerArrowProj hk Hhk)
             ∙ sym (⋆Assoc _ _ _)) ,
          λ (u , p , q) → Σ≡Prop (λ _ → isProp× (isSetHom _ _) (isSetHom _ _))
            (Q.coequalizerArrowUnique
              (cong fst (S.univProp h k .snd
                (Q.coeqProj ⋆ u , sym (⋆Assoc _ _ _) ∙ sym p , sym (⋆Assoc _ _ _) ∙ sym q))))
          where
            hk : C [ S.binCoprodOb , d ]
            hk = S.univProp h k .fst .fst

            hk₁ : S.binCoprodInj₁ ⋆ hk ≡ h
            hk₁ = S.univProp h k .fst .snd .fst

            hk₂ : S.binCoprodInj₂ ⋆ hk ≡ k
            hk₂ = S.univProp h k .fst .snd .snd

            Hhk : (s₁ ⋆ S.binCoprodInj₁) ⋆ hk ≡ (s₂ ⋆ S.binCoprodInj₂) ⋆ hk
            Hhk = ⋆Assoc _ _ _ ∙ cong (s₁ ⋆_) hk₁ ∙ H ∙ cong (s₂ ⋆_) (sym hk₂) ∙ sym (⋆Assoc _ _ _)
