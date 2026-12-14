-- Coequalizers

module Cubical.Categories.Limits.Coequalizer where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.HITs.PropositionalTruncation.Base

open import Cubical.Data.Sigma

open import Cubical.Categories.Category

private
  variable
    ℓ ℓ' : Level

module _ (C : Category ℓ ℓ') where

  open Category C

  module _ {x y : ob} (f g : C [ x , y ]) where

    isCoequalizer : {c : ob} (π : C [ y , c ]) (H : f ⋆ π ≡ g ⋆ π) → Type (ℓ-max ℓ ℓ')
    isCoequalizer {c} π H =
      ∀ {d} (h : C [ y , d ]) (H' : f ⋆ h ≡ g ⋆ h) → ∃![ h' ∈ C [ c , d ] ] h ≡ π ⋆ h'

    isPropIsCoequalizer : {c : ob} (π : C [ y , c ]) (H : f ⋆ π ≡ g ⋆ π)
                        → isProp (isCoequalizer π H)
    isPropIsCoequalizer π H = isPropImplicitΠ λ _ → isPropΠ2 λ _ _ → isPropIsContr

    record Coequalizer : Type (ℓ-max ℓ ℓ') where
      field
        coeqOb : ob
        coeqProj : C [ y , coeqOb ]
        coeqCommutes : f ⋆ coeqProj ≡ g ⋆ coeqProj
        univProp : isCoequalizer coeqProj coeqCommutes

      coequalizerArrow : {d : ob} (h : C [ y , d ]) (H : f ⋆ h ≡ g ⋆ h) → C [ coeqOb , d ]
      coequalizerArrow h H = univProp h H .fst .fst

      coequalizerArrowProj : {d : ob} (h : C [ y , d ]) (H : f ⋆ h ≡ g ⋆ h)
                           → h ≡ coeqProj ⋆ coequalizerArrow h H
      coequalizerArrowProj h H = univProp h H .fst .snd

      coequalizerArrowUnique : {d : ob} {h : C [ y , d ]} {H : f ⋆ h ≡ g ⋆ h}
                               {coeqArrow' : C [ coeqOb , d ]} (H' : h ≡ coeqProj ⋆ coeqArrow')
                             → coequalizerArrow h H ≡ coeqArrow'
      coequalizerArrowUnique H' = cong fst (univProp _ _ .snd (_ , H'))

  Coequalizers : Type (ℓ-max ℓ ℓ')
  Coequalizers = {x y : ob} (f g : C [ x , y ]) → Coequalizer f g

  hasCoequalizers : Type (ℓ-max ℓ ℓ')
  hasCoequalizers = ∥ Coequalizers ∥₁
