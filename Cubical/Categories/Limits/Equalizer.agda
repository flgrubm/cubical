-- Equalizers

module Cubical.Categories.Limits.Equalizer where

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

    isEqualizer : {e : ob} (ι : C [ e , x ]) (H : ι ⋆ f ≡ ι ⋆ g) → Type (ℓ-max ℓ ℓ')
    isEqualizer {e} ι H =
      ∀ {d} (h : C [ d , x ]) (H' : h ⋆ f ≡ h ⋆ g) → ∃![ h' ∈ C [ d , e ] ] h ≡ h' ⋆ ι

    isPropIsEqualizer : {e : ob} (ι : C [ e , x ]) (H : ι ⋆ f ≡ ι ⋆ g)
                      → isProp (isEqualizer ι H)
    isPropIsEqualizer ι H = isPropImplicitΠ λ _ → isPropΠ2 λ _ _ → isPropIsContr

    record Equalizer : Type (ℓ-max ℓ ℓ') where
      field
        eqOb : ob
        eqIncl : C [ eqOb , x ]
        eqCommutes : eqIncl ⋆ f ≡ eqIncl ⋆ g
        univProp : isEqualizer eqIncl eqCommutes

      equalizerArrow : {d : ob} (h : C [ d , x ]) (H : h ⋆ f ≡ h ⋆ g) → C [ d , eqOb ]
      equalizerArrow h H = univProp h H .fst .fst

      equalizerArrowIncl : {d : ob} (h : C [ d , x ]) (H : h ⋆ f ≡ h ⋆ g)
                         → h ≡ equalizerArrow h H ⋆ eqIncl
      equalizerArrowIncl h H = univProp h H .fst .snd

      equalizerArrowUnique : {d : ob} {h : C [ d , x ]} {H : h ⋆ f ≡ h ⋆ g}
                             {eqArrow' : C [ d , eqOb ]} (H' : h ≡ eqArrow' ⋆ eqIncl)
                           → equalizerArrow h H ≡ eqArrow'
      equalizerArrowUnique H' = cong fst (univProp _ _ .snd (_ , H'))

  Equalizers : Type (ℓ-max ℓ ℓ')
  Equalizers = {x y : ob} (f g : C [ x , y ]) → Equalizer f g

  hasEqualizers : Type (ℓ-max ℓ ℓ')
  hasEqualizers = ∥ Equalizers ∥₁
