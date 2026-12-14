-- Pushouts

module Cubical.Categories.Limits.Pushout where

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

  record Span : Type (ℓ-max ℓ ℓ') where
    constructor span
    field
      l m r : ob
      s₁ : C [ m , l ]
      s₂ : C [ m , r ]

  open Span

  isPushout : (spn : Span) →
    {c : ob} (i₁ : C [ spn .l , c ]) (i₂ : C [ spn .r , c ])
    (H : spn .s₁ ⋆ i₁ ≡ spn .s₂ ⋆ i₂) → Type (ℓ-max ℓ ℓ')
  isPushout spn {c} i₁ i₂ H =
    ∀ {d} (h : C [ spn .l , d ]) (k : C [ spn .r , d ])
          (H' : spn .s₁ ⋆ h ≡ spn .s₂ ⋆ k)
    → ∃![ hk ∈ C [ c , d ] ] (h ≡ i₁ ⋆ hk) × (k ≡ i₂ ⋆ hk)

  isPropIsPushout : (spn : Span) →
    {c : ob} (i₁ : C [ spn .l , c ]) (i₂ : C [ spn .r , c ])
    (H : spn .s₁ ⋆ i₁ ≡ spn .s₂ ⋆ i₂) → isProp (isPushout spn i₁ i₂ H)
  isPropIsPushout spn i₁ i₂ H = isPropImplicitΠ λ _ → isPropΠ3 λ _ _ _ → isPropIsContr

  record Pushout (spn : Span) : Type (ℓ-max ℓ ℓ') where
    field
      poOb : ob
      poInj₁ : C [ spn .l , poOb ]
      poInj₂ : C [ spn .r , poOb ]
      poCommutes : spn .s₁ ⋆ poInj₁ ≡ spn .s₂ ⋆ poInj₂
      univProp : isPushout spn poInj₁ poInj₂ poCommutes

    pushoutArrow :
      {d : ob} (h : C [ spn .l , d ]) (k : C [ spn .r , d ])
      (H : spn .s₁ ⋆ h ≡ spn .s₂ ⋆ k) → C [ poOb , d ]
    pushoutArrow h k H = univProp h k H .fst .fst

    pushoutArrowInj₁ :
      {d : ob} (h : C [ spn .l , d ]) (k : C [ spn .r , d ])
      (H : spn .s₁ ⋆ h ≡ spn .s₂ ⋆ k) → h ≡ poInj₁ ⋆ pushoutArrow h k H
    pushoutArrowInj₁ h k H = univProp h k H .fst .snd .fst

    pushoutArrowInj₂ :
      {d : ob} (h : C [ spn .l , d ]) (k : C [ spn .r , d ])
      (H : spn .s₁ ⋆ h ≡ spn .s₂ ⋆ k) → k ≡ poInj₂ ⋆ pushoutArrow h k H
    pushoutArrowInj₂ h k H = univProp h k H .fst .snd .snd

    pushoutArrowUnique :
      {d : ob} {h : C [ spn .l , d ]} {k : C [ spn .r , d ]}
      {H : spn .s₁ ⋆ h ≡ spn .s₂ ⋆ k} {poArrow' : C [ poOb , d ]}
      (H₁ : h ≡ poInj₁ ⋆ poArrow') (H₂ : k ≡ poInj₂ ⋆ poArrow')
      → pushoutArrow h k H ≡ poArrow'
    pushoutArrowUnique H₁ H₂ = cong fst (univProp _ _ _ .snd (_ , (H₁ , H₂)))

  Pushouts : Type (ℓ-max ℓ ℓ')
  Pushouts = (spn : Span) → Pushout spn

  hasPushouts : Type (ℓ-max ℓ ℓ')
  hasPushouts = ∥ Pushouts ∥₁
