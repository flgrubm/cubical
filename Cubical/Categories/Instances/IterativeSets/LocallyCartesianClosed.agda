-- This module provides that 𝒱 is locally cartesian closed and that El⁰F is a locally cartesian
-- closed functor, i.e. Proposition 40 and Corollary 41 of https://doi.org/10.1017/S0960129524000288

module Cubical.Categories.Instances.IterativeSets.LocallyCartesianClosed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.LocallyCartesianClosed
open import Cubical.Categories.Instances.Slice.Base
open import Cubical.Categories.Instances.Slice.Functor using (_F/_)
open import Cubical.Categories.Exponentials
open import Cubical.Categories.CartesianClosed
open import Cubical.Categories.CartesianClosed.Functor

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Pi
open import Cubical.Data.IterativeSets.Fiber

open import Cubical.Categories.Instances.IterativeSets.Base
open import Cubical.Categories.Instances.IterativeSets.Limits
open import Cubical.Categories.Instances.IterativeSets.Slice

private
  variable
    ℓ : Level

open Category
open SliceHom
open isIso

module _ (a : V⁰ {ℓ}) where

  private
    -- families of maps from the fibers of f to those of g, the exponential g ^ f
    exp⁰ : (x y : V⁰ {ℓ}) → (El⁰ x → El⁰ a) → (El⁰ y → El⁰ a) → V⁰ {ℓ}
    exp⁰ x y f g = Σ⁰ a λ i → fiber⁰ {x = x} {y = a} f i →⁰ fiber⁰ {x = y} {y = a} g i

  open Exponential

  Exponentials𝒱/ : Exponentials (SliceCat 𝒱 a) (BinProducts𝒱/ a)
  Exponentials𝒱/ (sliceob {x} f) (sliceob {y} g) = ex
    where
      ex : Exponential (SliceCat 𝒱 a) (BinProducts𝒱/ a) _ _
      ex .expOb = sliceob {S-ob = exp⁰ x y f g} fst
      ex .expEval = slicehom (λ (((_ , φ) , b) , p) → φ (b , sym p) .fst)
                          (funExt λ (((_ , φ) , b) , p) → φ (b , sym p) .snd)
      ex .univProp {sliceob {z} h} (slicehom F F-comm) =
        (slicehom (λ w → h w , λ (b , q) → F ((w , b) , sym q) , funExt⁻ F-comm ((w , b) , sym q))
                  refl ,
         SliceHom-≡-intro' 𝒱 a (funExt λ c → cong F (Σ≡Prop (λ _ → isSetEl⁰ a _ _) refl))) ,
        λ (G , q) → Σ≡Prop (λ _ → isSetHom (SliceCat 𝒱 a) _ _)
          (SliceHom-≡-intro' 𝒱 a (funExt λ w →
            fiberMaps≡ (isSetEl⁰ a) f g (sym (funExt⁻ (G .S-comm) w)) λ b r r' →
              sym (funExt⁻ (cong S-hom q) ((w , b) , sym r))
              ∙ cong (λ s → G .S-hom w .snd (b , s) .fst) (isSetEl⁰ a _ _ _ r')))

  open CartesianClosed

  CartesianClosed𝒱/ : CartesianClosed (SliceCat 𝒱 a)
  CartesianClosed𝒱/ .terminal = Terminal𝒱/ a
  CartesianClosed𝒱/ .binProducts = BinProducts𝒱/ a
  CartesianClosed𝒱/ .exponentials = Exponentials𝒱/

open LocallyCartesianClosed

LocallyCartesianClosed𝒱 : LocallyCartesianClosed (𝒱 {ℓ})
LocallyCartesianClosed𝒱 .terminal = Terminal𝒱
LocallyCartesianClosed𝒱 .slices = CartesianClosed𝒱/

-- El⁰F preserves this structure, the comparison maps in the slices being identities on elements
open isCartesianClosedFunctor
open isLocallyCartesianClosedFunctor

module _ (a : V⁰ {ℓ}) where

  isCartesianClosedEl⁰F/ :
    isCartesianClosedFunctor (CartesianClosed𝒱/ a) (CartesianClosedSET/ (El⁰F ⟅ a ⟆)) (El⁰F F/ a)
  isCartesianClosedEl⁰F/ .presTerminal (sliceob f) =
    slicehom f refl , λ (slicehom _ p) → SliceHom-≡-intro' (SET ℓ) (El⁰F ⟅ a ⟆) (sym p)
  isCartesianClosedEl⁰F/ .presBinProducts (sliceob f) (sliceob g) .inv = slicehom (λ c → c) refl
  isCartesianClosedEl⁰F/ .presBinProducts (sliceob f) (sliceob g) .sec =
    SliceHom-≡-intro' (SET ℓ) (El⁰F ⟅ a ⟆) (funExt λ _ → Σ≡Prop (λ _ → isSetEl⁰ a _ _) refl)
  isCartesianClosedEl⁰F/ .presBinProducts (sliceob f) (sliceob g) .ret =
    SliceHom-≡-intro' (SET ℓ) (El⁰F ⟅ a ⟆) (funExt λ _ → Σ≡Prop (λ _ → isSetEl⁰ a _ _) refl)
  isCartesianClosedEl⁰F/ .presExponentials (sliceob f) (sliceob g) .inv = slicehom (λ c → c) refl
  isCartesianClosedEl⁰F/ .presExponentials (sliceob f) (sliceob g) .sec =
    SliceHom-≡-intro' (SET ℓ) (El⁰F ⟅ a ⟆) (funExt λ (i , φ) →
      fiberMaps≡ (isSetEl⁰ a) f g refl λ b r r' → cong (λ s → φ (b , s) .fst) (isSetEl⁰ a _ _ r r'))
  isCartesianClosedEl⁰F/ .presExponentials (sliceob f) (sliceob g) .ret =
    SliceHom-≡-intro' (SET ℓ) (El⁰F ⟅ a ⟆) (funExt λ (i , φ) →
      fiberMaps≡ (isSetEl⁰ a) f g refl λ b r r' → cong (λ s → φ (b , s) .fst) (isSetEl⁰ a _ _ r r'))

isLocallyCartesianClosedEl⁰F :
  isLocallyCartesianClosedFunctor LocallyCartesianClosed𝒱 (LocallyCartesianClosedSET {ℓ}) El⁰F
isLocallyCartesianClosedEl⁰F .presTerminal = isTerminalSETunit⁰
isLocallyCartesianClosedEl⁰F .presSlices = isCartesianClosedEl⁰F/
