-- The category of sets is locally cartesian closed

module Cubical.Categories.Instances.Sets.LocallyCartesianClosed where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels

open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Instances.Sets.FiniteLimits
open import Cubical.Categories.Instances.Slice.Base
open import Cubical.Categories.Instances.Slice.Limits
open import Cubical.Categories.Exponentials
open import Cubical.Categories.CartesianClosed

private
  variable
    ℓ : Level

open Category
open SliceHom

-- families of maps between the fibers of two functions into a set are equal when they agree on
-- the elements of the fibers
fiberMaps≡ : {A X Y : Type ℓ} (isSetA : isSet A) (f : X → A) (g : Y → A) {i i' : A} (e : i ≡ i')
             {φ : fiber f i → fiber g i} {ψ : fiber f i' → fiber g i'}
           → ((x : X) (r : f x ≡ i) (r' : f x ≡ i') → φ (x , r) .fst ≡ ψ (x , r') .fst)
           → Path (Σ[ i ∈ A ] (fiber f i → fiber g i)) (i , φ) (i' , ψ)
fiberMaps≡ isSetA f g {i} =
  J (λ i' _ → {φ : fiber f i → fiber g i} {ψ : fiber f i' → fiber g i'}
               → (∀ x r r' → φ (x , r) .fst ≡ ψ (x , r') .fst) → (i , φ) ≡ (i' , ψ))
    λ H → ΣPathP (refl , funExt λ (x , r) → Σ≡Prop (λ _ → isSetA _ _) (H x r r))

module _ (A : hSet ℓ) where

  open Exponential

  -- the exponential consists of the families of maps between the fibers
  ExponentialsSET/ : Exponentials (SliceCat (SET ℓ) A) (BinProductsSlice (SET ℓ) A PullbacksSET)
  ExponentialsSET/ (sliceob {X} f) (sliceob {Y} g) = ex
    where
      ex : Exponential (SliceCat (SET ℓ) A) (BinProductsSlice (SET ℓ) A PullbacksSET) _ _
      ex .expOb = sliceob {S-ob = (Σ[ i ∈ A .fst ] (fiber f i → fiber g i)) ,
        isSetΣ (A .snd) λ i → isSet→ (isSetΣSndProp (Y .snd) λ _ → A .snd _ _)} fst
      ex .expEval = slicehom (λ (((_ , φ) , x) , p) → φ (x , sym p) .fst)
                             (funExt λ (((_ , φ) , x) , p) → φ (x , sym p) .snd)
      ex .univProp {sliceob h} (slicehom F F-comm) =
        (slicehom (λ z → h z , λ (x , q) → F ((z , x) , sym q) , funExt⁻ F-comm ((z , x) , sym q))
                  refl ,
         SliceHom-≡-intro' (SET ℓ) A (funExt λ c → cong F (Σ≡Prop (λ _ → A .snd _ _) refl))) ,
        λ (G , q) → Σ≡Prop (λ _ → isSetHom (SliceCat (SET ℓ) A) _ _)
          (SliceHom-≡-intro' (SET ℓ) A (funExt λ z →
            fiberMaps≡ (A .snd) f g (sym (funExt⁻ (G .S-comm) z)) λ x r r' →
              sym (funExt⁻ (cong S-hom q) ((z , x) , sym r))
              ∙ cong (λ s → G .S-hom z .snd (x , s) .fst) (A .snd _ _ _ r')))

  open CartesianClosed

  CartesianClosedSET/ : CartesianClosed (SliceCat (SET ℓ) A)
  CartesianClosedSET/ .terminal = TerminalSlice (SET ℓ) A
  CartesianClosedSET/ .binProducts = BinProductsSlice (SET ℓ) A PullbacksSET
  CartesianClosedSET/ .exponentials = ExponentialsSET/

open LocallyCartesianClosed

LocallyCartesianClosedSET : LocallyCartesianClosed (SET ℓ)
LocallyCartesianClosedSET .terminal = TerminalSET
LocallyCartesianClosedSET .slices = CartesianClosedSET/
