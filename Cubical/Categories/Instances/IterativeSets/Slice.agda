-- This module provides finite limits in the slices of 𝒱 and their equivalence to families of sets,
-- i.e. Propositions 39 and 42 of https://doi.org/10.1017/S0960129524000288

module Cubical.Categories.Instances.IterativeSets.Slice where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.Equivalence
open import Cubical.Categories.Instances.Discrete
open import Cubical.Categories.Instances.Functors
open import Cubical.Categories.Instances.Slice.Base
open import Cubical.Categories.Limits.Terminal
open import Cubical.Categories.Limits.BinProduct
open import Cubical.Categories.Limits.Equalizer
open import Cubical.Categories.Limits.Pullback
open import Cubical.Categories.Limits.Finite

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Sigma
open import Cubical.Data.IterativeSets.Fiber

open import Cubical.Categories.Instances.IterativeSets.Base
open import Cubical.Categories.Instances.IterativeSets.Limits

private
  variable
    ℓ : Level

open Category
open Functor
open NatTrans
open NatIso
open isIso

module _ (a : V⁰ {ℓ}) where

  -- finite limits
  Terminal𝒱/ : Terminal (SliceCat 𝒱 a)
  Terminal𝒱/ .fst = sliceob {S-ob = a} (λ i → i)
  Terminal𝒱/ .snd (sliceob f) =
    slicehom f refl , λ (slicehom _ p) → SliceHom-≡-intro' 𝒱 a (sym p)

  open BinProduct

  BinProducts𝒱/ : BinProducts (SliceCat 𝒱 a)
  BinProducts𝒱/ (sliceob {x} f) (sliceob {y} g) .binProdOb =
    sliceob {S-ob = pullback⁰ x y a f g} λ c → f (c .fst .fst)
  BinProducts𝒱/ (sliceob f) (sliceob g) .binProdPr₁ = slicehom (λ c → c .fst .fst) refl
  BinProducts𝒱/ (sliceob f) (sliceob g) .binProdPr₂ =
    slicehom (λ c → c .fst .snd) (funExt λ c → sym (c .snd))
  BinProducts𝒱/ (sliceob f) (sliceob g) .univProp (slicehom h₁ d₁) (slicehom h₂ d₂) =
    (slicehom (λ c → (h₁ c , h₂ c) , funExt⁻ (d₁ ∙ sym d₂) c) d₁ ,
     SliceHom-≡-intro' 𝒱 a refl , SliceHom-≡-intro' 𝒱 a refl) ,
    λ (u , p , q) → Σ≡Prop
      (λ _ → isProp× (isSetHom (SliceCat 𝒱 a) _ _) (isSetHom (SliceCat 𝒱 a) _ _))
      (SliceHom-≡-intro' 𝒱 a (funExt λ c → Σ≡Prop (λ _ → isSetEl⁰ a _ _)
        (ΣPathP (sym (funExt⁻ (cong S-hom p) c) , sym (funExt⁻ (cong S-hom q) c)))))

  open Pullback

  Pullbacks𝒱/ : Pullbacks (SliceCat 𝒱 a)
  Pullbacks𝒱/ (cospan (sliceob {x} f) (sliceob {z} h) (sliceob {y} g)
                      (slicehom s₁ c₁) (slicehom s₂ c₂)) = pb
    where
      pb : Pullback (SliceCat 𝒱 a) _
      pb .pbOb = sliceob {S-ob = pullback⁰ x y z s₁ s₂} λ c → f (c .fst .fst)
      pb .pbPr₁ = slicehom (λ c → c .fst .fst) refl
      pb .pbPr₂ = slicehom (λ c → c .fst .snd) (funExt λ c →
        sym (funExt⁻ c₂ (c .fst .snd)) ∙∙ cong h (sym (c .snd)) ∙∙ funExt⁻ c₁ (c .fst .fst))
      pb .pbCommutes = SliceHom-≡-intro' 𝒱 a (funExt λ c → c .snd)
      pb .univProp (slicehom h₁ d₁) (slicehom h₂ d₂) H =
        (slicehom (λ c → (h₁ c , h₂ c) , funExt⁻ (cong S-hom H) c) d₁ ,
         SliceHom-≡-intro' 𝒱 a refl , SliceHom-≡-intro' 𝒱 a refl) ,
        λ (u , p , q) → Σ≡Prop
          (λ _ → isProp× (isSetHom (SliceCat 𝒱 a) _ _) (isSetHom (SliceCat 𝒱 a) _ _))
          (SliceHom-≡-intro' 𝒱 a (funExt λ c → Σ≡Prop (λ _ → isSetEl⁰ z _ _)
            (ΣPathP (funExt⁻ (cong S-hom p) c , funExt⁻ (cong S-hom q) c))))

  open Equalizer

  Equalizers𝒱/ : Equalizers (SliceCat 𝒱 a)
  Equalizers𝒱/ {x = sliceob {x} f} {y = sliceob {y} g} (slicehom s₁ _) (slicehom s₂ _) = eq
    where
      eq : Equalizer (SliceCat 𝒱 a) _ _
      eq .eqOb = sliceob {S-ob = equalizer⁰ x y s₁ s₂} λ c → f (c .fst)
      eq .eqIncl = slicehom fst refl
      eq .eqCommutes = SliceHom-≡-intro' 𝒱 a (funExt snd)
      eq .univProp (slicehom h d) H =
        (slicehom (λ c → h c , funExt⁻ (cong S-hom H) c) d , SliceHom-≡-intro' 𝒱 a refl) ,
        λ (u , p) → Σ≡Prop (λ _ → isSetHom (SliceCat 𝒱 a) _ _)
          (SliceHom-≡-intro' 𝒱 a (funExt λ c → Σ≡Prop (λ _ → isSetEl⁰ y _ _)
            (funExt⁻ (cong S-hom p) c)))

  open FinitelyComplete

  FinitelyComplete𝒱/ : FinitelyComplete (SliceCat 𝒱 a)
  FinitelyComplete𝒱/ .terminal = Terminal𝒱/
  FinitelyComplete𝒱/ .binProducts = BinProducts𝒱/
  FinitelyComplete𝒱/ .equalizers = Equalizers𝒱/

  -- slices are families
  DiscreteEl⁰ : Category ℓ ℓ
  DiscreteEl⁰ = DiscreteCategory (El⁰ a , isSet→isGroupoid (isSetEl⁰ a))

  private
    fibersF : (x : V⁰ {ℓ}) → (El⁰ x → El⁰ a) → Functor DiscreteEl⁰ 𝒱
    fibersF x f .F-ob i = fiber⁰ {x = x} {y = a} f i
    fibersF x f .F-hom r (c , q) = c , q ∙ r
    fibersF x f .F-id = funExt λ _ → Σ≡Prop (λ _ → isSetEl⁰ a _ _) refl
    fibersF x f .F-seq _ _ = funExt λ _ → Σ≡Prop (λ _ → isSetEl⁰ a _ _) refl

    Slice→Fam : Functor (SliceCat 𝒱 a) (FUNCTOR DiscreteEl⁰ 𝒱)
    Slice→Fam .F-ob (sliceob {x} f) = fibersF x f
    Slice→Fam .F-hom (slicehom h p) .N-ob _ (c , q) = h c , funExt⁻ p c ∙ q
    Slice→Fam .F-hom (slicehom h p) .N-hom _ =
      funExt λ _ → Σ≡Prop (λ _ → isSetEl⁰ a _ _) refl
    Slice→Fam .F-id =
      makeNatTransPath (funExt λ _ → funExt λ _ → Σ≡Prop (λ _ → isSetEl⁰ a _ _) refl)
    Slice→Fam .F-seq _ _ =
      makeNatTransPath (funExt λ _ → funExt λ _ → Σ≡Prop (λ _ → isSetEl⁰ a _ _) refl)

    Fam→Slice : Functor (FUNCTOR DiscreteEl⁰ 𝒱) (SliceCat 𝒱 a)
    Fam→Slice .F-ob F = sliceob {S-ob = Σ⁰ a (F .F-ob)} fst
    Fam→Slice .F-hom α = slicehom (λ (i , y) → i , α .N-ob i y) refl
    Fam→Slice .F-id = SliceHom-≡-intro' 𝒱 a refl
    Fam→Slice .F-seq _ _ = SliceHom-≡-intro' 𝒱 a refl

    η-Slice : 𝟙⟨ SliceCat 𝒱 a ⟩ ≅ᶜ Fam→Slice ∘F Slice→Fam
    η-Slice .trans .N-ob (sliceob f) = slicehom (λ c → f c , c , refl) refl
    η-Slice .trans .N-hom (slicehom h p) = SliceHom-≡-intro' 𝒱 a (funExt λ c →
      ΣPathP (funExt⁻ p c , ΣPathPProp (λ _ → isSetEl⁰ a _ _) refl))
    η-Slice .nIso (sliceob {x} f) = sliceIso 𝒱 a _ refl isIsoη
      where
        isIsoη : isIso 𝒱 {x = x} {y = Σ⁰ a (fiber⁰ {x = x} {y = a} f)} (λ c → f c , c , refl)
        isIsoη .inv (_ , c , _) = c
        isIsoη .sec = funExt λ (_ , _ , q) → ΣPathP (q , ΣPathPProp (λ _ → isSetEl⁰ a _ _) refl)
        isIsoη .ret = refl

    ε-Slice : Slice→Fam ∘F Fam→Slice ≅ᶜ 𝟙⟨ FUNCTOR DiscreteEl⁰ 𝒱 ⟩
    ε-Slice .trans .N-ob F .N-ob _ ((_ , y) , q) = F .F-hom q y
    ε-Slice .trans .N-ob F .N-hom r = funExt λ ((_ , y) , q) → funExt⁻ (F .F-seq q r) y
    ε-Slice .trans .N-hom {y = G} α = makeNatTransPath (funExt λ _ → funExt λ ((j , y) , q) →
      cong (λ r → G .F-hom r (α .N-ob j y)) (sym (lUnit q)) ∙ funExt⁻ (sym (α .N-hom q)) y)
    ε-Slice .nIso F = FUNCTORIso DiscreteEl⁰ 𝒱 _ isIsoε
      where
        isIsoε : (i : El⁰ a) → isIso 𝒱 (ε-Slice .trans .N-ob F .N-ob i)
        isIsoε i .inv y = (i , y) , refl
        isIsoε i .sec = F .F-id
        isIsoε i .ret = funExt λ ((j , y) , q) →
          J (λ i q → Path (fiber fst i) ((i , F .F-hom q y) , refl) ((j , y) , q))
            (Σ≡Prop (λ _ → isSetEl⁰ a _ _) (ΣPathP (refl , funExt⁻ (F .F-id) y))) q

  -- the slice over a is equivalent to the category of a-indexed families
  Slice≃ᶜFam : SliceCat 𝒱 a ≃ᶜ FUNCTOR DiscreteEl⁰ 𝒱
  Slice≃ᶜFam ._≃ᶜ_.func = Slice→Fam
  Slice≃ᶜFam ._≃ᶜ_.isEquiv = ∣ w ∣₁
    where
      w : WeakInverse Slice→Fam
      w .WeakInverse.invFunc = Fam→Slice
      w .WeakInverse.η = η-Slice
      w .WeakInverse.ε = ε-Slice
