-- This module provides the characterisation of the elements of x →⁰ y, i.e. they are exactly
-- the total functional relations from x to y, represented as sets of ordered pairs

module Cubical.Data.IterativeSets.Exponentiation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Functions.Embedding
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation as PT

open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.OrderedPair
open import Cubical.Data.IterativeSets.Pi

private
  variable
    ℓ : Level

-- f consists of ordered pairs from x and y, and is total and functional
isFunction⁰ : (x y f : V⁰ {ℓ}) → Type (ℓ-suc ℓ)
isFunction⁰ {ℓ} x y f =
    ((p : V⁰ {ℓ}) → p ∈⁰ f
      → ∃[ a ∈ V⁰ {ℓ} ] ∃[ b ∈ V⁰ {ℓ} ] (a ∈⁰ x) × (b ∈⁰ y) × (p ≡ ⟨ a , b ⟩⁰))
  × ((a : V⁰ {ℓ}) → a ∈⁰ x → ∃[ b ∈ V⁰ {ℓ} ] (b ∈⁰ y) × (⟨ a , b ⟩⁰ ∈⁰ f))
  × ((a b b' : V⁰ {ℓ}) → ⟨ a , b ⟩⁰ ∈⁰ f → ⟨ a , b' ⟩⁰ ∈⁰ f → b ≡ b')

isPropIsFunction⁰ : (x y f : V⁰ {ℓ}) → isProp (isFunction⁰ x y f)
isPropIsFunction⁰ x y f =
  isProp× (isPropΠ2 λ _ _ → squash₁)
    (isProp× (isPropΠ2 λ _ _ → squash₁)
      (isPropΠ5 λ _ b b' _ _ → isSetV⁰ b b'))

module _ {x y : V⁰ {ℓ}} where
  open Graph {ℓ} {x} {λ _ → y}
  open GraphElements {ℓ} {x} {λ _ → y}

  private
    -- the graph of a function is total and functional
    isFunction⁰-graph⁰ : (Φ : El⁰ x → El⁰ y) → isFunction⁰ x y (graph⁰ Φ)
    isFunction⁰-graph⁰ Φ = pairs , total , functional
      where
        pairs : (p : V⁰ {ℓ}) → p ∈⁰ graph⁰ Φ
              → ∃[ a ∈ V⁰ {ℓ} ] ∃[ b ∈ V⁰ {ℓ} ] (a ∈⁰ x) × (b ∈⁰ y) × (p ≡ ⟨ a , b ⟩⁰)
        pairs p (i , q) =
          ∣ elements x i , ∣ elements y (Φ i) , (i , refl) , (Φ i , refl) , sym q ∣₁ ∣₁

        total : (a : V⁰ {ℓ}) → a ∈⁰ x
              → ∃[ b ∈ V⁰ {ℓ} ] (b ∈⁰ y) × (⟨ a , b ⟩⁰ ∈⁰ graph⁰ Φ)
        total a (i , q) =
          ∣ elements y (Φ i) , (Φ i , refl) , (i , cong (λ a' → ⟨ a' , elements y (Φ i) ⟩⁰) q) ∣₁

        functional : (a b b' : V⁰ {ℓ}) → ⟨ a , b ⟩⁰ ∈⁰ graph⁰ Φ → ⟨ a , b' ⟩⁰ ∈⁰ graph⁰ Φ → b ≡ b'
        functional a b b' (i , q) (j , q') =
          sym (orderedPair⁰≡orderedPair⁰ .fst q .snd) ∙ cong (λ k → elements y (Φ k)) i≡j
            ∙ orderedPair⁰≡orderedPair⁰ .fst q' .snd
          where
            i≡j : i ≡ j
            i≡j = isEmbedding→Inj (isEmbedding-elements x) i j
                    (orderedPair⁰≡orderedPair⁰ .fst q .fst
                      ∙ sym (orderedPair⁰≡orderedPair⁰ .fst q' .fst))

    -- a total functional relation is the graph of a function
    module _ (f : V⁰ {ℓ}) (h : isFunction⁰ x y f) where
      pairs = h .fst
      total = h .snd .fst
      functional = h .snd .snd

      Value : El⁰ x → Type (ℓ-suc ℓ)
      Value i = Σ[ j ∈ El⁰ y ] ⟨ elements x i , elements y j ⟩⁰ ∈⁰ f

      isPropValue : (i : El⁰ x) → isProp (Value i)
      isPropValue i (j , m) (j' , m') =
        Σ≡Prop (λ _ → isProp∈⁰ {x = f})
          (isEmbedding→Inj (isEmbedding-elements y) j j'
            (functional (elements x i) (elements y j) (elements y j') m m'))

      value : (i : El⁰ x) → Value i
      value i = PT.rec (isPropValue i) go (total (elements x i) (i , refl))
        where
          go : Σ[ b ∈ V⁰ {ℓ} ] (b ∈⁰ y) × (⟨ elements x i , b ⟩⁰ ∈⁰ f) → Value i
          go (b , (j , r) , m) = j , subst (λ b' → ⟨ elements x i , b' ⟩⁰ ∈⁰ f) (sym r) m

      fun : El⁰ x → El⁰ y
      fun i = value i .fst

      graph⁰-fun : graph⁰ fun ≡ f
      graph⁰-fun = invEq ≡V⁰-≃-≃V⁰ (⊆f , f⊆)
        where
          ⊆f : (z : V⁰ {ℓ}) → z ∈⁰ graph⁰ fun → z ∈⁰ f
          ⊆f z (i , q) = subst (_∈⁰ f) q (value i .snd)

          f⊆ : (z : V⁰ {ℓ}) → z ∈⁰ f → z ∈⁰ graph⁰ fun
          f⊆ z m = PT.rec (isProp∈⁰ {x = graph⁰ fun} {z = z}) goA (pairs z m)
            where
              goA : Σ[ a ∈ V⁰ {ℓ} ] ∃[ b ∈ V⁰ {ℓ} ] (a ∈⁰ x) × (b ∈⁰ y) × (z ≡ ⟨ a , b ⟩⁰)
                  → z ∈⁰ graph⁰ fun
              goA (a , t) = PT.rec (isProp∈⁰ {x = graph⁰ fun} {z = z}) goB t
                where
                  goB : Σ[ b ∈ V⁰ {ℓ} ] (a ∈⁰ x) × (b ∈⁰ y) × (z ≡ ⟨ a , b ⟩⁰)
                      → z ∈⁰ graph⁰ fun
                  goB (b , (i , r) , _ , zp) =
                    i , cong₂ ⟨_,_⟩⁰ r (functional (elements x i) (elements y (fun i)) b
                                          (value i .snd) mem) ∙ sym zp
                    where
                      mem : ⟨ elements x i , b ⟩⁰ ∈⁰ f
                      mem = subst (_∈⁰ f) (cong (λ a' → ⟨ a' , b ⟩⁰) (sym r))
                                  (subst (_∈⁰ f) zp m)

  ∈→⁰-≃ : (f : V⁰ {ℓ}) → (f ∈⁰ (x →⁰ y)) ≃ isFunction⁰ x y f
  ∈→⁰-≃ f = propBiimpl→Equiv (isProp∈⁰ {x = x →⁰ y} {z = f}) (isPropIsFunction⁰ x y f) fwd bwd
    where
      fwd : f ∈⁰ (x →⁰ y) → isFunction⁰ x y f
      fwd (Φ , p) = subst (isFunction⁰ x y) p (isFunction⁰-graph⁰ Φ)

      bwd : isFunction⁰ x y f → f ∈⁰ (x →⁰ y)
      bwd h = fun f h , graph⁰-fun f h
