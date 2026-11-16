-- This module provides the code for the iterative multisets over the universe of iterative
-- sets, i.e. the well-founded trees branching over the elements of ℓ-small iterative sets

module Cubical.Data.IterativeSets.Universes.Multisets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Empty as ⊥ using (⊥*)
open import Cubical.Data.Unit using (Unit*)
open import Cubical.Data.W.W using (W ; sup-W ; getShape)
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.IterativeMultisets.Base using (V∞ ; sup-∞)
open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Empty
open import Cubical.Data.IterativeSets.Unit
open import Cubical.Data.IterativeSets.Singleton.Base
open import Cubical.Data.IterativeSets.Singleton.Properties
open import Cubical.Data.IterativeSets.Universes
open import Cubical.Data.IterativeSets.W

private
  variable
    ℓ : Level

multiset⁰ : V⁰ {ℓ-suc ℓ}
multiset⁰ {ℓ} = W⁰ universe⁰ (lift-V⁰ (ℓ-suc ℓ))

El⁰multiset⁰IsW : El⁰ (multiset⁰ {ℓ}) ≡ W (V⁰ {ℓ}) (λ x → El⁰ (lift-V⁰ (ℓ-suc ℓ) x))
El⁰multiset⁰IsW = refl

-- these trees lie between the iterative sets and the iterative multisets

toV∞ : El⁰ (multiset⁰ {ℓ}) → V∞ {ℓ}
toV∞ {ℓ} (sup-W x f) = sup-∞ (El⁰ x) (λ a → toV∞ (f (liftEl⁰ (ℓ-suc ℓ) x a)))

private
  fromIterativeSet : (x : V∞ {ℓ}) → isIterativeSet x → El⁰ (multiset⁰ {ℓ})
  fromIterativeSet (sup-∞ A α) its =
    sup-W (sup-∞ A α , its) (λ a → fromIterativeSet (α (a .lower)) (its .snd (a .lower)))

  toV∞-fromIterativeSet : (x : V∞ {ℓ}) (its : isIterativeSet x)
                        → toV∞ (fromIterativeSet x its) ≡ x
  toV∞-fromIterativeSet (sup-∞ A α) its =
    cong (sup-∞ A) (funExt (λ a → toV∞-fromIterativeSet (α a) (its .snd a)))

fromV⁰ : V⁰ {ℓ} → El⁰ (multiset⁰ {ℓ})
fromV⁰ x = fromIterativeSet (x .fst) (x .snd)

toV∞-fromV⁰ : (x : V⁰ {ℓ}) → toV∞ (fromV⁰ x) ≡ x .fst
toV∞-fromV⁰ x = toV∞-fromIterativeSet (x .fst) (x .snd)

-- but they are not multisets, as distinct codes for the same index type give distinct trees

¬toV∞-inj : ¬ ((u v : El⁰ (multiset⁰ {ℓ})) → toV∞ u ≡ toV∞ v → u ≡ v)
¬toV∞-inj {ℓ} inj = unit⁰≢empty⁰ (equivFun singleton⁰-is-singleton empty⁰∈)
  where
    leaf : El⁰ (multiset⁰ {ℓ})
    leaf = sup-W empty⁰ (λ a → ⊥.rec (a .lower .lower))

    u v : El⁰ (multiset⁰ {ℓ})
    u = sup-W unit⁰ (λ _ → leaf)
    v = sup-W (singleton⁰ unit⁰) (λ _ → leaf)

    empty⁰∈ : empty⁰ ∈⁰ singleton⁰ unit⁰
    empty⁰∈ = subst (empty⁰ ∈⁰_) (cong getShape (inj u v refl))
                    (invEq unit⁰-is-singleton-empty⁰ refl)
