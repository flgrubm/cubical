-- This module shows that the universes of iterative sets form a cumulative hierarchy of
-- transitive sets, and that neither V⁰ at its own level nor V∞ at any level has a code in V⁰

module Cubical.Data.IterativeSets.Universes.Properties where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Smallness
open import Cubical.Functions.Surjection
open import Cubical.Data.Empty as ⊥ using (isProp⊥)
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetTruncation as ST using (∥_∥₂ ; ∣_∣₂)
open import Cubical.HITs.Replacement using (rep)
open import Cubical.Relation.Nullary using (¬_)

open import Cubical.Data.IterativeMultisets.Base using (V∞)
open import Cubical.Data.IterativeMultisets.Universes using (¬isSetV∞)
open import Cubical.Data.IterativeSets.Base
open import Cubical.Data.IterativeSets.Universes
open import Cubical.Data.IterativeSets.Retract

private
  variable
    ℓ ℓ' : Level

-- the hierarchy of universes

universe⁰-∈⁰-universe⁰ : lift-V⁰ (ℓ-suc (ℓ-suc ℓ)) (universe⁰ {ℓ}) ∈⁰ universe⁰ {ℓ-suc ℓ}
universe⁰-∈⁰-universe⁰ = universe⁰ , refl

∈⁰-lift-V⁰→∈⁰-universe⁰ : (x : V⁰ {ℓ}) {z : V⁰ {ℓ-suc ℓ}}
                        → z ∈⁰ lift-V⁰ (ℓ-suc ℓ) x → z ∈⁰ universe⁰
∈⁰-lift-V⁰→∈⁰-universe⁰ {ℓ} x (a , p) .fst = elements x (lowerEl⁰ (ℓ-suc ℓ) x a)
∈⁰-lift-V⁰→∈⁰-universe⁰ {ℓ} x (a , p) .snd = sym (elements-lift-V⁰ (ℓ-suc ℓ) x a) ∙ p

isTransitive-universe⁰ : {y z : V⁰ {ℓ-suc ℓ}} → z ∈⁰ y → y ∈⁰ universe⁰ {ℓ} → z ∈⁰ universe⁰
isTransitive-universe⁰ {z = z} z∈y (x , p) =
  ∈⁰-lift-V⁰→∈⁰-universe⁰ x (subst (z ∈⁰_) (sym p) z∈y)

-- a set of all ℓ-small sets would be an element of itself

¬Surjection-V⁰ : {A : Type ℓ} (f : A → V⁰ {ℓ}) → ¬ isSurjection f
¬Surjection-V⁰ f surj =
  PT.rec isProp⊥ (λ (a , p) → ∈⁰-irrefl (rep a , p)) (surj (replacementV⁰ f))

¬isSmallV⁰ : ¬ is[ ℓ ]Small (V⁰ {ℓ})
¬isSmallV⁰ (A , e) = ¬Surjection-V⁰ (e .fst) (isEquiv→isSurjection (e .snd))

¬El⁰≃V⁰ : (ℓ' : Level) (x : V⁰ {ℓ}) → ¬ (El⁰ x ≃ V⁰ {ℓ-max ℓ ℓ'})
¬El⁰≃V⁰ ℓ' x e = ¬isSmallV⁰ (Lift ℓ' (El⁰ x) , compEquiv (invEquiv LiftEquiv) e)

-- the elements of an iterative set form a set, but the iterative multisets do not

¬El⁰≃V∞ : (x : V⁰ {ℓ}) → ¬ (El⁰ x ≃ V∞ {ℓ'})
¬El⁰≃V∞ x e = ¬isSetV∞ (isOfHLevelRespectEquiv 2 e (isSetEl⁰ x))

-- nor does their set truncation have a code at its own level, as V⁰ is a retract of it

¬Surjection-∥V∞∥₂ : {A : Type ℓ} (f : A → ∥ V∞ {ℓ} ∥₂) → ¬ isSurjection f
¬Surjection-∥V∞∥₂ f surj = ¬Surjection-V⁰ _ (compSurjection (f , surj) toV⁰↠ .snd)
  where
    toV⁰↠ : ∥ V∞ ∥₂ ↠ V⁰
    toV⁰↠ .fst = ST.rec isSetV⁰ toV⁰
    toV⁰↠ .snd = section→isSurjection {g = λ x → ∣ x .fst ∣₂} toV⁰-fst
