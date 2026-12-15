-- Finite limits and colimits in the category of sets

module Cubical.Categories.Instances.Sets.FiniteLimits where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels

open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit* ; isSetUnit* ; isContrUnit*)
open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Empty.Properties using (isContrΠ⊥*)
open import Cubical.Data.Sum as ⊎

open import Cubical.HITs.SetQuotients as SQ using (_/_ ; [_] ; eq/ ; squash/)

open import Cubical.Categories.Category
open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Terminal
open import Cubical.Categories.Limits.Initial
open import Cubical.Categories.Limits.BinProduct
open import Cubical.Categories.Limits.BinCoproduct
open import Cubical.Categories.Limits.Equalizer
open import Cubical.Categories.Limits.Coequalizer
open import Cubical.Categories.Limits.Pushout
open import Cubical.Categories.Limits.Finite

private
  variable
    ℓ : Level

open BinProduct
open BinCoproduct
open Equalizer
open Coequalizer
open Pushout
open FinitelyComplete
open FinitelyCocomplete

TerminalSET : Terminal (SET ℓ)
TerminalSET = (Unit* , isSetUnit*) , λ _ → isContrΠ λ _ → isContrUnit*

InitialSET : Initial (SET ℓ)
InitialSET = (⊥* , isProp→isSet ⊥.isProp⊥*) , λ _ → isContrΠ⊥*

BinProductsSET : BinProducts (SET ℓ)
BinProductsSET A B .binProdOb = (A .fst × B .fst) , isSet× (A .snd) (B .snd)
BinProductsSET A B .binProdPr₁ = fst
BinProductsSET A B .binProdPr₂ = snd
BinProductsSET A B .univProp f g =
  ((λ c → f c , g c) , refl , refl) ,
  λ (h , p , q) → Σ≡Prop (λ _ → isProp× (isSet→ (A .snd) _ _) (isSet→ (B .snd) _ _))
    λ i c → p (~ i) c , q (~ i) c

BinCoproductsSET : BinCoproducts (SET ℓ)
BinCoproductsSET A B .binCoprodOb = (A .fst ⊎ B .fst) , isSet⊎ (A .snd) (B .snd)
BinCoproductsSET A B .binCoprodInj₁ = inl
BinCoproductsSET A B .binCoprodInj₂ = inr
BinCoproductsSET A B .univProp {z = Z} f₁ f₂ =
  (⊎.rec f₁ f₂ , refl , refl) ,
  λ (f , p , q) → Σ≡Prop (λ _ → isProp× (isSet→ (Z .snd) _ _) (isSet→ (Z .snd) _ _))
    (funExt (⊎.elim (λ a i → p (~ i) a) (λ b i → q (~ i) b)))

EqualizersSET : Equalizers (SET ℓ)
EqualizersSET {x = A} {y = B} f g .eqOb =
  (Σ[ a ∈ A .fst ] f a ≡ g a) , isSetΣSndProp (A .snd) (λ _ → B .snd _ _)
EqualizersSET f g .eqIncl = fst
EqualizersSET f g .eqCommutes = funExt snd
EqualizersSET {x = A} {y = B} f g .univProp h H =
  ((λ d → h d , funExt⁻ H d) , refl) ,
  λ (h' , p) → Σ≡Prop (λ _ → isSet→ (A .snd) _ _)
    (funExt λ d → Σ≡Prop (λ _ → B .snd _ _) (funExt⁻ p d))

-- coequalizers and pushouts are quotients by the relations below rather than the HIT
-- SetCoequalizer, so that they agree with other quotients by these relations
module _ {A : Type ℓ} {B : Type ℓ} where

  -- relates f a and g a
  coequalizerRel : (f g : A → B) → B → B → Type ℓ
  coequalizerRel f g b b' = Σ[ a ∈ A ] (f a ≡ b) × (g a ≡ b')

  -- relates inl (s₁ m) and inr (s₂ m)
  pushoutRel : {M : Type ℓ} (s₁ : M → A) (s₂ : M → B) → A ⊎ B → A ⊎ B → Type ℓ
  pushoutRel {M} s₁ s₂ u v = Σ[ m ∈ M ] (inl (s₁ m) ≡ u) × (inr (s₂ m) ≡ v)

CoequalizersSET : Coequalizers (SET ℓ)
CoequalizersSET {y = B} f g .coeqOb = (B .fst / coequalizerRel f g) , squash/
CoequalizersSET f g .coeqProj = [_]
CoequalizersSET f g .coeqCommutes = funExt λ a → eq/ _ _ (a , refl , refl)
CoequalizersSET f g .univProp {d = D} h H =
  (SQ.rec (D .snd) h (λ _ _ (a , p , q) → cong h (sym p) ∙ funExt⁻ H a ∙ cong h q) , refl) ,
  λ (h' , p) → Σ≡Prop (λ _ → isSet→ (D .snd) _ _)
    (funExt (SQ.elimProp (λ _ → D .snd _ _) (funExt⁻ p)))

PushoutsSET : Pushouts (SET ℓ)
PushoutsSET (span A M B s₁ s₂) .poOb = ((A .fst ⊎ B .fst) / pushoutRel s₁ s₂) , squash/
PushoutsSET (span A M B s₁ s₂) .poInj₁ a = [ inl a ]
PushoutsSET (span A M B s₁ s₂) .poInj₂ b = [ inr b ]
PushoutsSET (span A M B s₁ s₂) .poCommutes = funExt λ m → eq/ _ _ (m , refl , refl)
PushoutsSET (span A M B s₁ s₂) .univProp {d = D} h k H =
  (SQ.rec (D .snd) (⊎.rec h k)
     (λ _ _ (m , p , q) → cong (⊎.rec h k) (sym p) ∙ funExt⁻ H m ∙ cong (⊎.rec h k) q) ,
   refl , refl) ,
  λ (hk , p , q) → Σ≡Prop (λ _ → isProp× (isSet→ (D .snd) _ _) (isSet→ (D .snd) _ _))
    (funExt (SQ.elimProp (λ _ → D .snd _ _) (⊎.elim (funExt⁻ p) (funExt⁻ q))))

FinitelyCompleteSET : FinitelyComplete (SET ℓ)
FinitelyCompleteSET .terminal = TerminalSET
FinitelyCompleteSET .binProducts = BinProductsSET
FinitelyCompleteSET .equalizers = EqualizersSET

FinitelyCocompleteSET : FinitelyCocomplete (SET ℓ)
FinitelyCocompleteSET .initial = InitialSET
FinitelyCocompleteSET .binCoproducts = BinCoproductsSET
FinitelyCocompleteSET .coequalizers = CoequalizersSET
