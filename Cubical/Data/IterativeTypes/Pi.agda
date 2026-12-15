-- This module provides Π-types in Vⁿ, encoding a function as the set of the pairs in its graph,
-- i.e. Lemma 12 and part of Proposition 35 of https://doi.org/10.1016/j.apal.2025.103662.
module Cubical.Data.IterativeTypes.Pi where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding
open import Cubical.Functions.Fibration
open import Cubical.Functions.FunExtEquiv
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Sigma

open import Cubical.Data.IterativeTypes.Base
open import Cubical.Data.IterativeTypes.OrderedPair
open import Cubical.Data.IterativeTypes.Sigma

private
  variable
    ℓ ℓ' : Level
    n : ℕ

private
  fiberPairMapIso : {A : Type ℓ} {X Y : Type ℓ'} (f : A → X) (g : A → Y) (x : X) (y : Y)
                  → Iso (fiber (λ a → f a , g a) (x , y)) (Σ[ u ∈ fiber f x ] g (u .fst) ≡ y)
  fiberPairMapIso f g x y .Iso.fun (a , p) = (a , cong fst p) , cong snd p
  fiberPairMapIso f g x y .Iso.inv ((a , q) , r) = a , ≡-× q r
  fiberPairMapIso f g x y .Iso.sec _ = refl
  fiberPairMapIso f g x y .Iso.ret _ = refl

  isContrΣ≃Id : (A : Type ℓ) → isContr (Σ[ e ∈ A ≃ A ] ((x : A) → x ≡ equivFun e x))
  isContrΣ≃Id A .fst = idEquiv A , λ _ → refl
  isContrΣ≃Id A .snd =
    isContr→isProp
      (isOfHLevelRespectEquiv 0
        (Σ-cong-equiv-snd λ e → invEquiv (Σ≡PropEquiv isPropIsEquiv) ∙ₑ invEquiv funExtEquiv)
        (isContrSingl (idEquiv A)))
      _

module _ (a : V[ n ] {ℓ}) (b : Elⁿ a → V[ n ] {ℓ}) where
  private
    Π-El : Type ℓ
    Π-El = (i : Elⁿ a) → Elⁿ (b i)

    -- the element map of Σⁿ a b
    pairs : Σ (Elⁿ a) (Elⁿ ∘ b) → V[ n ] {ℓ}
    pairs w = ⟨ elementsⁿ a (w .fst) , elementsⁿ (b (w .fst)) (w .snd) ⟩ⁿ

    sectionFib : Π-El → Fibration (Σ (Elⁿ a) (Elⁿ ∘ b)) ℓ
    sectionFib φ = Elⁿ a , λ i → i , φ i

    graphFib : Π-El → Fibration (V[ n ] {ℓ}) ℓ
    graphFib φ = postCompFibration pairs (sectionFib φ)

  private opaque
    isOfHLevelFunGraphElements : (φ : Π-El)
      → isOfHLevelFun (suc n) (λ i → ⟨ elementsⁿ a i , elementsⁿ (b i) (φ i) ⟩ⁿ)
    isOfHLevelFunGraphElements φ =
      isOfHLevelFunComp (suc n) (isEmbedding→isOfHLevelFun n isEmbedding⟨⟩ⁿ)
        λ (x , y) → isOfHLevelRetractFromIso (suc n) (fiberPairMapIso _ _ x y)
          (isOfHLevelΣ (suc n) (isOfHLevelFunElementsⁿ a x) λ _ → isOfHLevelVⁿ n _ y)

  private
    toP : Π-El → P[ n ] (V[ n ] {ℓ}) ℓ
    toP φ = graphFib φ , isOfHLevelFunGraphElements φ

  -- the graph of a function, as an element of Vⁿ

  graphⁿ : Π-El → V[ n ] {ℓ}
  graphⁿ φ = supⁿ (toP φ)

  -- graphⁿ is (n-1)-truncated (Lemma 12): it factors as the embedding sectionFib,
  -- post-composition with the (n-1)-truncated map pairs, and the equivalence supⁿ

  private
    sectionFib≡sectionFib : (φ ψ : Π-El) → (sectionFib φ ≡ sectionFib ψ) ≃ (φ ≡ ψ)
    sectionFib≡sectionFib φ ψ =
      Fibration≡≃≡Equiv (sectionFib φ) (sectionFib ψ)
      ∙ₑ Σ-cong-equiv-snd (λ e → invEquiv funExtEquiv ∙ₑ equivΠCod λ i → invEquiv ΣPathP≃PathPΣ)
      ∙ₑ Σ-cong-equiv-snd (λ e → Σ-Π-≃)
      ∙ₑ invEquiv Σ-assoc-≃
      ∙ₑ Σ-contractFst (isContrΣ≃Id (Elⁿ a))
      ∙ₑ funExtEquiv

    isOfHLevelFunToP : isOfHLevelFun (suc n) toP
    isOfHLevelFunToP =
      isOfHLevelFunRightFactor (suc n)
        (EmbeddingΣProp (λ F → isPropIsOfHLevelFun (suc n) (F .snd)) .snd)
        (isOfHLevelFunComp (suc n)
          (λ G → isOfHLevelRespectEquiv (suc n) (invEquiv (fiberPostCompFibration≃ pairs G))
            (isOfHLevelΠ (suc n) λ y → isOfHLevelFunΣElements a b (G .snd y)))
          (isEmbedding→isOfHLevelFun n (pathsEquiv→isEmbedding sectionFib≡sectionFib)))

  opaque
    isOfHLevelFunGraphⁿ : isOfHLevelFun (suc n) graphⁿ
    isOfHLevelFunGraphⁿ =
      isOfHLevelFunComp (suc n)
        (isEmbedding→isOfHLevelFun n (isEquiv→isEmbedding (isoToIsEquiv (invIso Iso-Vⁿ-Pⁿ))))
        isOfHLevelFunToP

Πⁿ : (a : V[ n ] {ℓ}) → (Elⁿ a → V[ n ] {ℓ}) → V[ n ] {ℓ}
Πⁿ a b = supⁿ ((((i : Elⁿ a) → Elⁿ (b i)) , graphⁿ a b) , isOfHLevelFunGraphⁿ a b)

ElⁿΠⁿIsΠ : (a : V[ n ] {ℓ}) (b : Elⁿ a → V[ n ] {ℓ}) → Elⁿ (Πⁿ a b) ≡ ((i : Elⁿ a) → Elⁿ (b i))
ElⁿΠⁿIsΠ a b = refl

_→ⁿ_ : V[ n ] {ℓ} → V[ n ] {ℓ} → V[ n ] {ℓ}
a →ⁿ b = Πⁿ a λ _ → b

Elⁿ→ⁿIs→ : (a b : V[ n ] {ℓ}) → Elⁿ (a →ⁿ b) ≡ (Elⁿ a → Elⁿ b)
Elⁿ→ⁿIs→ a b = refl
