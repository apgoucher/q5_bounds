import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstUse
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflProp
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflAtom

/-! # Bound variables and logical constants in simultaneous substitution -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Subst
open Row.Rejection Rejection.Probe Rejection.Probe.Logic.Special
open Rejection.Probe.Logic.Special.Alignment (bound atBound payload Application same sameMap sameIntro sameUse
  Atomic paired linkage)
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
variable {N V h w j' i' : Fin n}

open private Alignment.constantTo from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflProp

theorem partsOf (a : Pf Γ (aligned U T N V z s t) 0) :
    Pf Γ (.mem s U) 48 ∧ Pf Γ (.mem t U) 72 ∧ Pf Γ (bound T s t z) 72 := by
  have p := MP.parts a ((alignedSize ..).trans (by decide))
  have q := MP.parts p.2.1 p.2.2.2
  have r := MP.parts q.2.1 q.2.2.2
  exact ⟨q.1,r.1,r.2.1⟩

theorem stepBound (lt : Pf Γ (.mem i z) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (compare false U T D N V z a a) 180 := by
  refine compareIntro (d:=170) ?_
  intro m Δ g e s t h
  exact pad (atBound (partsOf h).2.2 (carry e lt) (MP.numMap e na) (MP.Tag.mapTag e tag)) (by decide)

theorem stepConstant (v : Bool) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (nh : Pf Γ (number h) 512) (ni : Pf Γ (number i) 512)
    (label : Pf Γ (numeralF h (if v then 1 else 0)) 0) (outer : Pf Γ (pairF h i a) 0)
    (zero : Pf Γ (numeralF i 0) 0) :
    Pf Γ (compare true U T D N V z a a) (2^232+2400) := by
  refine compareIntro (d:=2^232+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := partsOf u
  have p := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  have q := Gate.constantShort (D:=g D) v (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e na) (MP.numMap e nh) (MP.numMap e ni) (mapLit e label) (mapPair e outer)
    (mapLit e zero)
  exact pad ((Alignment.constantTo p q).andI (Alignment.constantTo q p)
    (fit (by simp only [depth_and,depth,satDepth];decide))) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Unary.Subst
end
