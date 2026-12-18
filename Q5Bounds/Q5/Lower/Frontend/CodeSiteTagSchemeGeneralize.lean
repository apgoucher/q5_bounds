import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeWrite
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBody

/-! # Generalising a sentence at every live assignment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

theorem generalize (a : Supplied Γ G S Λ)
    (nz : Pf Γ (number z) 512) (nx : Pf Γ (number x) 512) (nh : Pf Γ (number h) 512)
    (tag : Pf Γ (numeralF h 9) 0) (pair : Pf Γ (pairF h x z) 0)
    (child : Pf Γ (valid (S 2) (S 3) x) d) :
    Pf Γ (valid (S 2) (S 3) z) (max d (2^233) + 10000) := by
  refine validIntro (d:=max d (2^233)+9992) ?_
  intro m Δ g e σ live
  let U := g (S 2)
  let D := g (S 3)
  let H := HF.Formula.mem 0 U.succ
  let J := ordered 1 σ.succ.succ 0
  let Ω := H :: Δ.map (rename Fin.succ)
  let Ξ := J :: Ω.map (rename Fin.succ)
  have b := Strong.bind Δ H
  have i := Force.comp b (Strong.bind Ω J)
  have ord : Pf Ξ J 0 := get List.mem_cons_self
  have v : Pf Ξ (.mem 1 U.succ.succ) 0 :=
    Strong.raise J (get (Γ:=Ω) List.mem_cons_self)
  let G₀ := a.ground.map e
  have l := liveStack (h:=1) (x:=σ.succ.succ) (τ:=0) (G₀.map i)
    (pad (carry i live) (by decide)) v ord
  have sub := carry (Force.comp e i) child
  rw [validMap] at sub
  have target : Pf Δ (onStacks U D (g x) σ) (max d 8448 + 16) := by
    apply (validUse sub l).impI.allI.impI.allI.enlarge _ le_rfl
    simp only [price,depth,J,H,satDepth,DecoderLookup.orderedDepth,Strong.K]
    decide
  have u := Gate.universal (D:=D) (a.basis.map e) G₀ (pad live (by decide))
    (MP.numMap e nz) (MP.numMap e nh) (MP.numMap e nx)
    (MP.Tag.mapLit e tag) (MP.Tag.mapPair e pair)
  have cost := onStacksSize (g (S 2)) D (g x) σ
  have p := u.right (fit (by simp only [depth_and,depth,satDepth];omega))
  exact pad (ap p target) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
