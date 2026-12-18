import Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeBound

/-! # One additional Separation instance for the row bounds -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

open Row.Input
open Search.Reflection Search.Reflection.Operation
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
variable {Ξ : List (HF.Formula 5)} {Ω : List (HF.Formula 1)}

structure Facts (Γ : List (HF.Formula n)) : Prop where
  data : Data Γ
  compare : Compare Γ
  left : Unpair.Left Γ
  addInd : AddInd Γ
  ind : Ind Γ
  difference : Difference.Ind Γ

theorem Facts.map (F : Facts Γ) (k : Force.extend f Γ Δ) : Facts Δ :=
  ⟨F.data.map k,closedMap k F.compare,F.left.map k,closedMap k F.addInd,closedMap k F.ind,
    closedMap k F.difference⟩

def rowTheory (n : Nat) := Order.closed n separation :: Difference.rowTheory n

theorem rowDepth (n : Nat) : ∀ p ∈ rowTheory n, depth p ≤ 2^246 := by
  intro p h
  rcases List.mem_cons.mp h with rfl | u
  · rw [Order.closed,depth_rename]
    decide +kernel
  exact Difference.rowDepth n p u

theorem rowFacts (i : ∀ p ∈ rowTheory 5, p ∈ Ξ) : Facts (augmented Ξ) := by
  have j : ∀ p ∈ Difference.rowTheory 5, p ∈ Ξ := fun p h => i p (.tail _ h)
  have a := Difference.rowFacts j
  have u : ∀ p ∈ exchangeTheory 5, p ∈ Ξ := fun p h => j p (.tail _ h)
  have r : Unpair.LeftProof.Ind (augmented Ξ) :=
    .tail _ (u _ (.tail _ (.tail _ List.mem_cons_self)))
  exact ⟨a.data,a.compare,Unpair.LeftProof.derive a.data (exchange u) r a.compare,
    .tail _ (u _ (.tail _ List.mem_cons_self)),.tail _ (i _ List.mem_cons_self),a.ind⟩

theorem fromRow (i : ∀ p ∈ rowTheory 5, p ∈ Ξ) (r : Remaining Ξ) : Row.Shared Ξ :=
  Difference.fromRow (fun p h => i p (.tail _ h)) r

theorem forcedRow (h : Forward.Fixed (site Ω) Force.progressSite)
    (s : ExchangeSeparated Ω)
    (d : Force.Pf (contextAt Ω) (Force.tr Force.progressSite 0 Fin.elim0 Difference.separation) (2^253))
    (c : Force.Pf (contextAt Ω) (Force.tr Force.progressSite 0 Fin.elim0 separation) (2^253)) :
    ∀ u ∈ rowTheory 5, Force.Pf (contextAt Ω)
      (Force.tr Force.progressSite 0 Force.progressSlots u) (2^253) := by
  intro u i
  rcases List.mem_cons.mp i with rfl | i
  · rw [Order.closed,Force.trRename,show Force.progressSlots ∘ Fin.elim0 = Fin.elim0 from
      funext fun j => j.elim0]
    exact c
  exact Difference.forcedRow h s d u i

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
