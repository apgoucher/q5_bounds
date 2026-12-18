import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryAll

/-! # The existential clause on the internal assignment stack

The two inner witnesses are the selected object and its actual stack
extension. The formula code is determined before these are chosen.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MP.Witness.Reach (Base)
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry fit)
open HistoryAgreement.Graph (Ground formulaView formulaViewDepth)
open MP (sat satDepth satMap Move)
open private Line.rename_or Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  Line.rename_num Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {U D a b c i j x y u v t σ z : Fin n}

open private Rejection.guarded Rejection.skip Rejection.select
  from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderAll
open Propositional (law)
open DecoderArithmetic (Build done)

def atSomeStack (U D x σ : Fin n) : HF.Formula n :=
  ex (andF (.mem 0 U.succ)
    (ex (andF (VonNeumannArithmetic.ordered 1 σ.succ.succ 0)
      (sat U.succ.succ D.succ.succ x.succ.succ 0))))

theorem atSomeStackMap (f : Fin n → Fin m) (U D x σ : Fin n) :
    rename f (atSomeStack U D x σ) = atSomeStack (f U) (f D) (f x) (f σ) := by
  simp only [atSomeStack,Line.rename_ex,Line.rename_and,rename,satMap,Order.renameOrdered]
  rfl

theorem atSomeStackSize (U D x σ : Fin n) : depth (atSomeStack U D x σ) ≤ 500 := by
  simp only [atSomeStack,depth_ex,depth_and,satDepth,DecoderLookup.orderedDepth,depth]
  decide

def someCase (U D a σ : Fin n) :=
  ex (andF (andF (.mem 0 a.succ) (rename (three D.succ a.succ 0) decoder.some))
    (atSomeStack U.succ D.succ 0 σ.succ))

theorem fromSome (C : MP.Context Γ U) (tag : Pf Γ (numeralF t 10) 0)
    (outer : Pf Γ (pairF t x a) 0) :
    Move Γ (formulaView U D a σ) (atSomeStack U D x σ) (2^226) := by
  have L := Label.ofPair C (pad tag (by decide)) (pad outer (by decide)) (by decide)
  have branch : Move Γ (someCase U D a σ) (atSomeStack U D x σ) (2^225+6400+54) := by
    unfold someCase
    apply Move.eliminate
    rw [atSomeStackMap]
    have h : Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) :=
      fun _ i => List.mem_map_of_mem i
    have b := matchOne (k:=10) (C.map h) (MP.Tag.mapPair h outer) (by decide)
      (atSomeStack 0 1 2 3) (atSomeStackSize ..) D.succ 0 σ.succ
    rw [atSomeStackMap,atSomeStackMap] at b
    exact b
  unfold formulaView
  exact selectMoves (L.atomCase (by decide))
    (Move.eliminate (L.fresh.oneCase 4 (by decide) (by decide)))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 5 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 6 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 7 (by decide) (by decide))))
    (Move.eliminate (Move.eliminate (L.fresh.fresh.pairCase 8 (by decide) (by decide))))
    (Move.eliminate (L.fresh.oneCase 9 (by decide) (by decide))) branch (by decide)

theorem someInto (A : Base Γ) (live : Pf Γ (.mem σ U) 8192)
    (nx : Pf Γ (number x) 512) (tag : Pf Γ (numeralF t 10) 0)
    (outer : Pf Γ (pairF t x a) 0) (body : Pf Γ (atSomeStack U D x σ) 0) :
    Pf Γ (formulaView U D a σ) (2^229) := by
  have b := belowTagged A 9 (by decide) nx tag outer
  have h : Pf Γ (rename (three D a x) decoder.some) 36 := by
    change Pf Γ (rename (three D a x) (unaryF 10)) 36
    rw [MP.Tag.unaryEq]
    exact taggedAt (by decide) tag outer
  have w : Build Γ (someCase U D a σ) K (max (max (2^228) 36+24) 0+24+12) := by
    unfold someCase
    apply Build.one x
    rw [Line.rename_and,Line.rename_and,rename,Line.rename_comp,SetArithmetic.three_map,atSomeStackMap]
    exact ((done b).and (done h)).and (done body)
  have r : depth (someCase U D a σ) ≤ 4000 := by
    have m : depth decoder.some ≤ 500 := by decide +kernel
    have j := atSomeStackSize U.succ D.succ 0 σ.succ
    simp only [someCase,depth_ex,depth_and,depth_rename,depth]
    omega
  have u : Pf Γ (someCase U D a σ) (2^228+72) := pad (w (fit r)) (by decide)
  refine pad (Rejection.guarded (d:=2^228+72+112) live ?_ (formulaViewDepth U D a σ))
    (by decide)
  exact Rejection.skip (Rejection.skip (Rejection.skip (Rejection.skip
    (Rejection.skip (Rejection.skip (Rejection.skip (fun _ => u)))))))

theorem existentialShort (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 10) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (atSomeStack U D x σ)) (2^232+2048) := by
  let Q := atSomeStack U D x σ
  refine lawOfViewShort G na ((atSomeStackSize ..).trans (by decide))
    (fromSome (baseContext A G) tag outer) ?_
  exact pad (someInto (D:=D) (A.map (Force.addContext Γ Q)) (extra Q live)
    (extra Q nx) (extra Q tag) (extra Q outer) (get List.mem_cons_self)) (by decide)

theorem existential (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 512) (_nt : Pf Γ (number t) 512) (nx : Pf Γ (number x) 512)
    (tag : Pf Γ (numeralF t 10) 0) (outer : Pf Γ (pairF t x a) 0) :
    Pf Γ (law (sat U D a σ) (atSomeStack U D x σ)) (2^233) :=
  Strong.pad (existentialShort A G live na _nt nx tag outer) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
