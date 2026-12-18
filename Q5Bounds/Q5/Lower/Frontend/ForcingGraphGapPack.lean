import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapData

/-! # Seven existential introductions in the pure set derivation -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit
open Force (Pf K get ap pad extend carry)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open Source.Forcing.Realize (dcStage)
open Source.Forcing.Realize.Critical (stageDepth)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R L : Fin n}
  {P : HF.Formula 1} {p q : HF.Formula n}

open Premise (atIndex)
open private Prepared.Part Prepared.both Prepared.one
  from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private fieldsDepth from Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssembleSet

def fixedOn (E L : Fin n) := HF.Formula.all (.imp (.mem 0 L.succ) (entry E.succ 0 0))

structure BaseRows (Γ : List (HF.Formula n)) (E W R κ l L : Fin n) : Prop extends Area Γ E W R l where
  start : Pf Γ (.mem κ W) 0
  old : Pf Γ (.mem l R) 0
  sendK : Pf Γ (entry E κ l) 0
  stageK : Pf Γ (atIndex dcStage κ) 0
  levelK : Pf Γ (binary levelFormula L κ) 0
  fixed : Pf Γ (fixedOn E L) 0
  large : Pf Γ (atIndex Premise.aboveOmega κ) 0

theorem BaseRows.map (s : BaseRows Γ E W R κ l L) (i : Force.extend f Γ Δ) :
    BaseRows Δ (f E) (f W) (f R) (f κ) (f l) (f L) := by
  have k := carry i s.stageK
  have l := carry i s.levelK
  have a := carry i s.large
  rw [renIndex] at k a
  rw [renBinary] at l
  exact ⟨s.toArea.map i,carry i s.start,carry i s.old,carry i s.sendK,k,l,carry i s.fixed,a⟩

def Goal (E : Fin n) := atIndex (heights dcStage) E

theorem goalDepth (E : Fin n) : depth (Goal E) ≤ 750 := by
  rw [Goal,atIndex,depth_rename]
  exact (heightsDepth stageDepth).trans (by decide)

theorem renGoal (f : Fin n → Fin m) (E : Fin n) :
    rename f (Goal E) = Goal (f E) := renIndex ..

variable {a b : Fin n}

private def matrix (E κ u l a v b L : Fin n) : Fin 8 → Fin n :=
  Fin.cases E (Fin.cases κ (Fin.cases u (Fin.cases l
    (Fin.cases a (Fin.cases v (Fin.cases b (fun _ => L)))))))

private def words (E κ u l a v b L : Fin n) : Fin 8 → Fin n :=
  Fin.cases κ (Fin.cases u (Fin.cases l (Fin.cases a
    (Fin.cases v (Fin.cases b (Fin.cases L (fun _ => E)))))))

private theorem rotateBack (E κ u l a v b L : Fin n) :
    words E κ u l a v b L ∘ rotate = matrix E κ u l a v b L := by
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

theorem BaseRows.close (s : BaseRows Γ E W R κ l L)
    (stageL : Pf Γ (atIndex dcStage l) 128)
    (stageU : Pf Γ (atIndex dcStage u) 128)
    (stageA : Pf Γ (atIndex dcStage a) 256)
    (stageV : Pf Γ (atIndex dcStage v) 256)
    (stageB : Pf Γ (atIndex dcStage b) 512)
    (ku : Pf Γ (.mem κ u) 512)
    (ul : Pf Γ (.mem u l) 512)
    (la : Pf Γ (.mem l a) 512)
    (av : Pf Γ (.mem a v) 512)
    (vb : Pf Γ (.mem v b) 512)
    (uv : Pf Γ (entry E u v) 0)
    (ab : Pf Γ (entry E a b) 0) : Pf Γ (Goal E) 1000 := by
  have piece {p : HF.Formula n} {d : Nat} (h : Pf Γ p d) (b : d ≤ 512) :=
    Prepared.one (pad h b)
  let σ := matrix E κ u l a v b L
  have rows : Prepared.Part Γ (rename σ (fields dcStage)) 512 144 := by
    simp only [fields,Premise.stages,Premise.chain,Premise.arrows,Premise.fixed,Line.rename_and,
      renIndex,Line.rename_comp,SetArithmetic.two_map]
    exact Prepared.both
      (Prepared.both (piece s.stageK (by decide)) <| Prepared.both (piece stageU (by decide)) <|
       Prepared.both (piece stageL (by decide)) <| Prepared.both (piece stageA (by decide)) <|
       Prepared.both (piece stageV (by decide)) (piece stageB (by decide))) <|
      Prepared.both (Prepared.both (Prepared.one ku) <| Prepared.both (Prepared.one ul) <|
       Prepared.both (Prepared.one la) <| Prepared.both (Prepared.one av) (Prepared.one vb)) <|
      Prepared.both (Prepared.both (piece s.sendK (by decide)) <|
        Prepared.both (piece uv (by decide)) (piece ab (by decide))) <|
      Prepared.both (Prepared.both (piece s.levelK (by decide)) (piece s.fixed (by decide)))
        (piece s.large (by decide))
  have ready : Pf Γ (rename (words E κ u l a v b L) (rename rotate (fields dcStage))) 656 := by
    rw [Line.rename_comp,rotateBack]
    exact rows (capGap (by rw [depth_rename];exact (fieldsDepth stageDepth).trans (by decide)))
  have packet := Prepared.closeBlock (r:=1) (m:=7) (u:=rename rotate (fields dcStage))
    (f:=words E κ u l a v b L) ready (capGap ((heightsDepth stageDepth).trans (by decide)))
  rw [show words E κ u l a v b L ∘ Prepared.shiftSlots 1 7 = fun _ => E
        from funext (Fin.cases rfl fun i => i.elim0)] at packet
  exact pad packet (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
