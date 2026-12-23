import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapData
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphGapNext
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDouble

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
open private ForcedFinish.Link.bridgeBodyFit ForcedFinish.Link.bridgeFit
  from Q5Bounds.Q5.Lower.Frontend.CodeLinkData
open private fieldsDepth from Q5Bounds.Q5.Lower.Frontend.ForcingGraphAssembleSet

def fixedOn (E L : Fin n) := HF.Formula.all (.imp (.mem 0 L.succ) (entry E.succ 0 0))

structure BaseRows (Γ : List (HF.Formula n)) (E W R κ l L : Fin n) : Prop extends Area Γ E W R l where
  start : Pf Γ (.mem κ W) 0
  old : Pf Γ (.mem l R) 0
  sendK : Pf Γ (twoStep E κ l) 0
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

/-- The three hidden slots, in de Bruijn order, are Z', Z and λ.
The two extra pin steps will use Z and its image Z'. -/
private theorem bridgeSize : depth Premise.bridgeBody ≤ 610 :=
  ForcedFinish.Link.bridgeBodyFit.trans (by decide)

private theorem bridgeLoose : depth Premise.bridge ≤ 640 :=
  ForcedFinish.Link.bridgeFit.trans (by decide)

private theorem makeBridge {σ : Fin 8 → Fin n} {j : Fin n}
    (kj : Pf Γ (entry (σ 0) (σ 1) j) 0) (jl : Pf Γ (entry (σ 0) j (σ 3)) 0)
    (zy : Pf Γ (entry (σ 0) z y) 0)
    (sj : Pf Γ (atIndex dcStage j) 64)
    (sz : Pf Γ (atIndex dcStage z) 128) (sy : Pf Γ (atIndex dcStage y) 192)
    (kz : Pf Γ (.mem (σ 1) z) 128) (zj : Pf Γ (.mem z j) 128)
    (jy : Pf Γ (.mem j y) 256) (yl : Pf Γ (.mem y (σ 3)) 256)
    (ju : Pf Γ (.mem j (σ 2)) 256) :
    Pf Γ (rename σ Premise.bridge) 436 := by
  let f : Fin 11 → Fin n := Fin.cases y (Fin.cases z (Fin.cases j σ))
  have piece {p : HF.Formula n} {d : Nat} (h : Pf Γ p d) (b : d ≤ 256) :=
    Prepared.one (pad h b)
  have rows : Prepared.Part Γ (rename f Premise.bridgeBody) 256 144 := by
    simp only [Premise.bridgeBody,Line.rename_and,renIndex]
    exact Prepared.both
      (Prepared.both (piece sj (by decide))
        (Prepared.both (piece sz (by decide)) (piece sy (by decide)))) <|
      Prepared.both (Prepared.both (piece kz (by decide)) <|
        Prepared.both (piece zj (by decide)) <|
        Prepared.both (Prepared.one jy) <| Prepared.both (Prepared.one yl) (Prepared.one ju))
      (Prepared.both (piece kj (by decide))
        (Prepared.both (piece jl (by decide)) (piece zy (by decide))))
  have t := rows (capGap (by rw [depth_rename]; exact bridgeSize.trans (by decide)))
  have q := Prepared.closeBlock (r:=8) (m:=3) (u:=Premise.bridgeBody)
    (f:=f) t (capGap (show depth Premise.bridge ≤ 1000 from bridgeLoose.trans (by decide)))
  have a : f ∘ Prepared.shiftSlots 8 3 = σ := by funext x; rfl
  rw [a] at q
  exact q

private theorem domainBelow (s : BaseRows Γ E W R κ l L)
    (jl : Pf Γ (entry E x l) 0) (zx : Pf Γ (.mem z x) 128) :
    Pf Γ (image E z) 129 := by
  have a := s.lower
  rw [atIndex,Premise.downward] at a
  have b := a.specialise x (of_decide_eq_true rfl)
  have c := b.specialise l (of_decide_eq_true rfl)
  have t : Pf Γ ((entry E x l).imp (.all (.imp (.mem 0 x.succ) (image E.succ 0)))) 4 := c
  have k : Pf Γ ((HF.Formula.mem z x).imp (image E z)) 7 :=
    ((ap t jl).allE z).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap k zx

private theorem beforeMiddle (s : BaseRows Γ E W R κ l L)
    (kj : Pf Γ (entry E κ x) 0) (jl : Pf Γ (entry E x l) 0)
    (ju : Pf Γ (.mem x u) 256) (ul : Pf Γ (.mem u l) 512)
    (su : Pf Γ (atIndex dcStage u) 128) :
    Pf Γ (ex (between κ.succ 0 x.succ)) 600 := by
  have p : Pf Γ (between x u l) 536 := by
    unfold between
    have d := stageDepth
    exact ul.andI (ju.andI su (capGap (by simp only [depth_and,depth,atIndex,depth_rename]; omega)))
      (capGap ((betweenDepth ..).trans (by decide)))
  have witness : Pf Γ (binary (boundedStage dcStage) x l) 548 := by
    rw [bounded]
    refine Deriv.exI u ?_ (capGap ?_)
    · simp only [between,Line.rename_and,renIndex,rename]
      exact p
    · rw [depth_ex]; exact (Nat.add_le_add_right (betweenDepth ..) _).trans (by decide)
  have t : depth (boundedStage dcStage) ≤ 600 := by
    have h := stageDepth
    simp only [boundedStage,depth_ex,stageAbove,depth_and,depth,depth_rename]
    omega
  have pair := applyTwo t s.pass kj jl
  have r := pair.right (capGap (by simp only [binary,depth_and,depth,depth_rename]; omega))
  rw [← bounded]
  exact pad (ap r witness) (by decide)

private theorem BaseRows.bridge (s : BaseRows Γ E W R κ l L)
    (kj : Pf Γ (entry E κ x) 0) (jl : Pf Γ (entry E x l) 0)
    (ju : Pf Γ (.mem x u) 256) (ul : Pf Γ (.mem u l) 512)
    (su : Pf Γ (atIndex dcStage u) 128) :
    Pf Γ (rename (matrix E κ u l a v b L) Premise.bridge) 660 := by
  let p := rename (matrix E κ u l a v b L) Premise.bridge
  have short : depth p ≤ 750 := by
    unfold p
    rw [depth_rename]
    exact bridgeLoose.trans (by decide)
  apply pad (openStage (beforeMiddle s kj jl ju ul su) (h:=500) short ?_) (by decide)
  intro m Δ f i z zj kz sz
  have j₁ : Pf Δ (entry (f E) (f x) (f l)) 0 := carry i jl
  apply pad (openImage (domainBelow (s.map i) j₁ zj) (h:=436) (p:=rename f p)
    (by rw [depth_rename]; exact short) ?_) (by decide)
  intro r Ω g j y zy
  let e := Force.comp i j
  have w := s.map e
  have first : Pf Ω (entry (g (f E)) (g (f κ)) (g (f x))) 0 := carry e kj
  have last : Pf Ω (entry (g (f E)) (g (f x)) (g (f l))) 0 := carry e jl
  have sj := applyOne (stageDepth.trans (by decide)) w.send first w.stageK
  have sz₁ := carry j sz
  rw [renIndex] at sz₁
  have sy := applyOne (stageDepth.trans (by decide)) w.send zy sz₁
  have jy := w.moveMem first zy (carry j kz)
  have yl := w.moveMem zy last (carry j zj)
  unfold p
  rw [Line.rename_comp,Line.rename_comp]
  exact makeBridge (σ:=(g ∘ f) ∘ matrix E κ u l a v b L) first last zy sj sz₁ sy
    (carry j kz) (carry j zj) jy yl (carry e ju)

theorem BaseRows.close (s : BaseRows Γ E W R κ l L)
    (kj : Pf Γ (entry E κ x) 0) (jl : Pf Γ (entry E x l) 0)
    (ju : Pf Γ (.mem x u) 256)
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
  have piece {p : HF.Formula n} {d : Nat} (h : Pf Γ p d) (b : d ≤ 660) :=
    Prepared.one (pad h b)
  let σ := matrix E κ u l a v b L
  have bridge := s.bridge (a:=a) (v:=v) (b:=b) kj jl ju ul stageU
  have rows : Prepared.Part Γ (rename σ (fields dcStage)) 660 144 := by
    simp only [fields,Premise.stages,Premise.chain,Premise.arrows,Premise.fixed,Line.rename_and,stepRename,
      renIndex,Line.rename_comp,SetArithmetic.two_map]
    exact Prepared.both
      (Prepared.both (piece s.stageK (by decide)) <| Prepared.both (piece stageU (by decide)) <|
       Prepared.both (piece stageL (by decide)) <| Prepared.both (piece stageA (by decide)) <|
       Prepared.both (piece stageV (by decide)) (piece stageB (by decide))) <|
      Prepared.both (Prepared.both (piece ku (by decide)) <| Prepared.both (piece ul (by decide)) <|
       Prepared.both (piece la (by decide)) <| Prepared.both (piece av (by decide)) (piece vb (by decide))) <|
      Prepared.both (Prepared.both (Prepared.both (piece s.sendK (by decide)) (Prepared.one bridge)) <|
        Prepared.both (piece uv (by decide)) (piece ab (by decide))) <|
      Prepared.both (Prepared.both (piece s.levelK (by decide)) (piece s.fixed (by decide)))
        (piece s.large (by decide))
  have ready : Pf Γ (rename (words E κ u l a v b L) (rename rotate (fields dcStage))) 804 := by
    rw [Line.rename_comp,rotateBack]
    exact rows (capGap (by rw [depth_rename];exact (fieldsDepth stageDepth).trans (by decide)))
  have packet := Prepared.closeBlock (r:=1) (m:=7) (u:=rename rotate (fields dcStage))
    (f:=words E κ u l a v b L) ready (capGap ((heightsDepth stageDepth).trans (by decide)))
  rw [show words E κ u l a v b L ∘ Prepared.shiftSlots 1 7 = fun _ => E
        from funext (Fin.cases rfl fun i => i.elim0)] at packet
  exact pad packet (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
