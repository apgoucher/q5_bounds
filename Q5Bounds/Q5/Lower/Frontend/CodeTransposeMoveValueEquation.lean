import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValueBound

/-! # Dropping the separation guard and checking transitivity

An element chosen by the next-output predicate already belongs to τ.
The unrestricted value equation follows. The guarded equation also
proves immediately that each member of the output is transitive. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf get ap pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Goal done renOrd ordinalDown iffF ordDepth)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G τ β i j x y a v r : Fin n}

namespace Value

theorem guardDepth (j τ G i β : Fin n) : depth (nextSet j τ G i β) ≤ 80 := by
  simp only [nextSet,nextPoint,iffF,depth_and,Switch.orDepth,depth,earlyDepth]; decide

theorem guardAt (d : Pf Γ (nextSet j τ G i β) 0) (x : Fin n) :
    Hit Γ (iffF (.mem x j) (andF (.mem x τ) (nextPoint x G i β))) 2 :=
  (Hit.mk d ((guardDepth ..).trans (by decide))).atSlot x

private theorem equationAt (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0) (x : Fin n) :
    Goal Γ (iffF (.mem x j) (nextPoint x G i β)) 391 := by
  let P := nextPoint x G i β
  have q := guardAt d x
  have l := q.left.start.right
  have m : Pf (P :: Γ) P 60 := get List.mem_cons_self
  have u := pointBand (E.push P) (extra P (ordinalDown o rt)) (b.under P) m
  have w := pointInside (extra P o) (extra P bt) (extra P rt) u
  have z := (q.right.under P).ap (((done w).leftRight (done m)) q.right.assume.size)
  exact (done l.pf).imp.leftRight (done z.pf).imp

theorem equation (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0) :
    Pf Γ (Table.value G β i j) 395 := by
  have u := Order.Compose.up Γ
  have l := equationAt (G:=G.succ) (i:=i.succ) (j:=j.succ) (β:=β.succ) (r:=r.succ) (τ:=τ.succ)
    (E.map u) (carry u o) (carry u bt) (carry u rt) (b.map u) (carry u d) 0
  exact l.all ((valDepth ..).trans (by decide))

private theorem lowerPoint (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0)
    (v : Pf Γ (Table.value G β i j) 0)
    (xj : Pf Γ (.mem x j) 0) (yx : Pf Γ (.mem y x) 0) :
    Pf Γ (.mem y j) 513 := by
  have q := ((guardAt d x).left.ap xj).right
  let A := HF.Formula.mem x β
  let B := Table.earlier G i x
  have p := Order.Compose.trans (extra A (ordinalDown o bt))
    (get (u:=A) (d:=0) List.mem_cons_self) (extra A yx)
  have h := earlyDown (E.push B) (extra B (ordinalDown o rt)) (b.under B)
    (x:=x) (get List.mem_cons_self) (extra B yx)
  have v' : Hit Γ (iffF (.mem y j) (nextPoint y G i β)) 2 :=
    (Hit.mk v ((valDepth ..).trans (by decide))).atSlot y
  have r := v'.right.assume.size
  have k := Decide.Graph.casesOr (A:=A) (B:=B) (R:=nextPoint y G i β) q r
    (Switch.left p r) (Switch.right h r)
  exact (v'.right.ap k).pf

theorem ordinal (E : EqEnv Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (b : Hit Γ (outputsBelow G i r) 24) (d : Pf Γ (nextSet j τ G i β) 0)
    (v : Pf Γ (Table.value G β i j) 0) : Pf Γ (ordinalFormula j) 549 := by
  let A := HF.Formula.mem 0 j.succ
  let B := HF.Formula.mem (0 : Fin (n+2)) 1
  have h := added A Γ
  have u := added B (A :: Γ.map (rename Fin.succ))
  have k := comp h u
  have a : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have z := lowerPoint (G:=G.succ.succ) (i:=i.succ.succ) (j:=j.succ.succ) (x:=1) (y:=0)
    (τ:=τ.succ.succ) (β:=β.succ.succ) (r:=r.succ.succ) (E.map k)
    (carry k o) (carry k bt) (carry k rt) (b.map k) (carry k d) (carry k v)
    (carry u a) (get List.mem_cons_self)
  have w : Pf _ (nextSet j.succ τ.succ G.succ i.succ β.succ) 0 := carry h d
  have y := ((guardAt w 0).left.ap a).left
  have q : Hit (A :: Γ.map (rename Fin.succ)) (ordinalFormula τ.succ) 48 :=
    ⟨carry h o,(ordDepth ..).trans (by decide)⟩
  have tr := (q.right.atSlot 0).ap y.pf
  have r' : Goal Γ (transitiveFormula j) 525 := (done z).imp.all.imp.all
  exact r'.leftRight (done tr.pf).imp.all ((ordDepth j).trans (by decide))

end Value

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
