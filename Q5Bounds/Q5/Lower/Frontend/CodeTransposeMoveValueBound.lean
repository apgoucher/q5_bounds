import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveValueEarlier
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveInduct

/-! # A single bound for the base disjunct and the preceding outputs

Every x in j belongs to β or r. If β ∈ j then β ∈ r, and r ∈ j
would imply r ∈ β. Thus at least one bound is missing from j.
Once j is an ordinal, comparison with that bound gives j ∈ τ. -/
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
open Order.Compose.Joint.Ordinals (Inputs)

theorem pointBand (E : EqEnv Γ) (o : Pf Γ (ordinalFormula r) 152)
    (b : Hit Γ (outputsBelow G i r) 24) (h : Pf Γ (nextPoint x G i β) 60) :
    Pf Γ (orF (.mem x β) (.mem x r)) 320 := by
  let A := HF.Formula.mem x β
  let B := Table.earlier G i x
  have l := Switch.left (A:=A) (B:=.mem x r) (get (d:=0) (Γ:=A :: Γ) List.mem_cons_self)
    (of_decide_eq_true rfl)
  have w := earlyIn (E.push B) (extra B o) (b.under B) (x:=x) (get List.mem_cons_self)
  have a := Switch.right (A:=.mem x β) w (of_decide_eq_true rfl)
  exact Decide.Graph.casesOr (A:=A) (B:=B) (d:=60) ⟨h,(pointDepth ..).trans (by decide)⟩
    (of_decide_eq_true rfl) l a

theorem pointInside (o : Pf Γ (ordinalFormula τ) 48)
    (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (h : Pf Γ (orF (.mem x β) (.mem x r)) 320) : Pf Γ (.mem x τ) 340 := by
  let A := HF.Formula.mem x β
  let B := HF.Formula.mem x r
  exact Decide.Graph.casesOr (A:=A) (B:=B) (d:=320) ⟨h,of_decide_eq_true rfl⟩
    (of_decide_eq_true rfl)
    (Order.Compose.trans (extra A o) (extra A bt) (get (d:=0) List.mem_cons_self))
    (Order.Compose.trans (extra B o) (extra B rt) (get (d:=0) List.mem_cons_self))

private theorem belowMissing (k : Inputs Γ) (o : Pf Γ (ordinalFormula τ) 48)
    (rt : Pf Γ (.mem r τ) 24) (ord : Pf Γ (ordinalFormula j) 0)
    (no : Pf Γ (Force.N (.mem r j)) 512) :
    Pf Γ (.mem j τ) (2^110+120) := by
  have cmp := k.compare (pad ord (by decide)) (pad (ordinalDown o rt) (by decide))
  let A := HF.Formula.mem j r
  let B := Force.N A
  let E := k.ground.equality.push B
  have eq := ap (ap (extra B cmp) (get (u:=B) (d:=0) List.mem_cons_self)) (extra B no)
  have l := Order.Compose.trans (extra A o) (extra A rt)
    (get (u:=A) (d:=0) List.mem_cons_self)
  have h := ap (E.mem (E.symm eq) (E.refl τ)) (extra B rt)
  exact pad (Order.Compose.Joint.byStage (t:=j) (a:=r) (P:=.mem j τ)
    (of_decide_eq_true rfl) l h) (by decide)

private theorem excludes (o : Pf Γ (ordinalFormula r) 152) (irr : Order.closed n Table.noSelf ∈ Γ)
    (br : Pf Γ (.mem β r) 321)
    (h : Pf (HF.Formula.mem r j :: Γ) (orF (.mem r β) (.mem r r)) 320) :
    Pf Γ (Force.N (.mem r j)) 512 := by
  let A := HF.Formula.mem r β
  let B := HF.Formula.mem r j
  have no : Hit Γ (.all (Force.N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  have n := (no.atSlot r).pf
  have bad := Order.Compose.trans (extra A o) (extra A br)
    (get (u:=A) (d:=0) List.mem_cons_self)
  have k : Pf Γ (Force.N (.mem r β)) 354 :=
    (ap (extra A n) bad).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have p := ap (extra B n) (ap h (extra B k))
  exact p.impI.enlarge (of_decide_eq_true rfl) (by decide)

theorem below (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (o : Pf Γ (ordinalFormula τ) 48) (bt : Pf Γ (.mem β τ) 24) (rt : Pf Γ (.mem r τ) 24)
    (ord : Pf Γ (ordinalFormula j) 0)
    (band : ∀ x, Pf (HF.Formula.mem x j :: Γ) (orF (.mem x β) (.mem x r)) 320) :
    Pf Γ (.mem j τ) (2^110+140) := by
  let A := HF.Formula.mem β j
  let B := Force.N A
  let C := HF.Formula.mem r j
  have no : Hit Γ (.all (Force.N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  have br := ap (band β) (extra A (no.atSlot β).pf)
  have h : Pf (C :: A :: Γ) (orF (.mem r β) (.mem r r)) 320 :=
    (band r).weaken (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | i
      · exact List.mem_cons_self
      · exact .tail _ (.tail _ i))
  have l := excludes (extra A (ordinalDown o rt)) (.tail _ irr) br h
  exact Order.Compose.Joint.byStage (t:=β) (a:=j) (P:=.mem j τ)
    (of_decide_eq_true rfl)
    (belowMissing (k.map (plusHyp Γ A)) (extra A o) (extra A rt) (extra A ord) l)
    (belowMissing (k.map (plusHyp Γ B)) (extra B o) (extra B bt) (extra B ord) (get List.mem_cons_self))

end Value

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
