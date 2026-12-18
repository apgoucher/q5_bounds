import Q5Bounds.Q5.Lower.Frontend.ForcingGraphDownDomain

/-! # Descending from an arbitrary representative of a graph source

Transport membership to the actual source before opening its child.
Only the literal child is known to be below the cutoff. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

open RawCollect (guardRank)
open private fwd from Q5Bounds.Q5.Lower.Frontend.CodeCoordOrder

open private grow rawParts from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow

open private sourceLive from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunctionCompare
open private Quot.moveMem from Q5Bounds.Q5.Lower.Frontend.CodeQuotient

theorem moveContainer (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hu : H Γ u d) (hz : H Γ z d)
    (eq : D Γ (ep x u) d) (m : D Γ (mem z x) d) : D Γ (mem z u) (d+13) := by
  have s := giveEq (sixSupply l ed hx hu hz hx hx hx) 0 1 eq
  have a := (env 6).push (.eq 0 1)
  have p := (a.mem (a.refl 2) (Force.get (d:=0) (.head _))).transport le_rfl s
  have f : D Γ ((mem z x).imp (mem z u)) (d+12) := by
    change D Γ ((Line.read (.mem 2 0) (nm ∘ six x u z x x x)).imp
      (Line.read (.mem 2 1) (nm ∘ six x u z x x x))) _ at p
    rw [Line.read_ambient,Line.read_ambient] at p
    exact p
  exact (f.mp m).enlarge (by simp) (by omega)

private theorem downLiteral (h : Lowering Γ g a b d) (hd : d ≤ 60)
    (lt : D Γ (lit u a) 29000) (m : D Γ (lit t u) 29000) :
    D Γ (lit t a) 30000 := by
  have s := h.closed
  unfold transitiveA at s
  have f : Deduction Γ ((lit u a).imp ((lit t u).imp (lit t a))) 6000 (200+d+2) := by
    have i := s.allE (nm u)
    rw [atRaw,rename_forall] at i
    have j := i.allE (nm t)
    rw [atRaw] at j
    apply j.enlarge _ le_rfl
    exact of_decide_eq_true rfl
  apply ((f.mp lt).mp m).enlarge (by decide)
  omega

theorem descend (h : Lowering Γ g a b d) (hd : d ≤ 58)
    (hz : H Γ z 28000) (lt : D Γ (lit u a) 28000) (m : D Γ (mem z u) 31000) :
    D Γ (imageOf b z) 50300 := by
  rw [memOpen] at m
  let q := Quot.pick z u
  let Δ := q :: liftHyps .raw Γ
  have w : D Δ ((lit .here (up u)).conj (ep (up z) .here)) 0 :=
    (Deduction.hyp .here).enlarge (by decide) le_rfl
  obtain ⟨i,j⟩ := splitBoth w ((pickRank z u).trans (by decide))
  have v := h.lift.weaken q
  have t := downLiteral (t:=.here) (u:=up u) v (by omega)
    (grow ((lt.lift .raw).weaken q)) (grow i)
  have p := literalImage (z:=up z) v (by omega) (grow ((hz.lift .raw).weaken q)) t (grow j)
  have p' : D Δ ((imageOf b z).weakenFree Kind.raw) 50200 := by
    rw [Compose.weaken,rImage]
    exact p
  apply (m.exE (b:=q) (q:=imageOf b z) p').enlarge _ (by decide)
  have r := imageRank b z
  have e : formulaRank q ≤ 18 := pickRank z u
  unfold K; omega

theorem fromRow (h : Lowering Γ g a b d) (hd : d ≤ 58)
    (hx : H Γ x 1000) (hz : H Γ z 1000) (m : D Γ (mem z x) 1000)
    (r : D Γ (raw g a x y u v) 0) : D Γ (imageOf b z) 50300 := by
  have lt := (splitBoth r ((rankRaw ..).trans (by decide))).1
  have hu := sourceLive h.m (by omega) (grow r)
  have e := (rawParts (grow r)).2.2.1
  have i := moveContainer (d:=30100) h.m.l (by omega) (grow hx) hu (grow hz) e (grow m)
  exact descend h hd (grow hz) (grow lt) (grow i)

theorem fromStored (h : Lowering Γ g a b d) (hd : d ≤ 54)
    (hx : H Γ x 100) (hz : H Γ z 100) (m : D Γ (mem z x) 100)
    (s : D Γ (stored g a x y) 50050) : D Γ (imageOf b z) 50308 := by
  refine useRow (P:=imageOf b z) (e:=50300) s ((imageRank ..).trans (by decide)) ?_
  have i := inRow m g a x y
  rw [Quot.moveMem,Quot.moveMem] at i
  simp only [Compose.weaken,rImage]
  exact fromRow (x:=twice x) (y:=twice y) (z:=twice z) (u:=xSlot F) (v:=.here)
    ((h.lift.weaken (sourceBody g a x y)).lift.weaken (rowBody g a x y)) (by omega) (grow (inRow hx g a x y))
    (grow (inRow hz g a x y)) (grow i)
    ((Deduction.hyp .here).enlarge (by decide) le_rfl)

open private guardedForall readAll readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction

private theorem readMember (i j : Fin n) (σ : Fin n → Idx F) :
    ambient (.mem i j) (nm ∘ σ) = mem (σ i) (σ j) := rfl

private def downNew (σ : Fin n → Idx F) : Fin (n+1) → Idx (.raw :: F) :=
  Fin.cases .here (up ∘ σ)

private theorem readExists (P : HF.Formula (n+1)) (σ : Fin n → Idx F) :
    ambient (VonNeumannArithmetic.ex P) (nm ∘ σ) =
      quantified (ambient P (nm ∘ downNew σ)) := by
  have k : (Fin.cases top (fun i => (nm (σ i)).weakenFree Kind.raw) : Fin (n+1) → Raw (.raw :: F))
      = nm ∘ downNew σ := funext (Fin.cases rfl fun _ => rfl)
  exact congrArg quantified (congrArg (ambient P) k)

def allDown (b : Idx F) : Form F :=
  guardedForall (guardedForall ((J (up (up b)) (xSlot F) .here).imp (guardedForall
    ((mem .here (up (xSlot F))).imp (imageOf (up (up (up b))) .here)))))

set_option maxHeartbeats 160000 in
theorem readDownward (b : Idx F) :
    ambient GraphKit.Premise.downward (fun _ => nm b) = allDown b := by
  rw [show (fun _ : Fin 1 => nm b) = nm ∘ (fun _ : Fin 1 => b) from rfl]
  rw [GraphKit.Premise.downward,readAll,readAll,readImp,readEntry,readAll,readImp,readMember,
    readExists,readEntry]
  rfl

private theorem childOfEntry (h : Lowering Γ g a b 4)
    (hx : H Γ x 0) (hy : H Γ y 0) :
    D Γ ((J b x y).imp (guardedForall
      ((mem .here (up x)).imp (imageOf (up b) .here)))) 50312 := by
  let j := J b x y
  let m := mem .here (up x)
  let Δ := m :: guard top :: liftHyps .raw (j :: Γ)
  have q := (((h.weaken j).lift).weaken (guard top)).weaken m
  have a : H Δ (up x) 100 := grow ((((hx.weaken j).lift .raw).weaken _).weaken _)
  have c : H Δ (up y) 100 := grow ((((hy.weaken j).lift .raw).weaken _).weaken _)
  have r : D Δ (J (up b) (up x) (up y)) 100 := by
    have t : Deduction (j :: Γ) (J b x y) 0 0 := .hyp .here
    have p := t.lift .raw
    rw [Compose.weaken,rJ] at p
    exact ((p.weaken _).weaken _).enlarge (by decide) (by decide)
  have v := toStored (grow q.lawProof) a c r
  have l := fromStored (z:=.here) q (by decide) a
    ((Deduction.hyp (.there .here)).enlarge (by decide) (by decide))
    ((Deduction.hyp .here).enlarge (by decide) (by decide)) v
  apply l.intro.intro.allI.intro.enlarge _ le_rfl
  have i := imageRank (up b) .here
  have k := memRank .here (up x)
  have s := rankJ b x y
  simp only [m,j,formulaRank,formulaRank_all,guardRank,K]; omega

private theorem closeTwo {P : Form (.raw :: .raw :: F)} (r : formulaRank P ≤ 256)
    (h : D (guard top :: liftHyps .raw (guard top :: liftHyps .raw Γ)) P 50312) :
    D Γ (guardedForall (guardedForall P)) 50316 := by
  apply h.intro.allI.intro.allI.enlarge _ le_rfl
  simp only [formulaRank,formulaRank_all,guardRank,K]; omega

set_option maxHeartbeats 180000 in
theorem downwardOf (h : Lowering Γ g a b 0) :
    D Γ (ambient GraphKit.Premise.downward (fun _ => nm b)) 50316 := by
  rw [readDownward]
  have q := (h.lift.weaken (guard top)).lift.weaken (guard top)
  have p := childOfEntry (x:=xSlot F) (y:=.here) q
    ((Deduction.hyp (.there .here)).enlarge (by decide) le_rfl)
    ((Deduction.hyp .here).enlarge (by decide) le_rfl)
  refine closeTwo ?_ p
  have i := imageRank (up (up (up b))) .here
  have k := memRank .here (up (xSlot F))
  have s := rankJ (up (up b)) (xSlot F) .here
  simp only [guardedForall,formulaRank,formulaRank_all,guardRank]; omega

theorem quotientDownward :
    D opened (ambient GraphKit.Premise.downward (fun _ => nm .here)) 50316 :=
  downwardOf loweringOpened

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
