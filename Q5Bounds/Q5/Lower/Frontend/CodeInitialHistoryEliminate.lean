import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryHits

/-! # Induction on the listed indices of possible moves

Under denial of a least move below v, eliminate each possible row in
order. The induction statement quantifies over the check, the stronger
condition and the proposed value, so the elimination applies to any
later representative of an earlier index. -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

open GroundRules (Ready)
open private Short.rawLinkSlots from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

namespace Coverage
variable {l h c I J L R X : Fin n}

namespace Eliminate
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private Coordinates.linkMap from Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryCoordinate
open Line.Ground (inductionF progressiveF beforeF)

def clause (w : Site n) (v σ s Y B F b j r x : Fin n) :=
  HF.Formula.imp (.mem b σ) (.imp (checkAt j b) (.imp (Force.valid w r)
    (.imp (edge w r v) (.imp (memAt w r x Y) (.imp (Link w r B s x)
      (.imp (Link w r F j x) .bot))))))

def row (w : Site n) (v σ s Y B F b : Fin n) :=
  HF.Formula.all (.all (.all (clause (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    v.succ.succ.succ σ.succ.succ.succ s.succ.succ.succ Y.succ.succ.succ
    B.succ.succ.succ F.succ.succ.succ b.succ.succ.succ 2 1 0)))

def prior (w : Site n) (v σ s Y B F b : Fin n) :=
  HF.Formula.all (.imp (.mem 0 b.succ)
    (row (w.map Fin.succ) v.succ σ.succ s.succ Y.succ B.succ F.succ 0))

def test (w : Site n) (v σ s Y B F : Fin n) :=
  row (w.map Fin.succ) v.succ σ.succ s.succ Y.succ B.succ F.succ 0

theorem clauseSize (w : Site n) (v σ s Y B F b j r x : Fin n) :
    depth (clause w v σ s Y B F b j r x) ≤ 263 := by
  have k := Decide.CheckSeparation.checkHeight j b
  have l := Coordinates.linkSize w r B s x
  have h := Coordinates.linkSize w r F j x
  have u := Atoms.EqLogic.edgeDepth w r v
  have m : depth (memAt w r x Y) ≤ 86 :=
    Line.Ground.depth_bound (.mem 0 1 : HF.Formula 2) r w.carrier w.order w.names (two x Y)
  simp only [clause,Force.valid,depth]
  omega

theorem rowSize (w : Site n) (v σ s Y B F b : Fin n) :
    depth (row w v σ s Y B F b) ≤ 266 := by
  have h := clauseSize (((w.map Fin.succ).map Fin.succ).map Fin.succ)
    v.succ.succ.succ σ.succ.succ.succ s.succ.succ.succ Y.succ.succ.succ
    B.succ.succ.succ F.succ.succ.succ b.succ.succ.succ 2 1 0
  simp only [row,depth]
  omega

theorem priorSize (w : Site n) (v σ s Y B F b : Fin n) :
    depth (prior w v σ s Y B F b) ≤ 268 := by
  have h := rowSize (w.map Fin.succ) v.succ σ.succ s.succ Y.succ B.succ F.succ 0
  simp only [prior,depth]
  omega

theorem testSize (w : Site n) (v σ s Y B F : Fin n) :
    depth (test w v σ s Y B F) ≤ 266 := rowSize ..

def registration : GroundRules.Rule :=
  GroundRules.Rule.induct (test (n:=9) ⟨0,1,2⟩ 3 4 5 6 7 8)
    (by decide) ((testSize ..).trans (by decide))

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w v σ s Y B F b j r x) =
      clause (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F) (f b) (f j) (f r) (f x) := by
  simp only [clause,Force.valid,edge,rename,Decide.renCheck,Order.renameEntry,
    Coordinates.linkMap,Atoms.EqLogic.renMem]
  rfl

theorem rowMap (f : Fin n → Fin m) :
    rename f (row w v σ s Y B F b) =
      row (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F) (f b) := by
  simp only [row,rename,clauseMap]
  rfl

theorem priorMap (f : Fin n → Fin m) :
    rename f (prior w v σ s Y B F b) =
      prior (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F) (f b) := by
  simp only [prior,rename,rowMap]
  rfl

theorem universalMap (f : Fin n → Fin m) :
    rename f (.all (test w v σ s Y B F)) =
      .all (test (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F)) := by
  rw [test,rename,rowMap]
  rfl

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem read (h : Hit Γ (row w v σ s Y B F b) d)
    (low : Pf Γ (.mem b σ) e) (cj : Pf Γ (checkAt j b) e)
    (vr : Pf Γ (Force.valid w r) 512) (rv : Pf Γ (edge w r v) e)
    (mem : Pf Γ (memAt w r x Y) e) (move : Pf Γ (Link w r B s x) e)
    (listed : Pf Γ (Link w r F j x) e) : Pf Γ .bot (max (max d e) 512+16) := by
  have l := h.atSlot j
  rw [rename,rename,clauseMap] at l
  have k := l.atSlot r
  rw [rename,clauseMap] at k
  have z := k.atSlot x
  rw [clauseMap] at z
  have g : Hit Γ (clause w v σ s Y B F b j r x) (d+6) := z
  exact pad (((((((g.ap low).ap cj).ap vr).ap rv).ap mem).ap move).ap listed).pf (by omega)

def Stage (Γ : List (HF.Formula n)) (w : Site n) (v σ s Y B F : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ b j r x, Pf Δ (prior (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F) b) 0 →
    Pf Δ (.mem b (f σ)) 0 → Pf Δ (checkAt j b) 0 → Pf Δ (Force.valid (w.map f) r) 512 →
    Pf Δ (edge (w.map f) r (f v)) 0 → Pf Δ (memAt (w.map f) r x (f Y)) 0 →
    Pf Δ (Link (w.map f) r (f B) (f s) x) 0 → Pf Δ (Link (w.map f) r (f F) j x) 0 →
    Pf Δ .bot d

theorem Stage.map (body : Stage Γ w v σ s Y B F d) (k : Force.extend f Γ Δ) :
    Stage Δ (w.map f) (f v) (f σ) (f s) (f Y) (f B) (f F) d := by
  intro l Ξ g j
  exact body (comp k j)

private theorem proveClause (body : Stage Γ w v σ s Y B F d)
    (ih : Pf Γ (prior w v σ s Y B F b) 0) (j r x : Fin n) :
    Order.Compose.Goal Γ (clause w v σ s Y B F b j r x) (d+14) := by
  let Δ := Link w r F j x :: Link w r B s x :: memAt w r x Y :: edge w r v ::
    Force.valid w r :: checkAt j b :: HF.Formula.mem b σ :: Γ
  have inc : ∀ z ∈ Γ, z ∈ Δ := fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))))
  have h := body (Atoms.EqLogic.keep inc) b j r x (ih.weaken inc)
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (Order.Compose.done h).imp.imp.imp.imp.imp.imp.imp

private theorem fresh (Γ : List (HF.Formula n)) :
    Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h

private theorem proveRow (body : Stage Γ w v σ s Y B F d) (ih : Pf Γ (prior w v σ s Y B F b) 0) :
    Order.Compose.Goal Γ (row w v σ s Y B F b) (d+26) := by
  have i := comp (comp (fresh Γ) (fresh _)) (fresh _)
  have z := carry i ih
  rw [priorMap] at z
  exact (proveClause (n:=n+3) (d:=d) (body.map i) z 2 1 0).all.all.all

theorem prove (paid : Ready Γ [registration]) (body : Stage Γ w v σ s Y B F d) :
    Hit Γ (.all (test w v σ s Y B F)) (d+33) := by
  let ρ : Fin 9 → Fin n := Fin.cases w.carrier (Fin.cases w.order
    (Fin.cases w.names (slots v σ s Y B F)))
  have k := paid.induct (P:=test (n:=9) ⟨0,1,2⟩ 3 4 5 6 7 8) (a:=by decide)
    (s:=(testSize ..).trans (by decide)) List.mem_cons_self ρ
  simp only [inductionF,progressiveF,beforeF,test,rename,rowMap] at k
  let P := prior (w.map Fin.succ) v.succ σ.succ s.succ Y.succ B.succ F.succ 0
  have i := Order.added P Γ
  have g : Order.Compose.Goal Γ (.all (.imp P (test w v σ s Y B F))) (d+32) :=
    (proveRow (d:=d) (b:=0) (w:=w.map Fin.succ) (v:=v.succ) (σ:=σ.succ)
      (s:=s.succ) (Y:=Y.succ) (B:=B.succ) (F:=F.succ)
      (fun j => body (comp i j)) (get List.mem_cons_self)).imp.all
  have h : Pf Γ ((HF.Formula.all (.imp P (test w v σ s Y B F))).imp
    (.all (test w v σ s Y B F))) 18 := k
  have u := priorSize (w.map Fin.succ) v.succ σ.succ s.succ Y.succ B.succ F.succ 0
  have t := testSize w v σ s Y B F
  exact ⟨pad (ap h (g (by simp only [P,depth]; omega))) (by omega),by rw [depth]; omega⟩

end Eliminate
end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
