import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathSupply
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationData

/-! # Agreement of two histories at a checked coordinate

The original histories stay fixed throughout the induction. At a
successor choice, agreement at all earlier coordinates suffices for
equality of the two witnessing prefixes. The induction does not need
to assert that either prefix is itself a completed history. -/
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

namespace Coordinates

def compare (w : Site n) (p a s t b i r x y : Fin n) :=
  HF.Formula.imp (.mem b a) (.imp (checkAt i b) (.imp (Force.valid w r)
    (.imp (edge w r p) (.imp (Link w r s i x) (.imp (Link w r t i y) (eqAt w r x y))))))

def statement (w : Site n) (p a s t b : Fin n) :=
  HF.Formula.all (.all (.all (.all (compare ((((w.map Fin.succ).map Fin.succ).map Fin.succ).map Fin.succ)
    p.succ.succ.succ.succ a.succ.succ.succ.succ s.succ.succ.succ.succ t.succ.succ.succ.succ
    b.succ.succ.succ.succ 3 2 1 0))))

def prior (w : Site n) (p a s t b : Fin n) :=
  HF.Formula.all (.imp (.mem 0 b.succ)
    (statement (w.map Fin.succ) p.succ a.succ s.succ t.succ 0))

def test (w : Site n) (p a s t : Fin n) :=
  statement (w.map Fin.succ) p.succ a.succ s.succ t.succ 0

theorem linkSize (w : Site n) (p s i x : Fin n) : depth (Link w p s i x) ≤ 256 :=
  (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
    p w.carrier w.order (three s i x)).trans (by decide +kernel)

theorem compareSize (w : Site n) (p a s t b i r x y : Fin n) :
    depth (compare w p a s t b i r x y) ≤ 262 := by
  have k := Decide.CheckSeparation.checkHeight i b
  have l := linkSize w r s i x
  have h := linkSize w r t i y
  have u := Atoms.EqLogic.edgeDepth w r p
  have v := Atoms.EqLogic.eqDepth w r x y
  simp only [compare,Force.valid,depth]
  omega

theorem size (w : Site n) (p a s t b : Fin n) : depth (statement w p a s t b) ≤ 266 := by
  have h := compareSize ((((w.map Fin.succ).map Fin.succ).map Fin.succ).map Fin.succ)
    p.succ.succ.succ.succ a.succ.succ.succ.succ s.succ.succ.succ.succ t.succ.succ.succ.succ
    b.succ.succ.succ.succ 3 2 1 0
  simp only [statement,depth]
  omega

theorem priorSize (w : Site n) (p a s t b : Fin n) : depth (prior w p a s t b) ≤ 268 := by
  have h := size (w.map Fin.succ) p.succ a.succ s.succ t.succ 0
  simp only [prior,depth]
  omega

theorem testSize (w : Site n) (p a s t : Fin n) : depth (test w p a s t) ≤ 266 :=
  size ..

end Coordinates

def coordinateRule : GroundRules.Rule :=
  GroundRules.Rule.induct (Coordinates.test (n:=7) ⟨0,1,2⟩ 3 4 5 6)
    (by decide) ((Coordinates.testSize ..).trans (by decide))

namespace Coordinates
open Hierarchy.FirstHead (renameAtomic)
open Line.Ground (inductionF progressiveF beforeF)

private theorem linkMap (f : Fin n → Fin m) :
    rename f (Link w r s i x) = Link (w.map f) (f r) (f s) (f i) (f x) := by
  change rename f (tr r w.carrier w.order (three s i x) (entry 0 1 2)) = _
  unfold tr
  rw [renameAtomic,SetArithmetic.three_map]
  rfl

theorem compareMap (f : Fin n → Fin m) :
    rename f (compare w p a s t b i r x y) =
      compare (w.map f) (f p) (f a) (f s) (f t) (f b) (f i) (f r) (f x) (f y) := by
  simp only [compare,Force.valid,edge,rename,Decide.renCheck,Order.renameEntry,linkMap,Atoms.EqLogic.renEq]
  rfl

theorem statementMap (f : Fin n → Fin m) :
    rename f (statement w p a s t b) = statement (w.map f) (f p) (f a) (f s) (f t) (f b) := by
  simp only [statement,rename,compareMap]
  rfl

theorem priorMap (f : Fin n → Fin m) :
    rename f (prior w p a s t b) = prior (w.map f) (f p) (f a) (f s) (f t) (f b) := by
  simp only [prior,rename,statementMap]
  rfl

theorem universalMap (f : Fin n → Fin m) :
    rename f (.all (test w p a s t)) = .all (test (w.map f) (f p) (f a) (f s) (f t)) := by
  rw [test,rename,statementMap]
  rfl

theorem read (h : Hit Γ (statement w p a s t b) d)
    (low : Pf Γ (.mem b a) 2048) (ci : Pf Γ (checkAt i b) 512)
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^243))
    (sx : Pf Γ (Link w r s i x) (2^248)) (ty : Pf Γ (Link w r t i y) (2^248)) :
    Pf Γ (eqAt w r x y) (max d (2^248)+20) := by
  have l := h.atSlot i
  rw [rename,rename,rename,compareMap] at l
  have k := l.atSlot r
  rw [rename,rename,compareMap] at k
  have z := k.atSlot x
  rw [rename,compareMap] at z
  have u := z.atSlot y
  rw [compareMap] at u
  have g : Hit Γ (compare w p a s t b i r x y) (d+8) := u
  exact pad ((((((g.ap low).ap ci).ap vr).ap rp).ap sx).ap ty).pf (by omega)

def Step (Γ : List (HF.Formula n)) (w : Site n) (p a s t : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ b i r x y, Pf Δ (prior (w.map f) (f p) (f a) (f s) (f t) b) 0 →
    Pf Δ (.mem b (f a)) 0 → Pf Δ (checkAt i b) 0 → Pf Δ (Force.valid (w.map f) r) 512 →
    Pf Δ (edge (w.map f) r (f p)) 512 →
    Pf Δ (Link (w.map f) r (f s) i x) 0 → Pf Δ (Link (w.map f) r (f t) i y) 0 →
    Pf Δ (eqAt (w.map f) r x y) d

theorem Step.map (body : Step Γ w p a s t d) (k : Force.extend f Γ Δ) :
    Step Δ (w.map f) (f p) (f a) (f s) (f t) d := by
  intro l Ξ g j
  exact body (comp k j)

private theorem proveComparison (body : Step Γ w p a s t d)
    (ih : Pf Γ (prior w p a s t b) 0) (i r x y : Fin n) :
    Order.Compose.Goal Γ (compare w p a s t b i r x y) (d+12) := by
  let Δ := Link w r t i y :: Link w r s i x :: edge w r p :: Force.valid w r ::
    checkAt i b :: HF.Formula.mem b a :: Γ
  have inc : ∀ z ∈ Γ, z ∈ Δ := fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))))
  have h := body (Atoms.EqLogic.keep inc) b i r x y (ih.weaken inc)
    (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (Order.Compose.done h).imp.imp.imp.imp.imp.imp

private theorem fresh (Γ : List (HF.Formula n)) :
    Force.extend Fin.succ Γ (Γ.map (rename Fin.succ)) := fun _ h => List.mem_map_of_mem h

private theorem proveStatement (body : Step Γ w p a s t d) (ih : Pf Γ (prior w p a s t b) 0) :
    Order.Compose.Goal Γ (statement w p a s t b) (d+28) := by
  have i := comp (comp (comp (fresh Γ) (fresh _)) (fresh _)) (fresh _)
  have z := carry i ih
  rw [priorMap] at z
  exact (proveComparison (n:=n+4) (d:=d) (body.map i) z 3 2 1 0).all.all.all.all

theorem prove (paid : GroundRules.Ready Γ [coordinateRule]) (body : Step Γ w p a s t d) :
    Hit Γ (.all (test w p a s t)) (d+35) := by
  let σ : Fin 7 → Fin n := Fin.cases w.carrier (Fin.cases w.order
    (Fin.cases w.names (Fin.cases p (three a s t))))
  have k := paid.induct (P:=test (n:=7) ⟨0,1,2⟩ 3 4 5 6) (a:=by decide)
    (s:=(testSize ..).trans (by decide)) List.mem_cons_self σ
  simp only [inductionF,progressiveF,beforeF,test,rename,statementMap] at k
  let P := prior (w.map Fin.succ) p.succ a.succ s.succ t.succ 0
  have i := Order.added P Γ
  have g : Order.Compose.Goal Γ (.all (.imp P (test w p a s t))) (d+34) :=
    (proveStatement (d:=d) (b:=0) (w:=w.map Fin.succ) (p:=p.succ) (a:=a.succ) (s:=s.succ) (t:=t.succ)
      (fun j => body (comp i j)) (get List.mem_cons_self)).imp.all
  have h : Pf Γ ((HF.Formula.all (.imp P (test w p a s t))).imp (.all (test w p a s t))) 14 := k
  have u := priorSize (w.map Fin.succ) p.succ a.succ s.succ t.succ 0
  have v := testSize w p a s t
  exact ⟨pad (ap h (g (by simp only [P,depth]; omega))) (by omega),by rw [depth]; omega⟩

end Coordinates
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
