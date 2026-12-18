import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRankRule
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCompareFixed
import Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
import Q5Bounds.Q5.Lower.Frontend.CodeSiteBoundedNameUse

/-! # Ground rank obstruction to a low representative of an ordinal check -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Hit Goal done small renIn renOrd ordDepth)
open Force (Pf T Site get ap pad carry comp checkAt carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive renEq)
open Decide (carryCheck renCheck)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {p a b x y z u v k : Fin n}
namespace Rank

open Order.Compose (Ground bounded renBounded lowerOfIn lowerDepth ordinalDown)
open private Decide.NameChild.first from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
open private Decide.Graph.activate from Q5Bounds.Q5.Lower.Frontend.CodeCheckRealise
private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ
attribute [local irreducible] inLevelF eqAt memAt Force.checkAt

structure Context (Γ : List (HF.Formula n)) (w : Site n) : Prop where
  ground : Ground Γ
  pair : Order.pairLaw n ∈ Γ
  zero : Pf Γ (ex (empty 0)) 512
  data : Foundation.Data Γ w

theorem Context.map (h : Context Γ w) (e : Force.extend f Γ Δ) : Context Δ (w.map f) :=
  ⟨h.ground.map e,Decide.Graph.carryPair e h.pair,carry e h.zero,h.data.map e⟩

/-- An active child is the first component of a pair *in* the parent.
The bound on the parent's members therefore applies already at b. -/
private theorem child (g : Ground Γ) (o : Pf Γ (ordinalFormula b) 512)
    (bound : Pf Γ (bounded y b) 24)
    (act : Pf Γ (Atoms.EqLogic.active w p z y) 512) :
    Pf Γ (inLevelF z b) (2^102) := by
  have t := Hit.mk act (small (Atoms.EqLogic.activeDepth ..))
  have i := opening t
  have j := opening t.opened.left
  have s := comp i j
  have v := carry s bound
  rw [renBounded] at v
  have k := (Hit.mk v (small (Order.Compose.boundedDepth ..))).atSlot 0
  rw [rename,renIn] at k
  have h := carry s o
  rw [renOrd] at h
  have lo := k.ap t.opened.left.opened.right.pf
  have out := Decide.NameChild.first (g.map s) h lo.pf t.opened.left.opened.left
  refine pad (t.elim (p:=inLevelF z b) (e:=2^101+48) ?_ (small (dep_in ..))) (by decide)
  rw [renIn]
  refine Goal.raise (d:=max 24 (2^100+2500)+48) ?_ (by decide)
  refine t.opened.left.elim (e:=2^100+2500) ?_
  rw [renIn]
  exact done (pad out (by decide))

private theorem exclude (h : Pf Γ (claim w a) d)
    (o : Pf Γ (ordinalFormula a) 512)
    (ck : Pf Γ (checkAt k a) 512)
    (lo : Pf Γ (inLevelF y a) (2^121))
    (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p k y) 512) : Pf Γ .bot (max d (2^121)+20) := by
  have s := (Hit.mk h (small (claimSize ..))).atSlot k
  simp only [rename,testMap] at s
  have j := s.atSlot y
  simp only [rename,testMap] at j
  have t := j.atSlot p
  rw [testMap] at t
  have u : Hit Γ (test w a k y p) (d+6) := t
  exact pad (((((u.ap o).ap ck).ap lo).ap vp).ap eq).pf (by omega)

private theorem lowerCase (g : Context Γ w)
    (ih : Pf Γ (claim w b) 25)
    (o : Pf Γ (ordinalFormula b) 512)
    (bound : Pf Γ (bounded y b) 24)
    (ck : Pf Γ (checkAt k a) 512)
    (m : Pf Γ (.mem b a) 24)
    (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p k y) 512) : Pf Γ .bot (2*T) := by
  refine pad (Decide.Graph.withContribution (q:=.bot) (d:=T+3200)
    ck (pad m (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro l Δ f i u check tag
  have j := g.map i
  have act := Decide.Graph.activate (y:=u) (w.map f) (f p) j.ground.equality
    j.pair j.zero (pad (j.ground.equality.refl u) (by decide)) tag
  have v := carryValid i vp
  have amb := Decide.childMember j.data v act
  have h := Decide.transport j.data v (ap (j.data.here.refl _ _) v) (carryEq i eq) amb
  have self := Force.self j.data.order (pad v (by decide))
  refine pad (Foundation.witness (k:=2^122) h (pad v (by decide)) self ?_) (by decide)
  intro m Ξ t s r z vr _ active same
  have is' := comp i s
  have o' := carry is' o
  have ih' := carry is' ih
  have b' := carry is' bound
  rw [renOrd] at o'
  rw [claimMap] at ih'
  rw [renBounded] at b'
  have lo := child (g.ground.map is') o' b' active
  have ck' := carryCheck s check
  exact pad (exclude (k:=t u) (y:=z) (p:=r) ih' o' ck' (pad lo (by decide)) vr same) (by decide)

private theorem deny (g : Context Γ w) (ih : Pf Γ (prior w a) 0)
    (o : Pf Γ (ordinalFormula a) 0) (ck : Pf Γ (checkAt k a) 0)
    (lo : Pf Γ (inLevelF y a) 0) (vp : Pf Γ (Force.valid w p) 0)
    (eq : Pf Γ (eqAt w p k y) 0) : Pf Γ .bot (2*T+48) := by
  have l := Hit.mk (lowerOfIn (g.ground.uniformAt o) lo) (small (lowerDepth ..))
  have i := opening l
  have u := carry i ih
  rw [priorMap] at u
  have b := (Hit.mk u (small (priorSize ..))).atSlot 0
  rw [rename,rename,claimMap] at b
  have s := carry i o
  rw [renOrd] at s
  have ord := ordinalDown s l.opened.left.pf
  have bad := lowerCase (b:=0) (g.map i) (b.ap l.opened.left.pf).pf
    (pad ord (by decide)) l.opened.right.pf (pad (carryCheck i ck) (by decide))
    l.opened.left.pf (pad (carryValid i vp) (by decide)) (pad (carryEq i eq) (by decide))
  exact pad (l.elim (p:=.bot) (e:=2*T) (done bad) (of_decide_eq_true rfl)) (by decide)

private theorem produceTest (g : Context Γ w) (ih : Pf Γ (prior w a) 0) (k y p : Fin n) :
    Goal Γ (test w a k y p) (2*T+58) := by
  let H := eqAt w p k y :: Force.valid w p :: inLevelF y a :: checkAt k a :: ordinalFormula a :: Γ
  have e : Force.extend id Γ H := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h))))
  have u := carry e ih
  rw [priorMap] at u
  have bad := deny (a:=a) (p:=p) (y:=y) (k:=k) (g.map e) u
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact (done bad).imp.imp.imp.imp.imp

private theorem step (g : Context Γ w) (ih : Pf Γ (prior w a) 0) :
    Pf Γ (claim w a) (2*T+70) := by
  have e := comp (Order.Compose.up Γ) (comp (Order.Compose.up _) (Order.Compose.up _))
  have u := carry e ih
  rw [priorMap] at u
  have t : Goal Γ (claim w a) (2*T+70) :=
    (produceTest (g.map e) u 2 1 0).all.all.all
  exact t (small (claimSize ..))

def progress (w : Site n) :=
  HF.Formula.all ((prior (w.map Fin.succ) 0).imp (claim (w.map Fin.succ) 0))

private theorem cases (g : Context Γ w) (paid : GroundRules.Ready Γ [rankRule]) :
    Pf Γ (.all (claim (w.map Fin.succ) 0)) (2*T+77) := by
  let P := prior (w.map Fin.succ) 0
  have s := step (a:=0) (g.map (Order.added P Γ)) (get List.mem_cons_self)
  have j : Goal Γ (progress w) (2*T+76) := (done s).imp.all
  have p := j (by
    have a := priorSize (w.map Fin.succ) 0
    have b := claimSize (w.map Fin.succ) 0
    simp only [progress,depth]
    omega)
  have k := paid.induct (k:=3) (P:=claim ⟨1,2,3⟩ 0) (a:=by decide)
    (s:=(claimSize ..).trans (by decide)) List.mem_cons_self (three w.carrier w.order w.names)
  simp only [Line.Ground.inductionF,Line.Ground.progressiveF,Line.Ground.beforeF,rename,claimMap] at k
  have z : Pf Γ ((progress w).imp (.all (claim (w.map Fin.succ) 0))) 6 := k
  exact pad (ap z p) (by decide)

/-- No valid condition can identify a check of an ordinal with a name
strictly below that ordinal in the ground hierarchy. -/
theorem excludes (g : Context Γ w) (paid : GroundRules.Ready Γ [rankRule])
    (o : Pf Γ (ordinalFormula a) 512)
    (ck : Pf Γ (checkAt k a) 512)
    (lo : Pf Γ (inLevelF y a) (2^121))
    (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p k y) 512) : Pf Γ .bot (3*T) := by
  have t := (Hit.mk (cases g paid) (by
    have r := claimSize (w.map Fin.succ) 0
    rw [depth]
    omega)).atSlot a
  rw [claimMap] at t
  exact pad (exclude t.pf o ck lo vp eq) (by decide)

end Rank

open Order.Compose.Joint.Ordinals (headClosed)
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

set_option maxHeartbeats 460000 in
theorem transfer {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n} {B W M l : Fin n}
    (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput rankRule.sentence ∈ Ω)
    (u : Universe Γ α B W M) (ck : Pf Γ (checkAt k (α 6)) 512) : Transfer Γ α k l := by
  intro m Δ f i t y vt _ hy he
  have xt := comp e i
  have frame := (u.map i).data.low
  let Ξ := full (Joint.augment (baseList (site Ω)))
  let Λ := withCollection (Operation.base Ξ)
  have c := (headClosed (setupTheory Λ)).map xt
  have pair : Order.pairLaw m ∈ Δ := c _ (inputPairing _)
  have seed : closedAtInput NumberSetup.seed ∈ setupTheory Λ := inductionKept (.tail _ (numberSeed _))
  have zero : Pf Δ (ex (empty 0)) 512 := Decide.NumberCases.obtainZero (get (c _ seed))
  have g : Rank.Context Δ (targetSite (f ∘ α)) := ⟨frame.ground,pair,zero,Listing.basis xt⟩
  have ck' := carryCheck i ck
  have bad := Rank.excludes (k:=f k) (p:=t) (y:=y) g (BoundedName.receipt xt paid)
    (pad (Order.Compose.ordOfReg frame.reg) (by decide)) ck'
    (pad (Order.Compose.inOfMem frame.lev hy.low) (by decide)) vt he
  let P := eqAt (targetSite (f ∘ α)) t (f l) y
  apply (Order.extra (P.imp .bot) bad).impI.classical.enlarge _ (by decide)
  have depth₀ := Atoms.EqLogic.eqDepth (targetSite (f ∘ α)) t (f l) y
  simp only [price,depth,Force.K,P];omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked
end

