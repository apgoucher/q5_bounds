import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonRequest

/-! # A hit over the projected condition yields the required row

The lower condition returned by the hit itself serves as the new
singleton label. The common extension witnesses compatibility. Only
the old activation is projected, so the proof never has to identify
two projections obtained by separate choices.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff

def Receiver (Γ : List (HF.Formula n)) (w : Site n) (q y u H r x : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ v a, Pf Δ (Force.valid (w.map f) v) 512 →
    Pf Δ (edge (w.map f) v (f r)) (2^245) →
    Pf Δ (.mem a (f H)) 0 → Pf Δ (Force.valid (w.map f) a) 512 →
    Pf Δ (edge (w.map f) v a) 512 →
    Pf Δ (Atoms.EqLogic.active (w.map f) a (f x) (f u)) 512 →
    Pf Δ (positive (w.map f) (f q) a (f x) (f y)) 512 →
    Pf Δ .bot (2^246+1024)

theorem Receiver.map (k : Receiver Γ w q y u H r x) (i : Force.extend f Γ Δ) :
    Receiver Δ (w.map f) (f q) (f y) (f u) (f H) (f r) (f x) :=
  fun j => k (comp i j)

private theorem follow (O : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (va : Pf Γ (Force.valid w a) 512) (ax : Pf Γ (edge w a p) 512)
    (ac : Pf Γ (Atoms.EqLogic.active w p x u) (2^240)) :
    Pf Γ (Atoms.EqLogic.active w a x u) (2^240+2^240) := by
  unfold Atoms.EqLogic.active at ac ⊢
  have i := Force.addContext Γ (Atoms.EqLogic.active w p x u)
  have up := Force.active_down (q:=p) (r:=a) (x:=x) (y:=u) (O.map i) (carryValid i vp)
    (carryValid i va) (pad (carryEdge i ax) (by decide)) (get List.mem_cons_self)
  exact up.inlineProof ac

attribute [local irreducible] Atoms.EqLogic.active memAt positive

private theorem deliver (O : Force.Preorder Γ w) (go : Receiver Γ w q y u H r x)
    (vp : Pf Γ (Force.valid w p) 512) (ac : Pf Γ (Atoms.EqLogic.active w p x u) (2^240))
    (lo : Pf Γ (.mem a H) 48) (va : Pf Γ (Force.valid w a) 512) (ax : Pf Γ (edge w a p) 512)
    (vv : Pf Γ (Force.valid w v) 512) (vr : Pf Γ (edge w v r) 512)
    (link : Pf Γ (edge w v a) 512)
    (pos : Pf Γ (positive w q a x y) (2^246+1046)) :
    Pf Γ .bot (2^246+2^242) := by
  let Q := Atoms.EqLogic.active w a x u
  let R := positive w q a x y
  let S := HF.Formula.mem a H
  have j : Force.extend id Γ (S :: Q :: R :: Γ) := Atoms.EqLogic.keep fun _ h =>
    .tail _ (.tail _ (.tail _ h))
  have z := go j v a (carryValid j vv) (pad (carryEdge j vr) (by decide))
    (get List.mem_cons_self) (carryValid j va) (carryEdge j link)
    (get (.tail _ List.mem_cons_self)) (get (.tail _ (.tail _ List.mem_cons_self)))
  have k := (z.inlineProof (Order.extra Q (Order.extra R lo))).inlineProof
    (Order.extra R (follow O vp va ax ac))
  apply (pos.cut k).enlarge _ (by decide)
  have sz := positiveSize w q a x y
  simp only [price,depth,K]
  omega

private theorem atProjection (D : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rq : Pf Γ (edge w r q) (2^245)) (ord : Pf Γ (op x c j) 24)
    (xy : Pf Γ (memAt w r x y) (2^246+1024))
    (go : Receiver Γ w q y u H r x)
    (vp : Pf Γ (Force.valid w p) 512) (ac : Pf Γ (Atoms.EqLogic.active w p x u) (2^240))
    (res : Hit Γ (response w q y H j r p) (2^245+3)) :
    Pf Γ .bot (2^246+2^242+240) := by
  refine openResponse (d:=2^246+2^242) res ?_
  intro m Δ f k a s v lo va ax vs meet all vv vr' link
  have pos := hit (D.map k) (O.map k) (carryValid k vq) (carryValid k vr)
    (carryEdge k rq) (c:=f c) (carry k ord) (carryMem k xy) vv
    (pad vr' (by decide)) link vs meet all
  exact deliver (O.map k) (Receiver.map go k) (carryValid k vp) (carryActive k ac)
    lo va ax vv vr' link pos

private theorem atRow (D : Foundation.Data Γ (targetSite α)) (O : Force.Preorder Γ (targetSite α))
    (st : Union.Stage Γ α u θ H) (hi : CheckRank.Frame Γ (α 11) M)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (all : Pf Γ (meets (targetSite α) q y u θ H) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512) (rq : Pf Γ (edge (targetSite α) r q) (2^245))
    (act : Pf Γ (Atoms.EqLogic.active (targetSite α) r x u) 512)
    (xy : Pf Γ (memAt (targetSite α) r x y) (2^246+1024))
    (go : Receiver Γ (targetSite α) q y u H r x)
    (ord : Pf Γ (op x c j) 24) (hj : Pf Γ (.mem j u) 24) :
    Pf Γ .bot (2^246+2^243) := by
  refine pad (LowTag.withProjection (w:=targetSite α) (d:=2^246+2^242+240)
    st.low hi st.below st.order st.pair st.law vr (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f k p cut _ vp _
  have stage := st.map k
  have cmp : Activity.Compare Δ (targetSite (f ∘ α)) (f H) (f r) p :=
    cut.compare (w:=targetSite (f ∘ α)) (hi.map k) stage.below stage.order stage.pair
  have ac := Activity.project stage.low cmp vp stage.inside (carryActive k act)
  have law := carry k all
  rw [meetsMap] at law
  have res := ask law (carryValid k vr) (carryEdge k rq) (carry k hj) cut.desc.pf
  exact atProjection (D.map k) (O.map k) (carryValid k vq) (carryValid k vr)
    (carryEdge k rq) (c:=f c) (j:=f j) (carry k ord) (carryMem k xy)
    (Receiver.map go k) vp ac res

theorem decision (D : Foundation.Data Γ (targetSite α)) (O : Force.Preorder Γ (targetSite α))
    (st : Union.Stage Γ α u θ H) (hi : CheckRank.Frame Γ (α 11) M)
    (vq : Pf Γ (Force.valid (targetSite α) q) 512)
    (all : Pf Γ (meets (targetSite α) q y u θ H) 512) :
    Decision Γ (targetSite α) q y u H := by
  intro m Δ f k r x vr rq act xy go
  have a := Hit.mk act ((Atoms.EqLogic.activeDepth ..).trans (by decide))
  unfold Atoms.EqLogic.active at a
  have b := a.opened.left
  have i := comp (Union.opening a) (Union.opening b)
  have j := comp k i
  have law := carry j all
  rw [meetsMap] at law
  have result := atRow (α:=((Fin.succ ∘ Fin.succ) ∘ f) ∘ α) (c:=Fin.succ 0) (j:=0)
    (D.map j) (O.map j) (st.map j) (hi.map j) (carryValid j vq) law
    (carryValid i vr) (carryEdge i rq) (carryActive i act) (carryMem i xy)
    (Receiver.map (w:=(targetSite α).map f) (q:=f q) (u:=f u) (H:=f H)
      (r:=r) (x:=x) (y:=f y) go i)
    b.opened.left.pf b.opened.right.pf
  have h := b.elim (p:=.bot) (e:=2^246+2^243) (done result) (of_decide_eq_true rfl)
  exact pad (a.elim (p:=.bot) (e:=max (0+24) (2^246+2^243)+48)
    (done h) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
