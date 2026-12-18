import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkWindow
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryRecover
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOldPost
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEmit
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryProject

/-! # Recovering an answer from the earlier totality clause

The history argument obtains a representative only after applying the
earlier rule. Its image agrees densely with the original later history,
so the forced rule entry also holds for that history. -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Atoms.EqLogic (carryEq carryActive)
open GraphKit.Orders (cutF)
open Q5Bounds.Theory (ordinalFormula)
open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite
variable {κ h h₀ o k J I s A P L U X' R B : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

local notation "height" => (2^249+2^247+2^243)

def Next (Γ : List (HF.Formula n)) (V : Site n) (o B T Y : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ r, Pf Δ (Force.valid (V.map f) r) 512 → Pf Δ (edge (V.map f) r (f o)) (2^239) →
      Pf Δ (tr r (f V.carrier) (f V.order) (three (f B) (f T) (f Y)) Coverage.nextF) height →
      Pf Δ .bot (height+10)

theorem Next.map (u : Next Γ V o B T Y) (j : Force.extend f Γ Δ) :
    Next Δ (V.map f) (f o) (f B) (f T) (f Y) := fun k => u (comp j k)

theorem Bridge.move (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (old : Old.Name Γ w X E Y)
    (image : Pf Γ (entry E R B) 0) (range : Pf Γ (entry E X X') 0)
    (fixed : Pf Γ (entry E S S) (2^248+2^242))
    (seq : Pf Γ (History w h₀ S X F) (2^240))
    (link : Pf Γ (Link w h R U x) (2^246))
    (g : Pf Γ (entry E x y) 0)
    (act : Pf Γ (Atoms.EqLogic.active w h x X) (2^246))
    (vp : Pf Γ (Force.valid V p) 512)
    (pz : Pf Γ (edge V p Z) (2^245)) (ph : Pf Γ (edge V p h) (2^245)) :
    Pf Γ (tr p V.carrier V.order (three B T Y) Coverage.nextF) height := by
  have D := s.window
  have live := D.ramps.up s.high
  have hist := refineHistory D.early.O D.low s.high s.start seq
  have yes := transferHistory D.early s.high (pad hist (by decide)) s.eq
  let P := entry E S S
  have k := Force.addContext Γ P
  have sig : Pf (P::Γ) (History V h S X' L) (2^248+200) :=
    (D.trn.map k).history (r:=S) (carryValid k s.high)
      (pad (carry k s.pair) (by decide)) (get List.mem_cons_self)
      (pad (carry k range) (by decide)) (Order.extra P yes)
  have e := (s.map k).equalAt (Order.extra P vp) (Order.extra P pz) (Order.extra P ph) sig
  have eq := cutAt fixed e (graphSize ..) (eqSize ..)
  have move := D.trn.link s.high (pad image (by decide)) (pad s.pair (by decide))
    (pad g (by decide)) (pad link (by decide))
  have m := old.post D.later vp live ph s.high act (pad g (by decide))
  have below := belowEntry D.later live vp ph move
  let A := eqAt V p L T
  have j := Force.addContext Γ A
  have out : Pf (A::Γ) (tr p V.carrier V.order (three B T Y) Coverage.nextF)
      (2^249+2^247+2^242) :=
    emitNext (T:=T) (D.later.map j) (Order.extra A vp) (Order.extra A m)
      (pad (Order.extra A below) (by decide)) (get List.mem_cons_self)
  have sm : depth (tr p V.carrier V.order (three B T Y) Coverage.nextF) ≤ 600 :=
    (Source.Forcing.Realize.Critical.forceDepth Coverage.nextF p V.carrier V.order
      (three B T Y)).trans (by decide +kernel)
  exact pad (cutAt eq out (eqSize ..) sm) (by decide)

theorem Bridge.close (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (old : Old.Name Γ w X E Y)
    (image : Pf Γ (entry E R B) 0) (range : Pf Γ (entry E X X') 0)
    (fixed : Pf Γ (entry E S S) (2^248+2^242))
    (seq : Pf Γ (History w h₀ S X F) (2^240))
    (link : Pf Γ (Link w h R U x) (2^246))
    (g : Pf Γ (entry E x y) 0)
    (act : Pf Γ (Atoms.EqLogic.active w h x X) (2^246))
    (vo : Pf Γ (Force.valid V o) 512) (zo : Pf Γ (edge V Z o) (2^245))
    (next : Next Γ V o B T Y) : Pf Γ .bot (height+2^244) := by
  have D := s.window
  refine pad (D.ramps.lift (d:=height+24) D.live D.low D.cut s.high
    (pad s.start (by decide)) ?_) (by decide)
  intro m Δ f j p vp pz ph
  have r := s.map j
  have y := r.move (old.map j) (carry j image) (carry j range) (carry j fixed)
    (carryHistory j seq) (Short.carryLink j link) (carry j g) (carryActive j act) vp pz ph
  have po := chainJoin r.window.later.O (carryValid j vo) r.window.live vp pz (carryEdge j zo)
  let A := edge (V.map f) p (f o)
  exact pad (Exclusion.cut po (edgeSize ..)
    (next (comp j (Force.addContext Δ A)) p (Order.extra A vp) (get List.mem_cons_self)
      (Order.extra A y))) (by decide)

variable {α : Fin 7 → Fin n} {η C C' B' r' x' : Fin n}

private theorem fromHistory (s : Scope Γ α p t η r x C B A C' B' r' x' q)
    (R : Window Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5) Z h₀ σ S Y T)
    (old : Old.Name Γ (⟨C,B,q⟩ : Site n) x (α 0) Y)
    (lt : Pf Γ (.mem σ η) 0) (par : Pf Γ (checkAt S σ) 0)
    (seq : Pf Γ (History (⟨C,B,q⟩ : Site n) h₀ S x F) 0)
    (marks : Dense Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) Z T h₀ σ x (α 0) F)
    (low : Pf Γ (edge (⟨C,B,q⟩ : Site n) h₀ q) 0)
    (fixed : Pf Γ (entry (α 0) S S) (2^248+2^242))
    (vo : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) o) 512) (zo : Pf Γ (edge (⟨C',B',q⟩ : Site n) Z o) (2^245))
    (next : Next Γ (⟨C',B',q⟩ : Site n) o r' T Y) : Pf Γ .bot (height+2^245) := by
  refine pad (s.represent (d:=height+2^244) R.low (pad low (by decide)) lt par
    (pad seq (by decide)) ?_) (by decide)
  intro m Δ f j h U L y y' vh start pair name act eq link
  have z : Bridge Δ ((⟨C,B,q⟩ : Site n).map f) ((⟨C',B',q⟩ : Site n).map f) (f (α 0)) (f (α 5))
      (f Z) (f h₀) (f σ) (f S) (f Y) (f T) (f x) (f F) h U L :=
    ⟨R.map j,pad (carryCheck j par) (by decide),Dense.map marks j,vh,start,pair,eq⟩
  exact z.close (old.map j) (carry j s.images.rule) (carry j s.images.range)
    (carry j fixed) (pad (carryHistory j seq) (by decide)) link name act
    (carryValid j vo) (carryEdge j zo) (Next.map next j)

private theorem fromWindow (s : Scope Γ α p t η r x C B A C' B' r' x' q)
    (R : Window Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5) Z h₀ σ S Y T)
    (paid : Ready Γ [test.rule]) (old : Old.Name Γ (⟨C,B,q⟩ : Site n) x (α 0) Y)
    (lt : Pf Γ (.mem σ η) 0) (par : Pf Γ (checkAt S σ) 0)
    (low : Pf Γ (edge (⟨C,B,q⟩ : Site n) h₀ q) 0)
    (vo : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) o) 512) (zo : Pf Γ (edge (⟨C',B',q⟩ : Site n) Z o) (2^245))
    (m : Marks Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) Z h₀ σ Y T)
    (next : Next Γ (⟨C',B',q⟩ : Site n) o r' T Y) : Pf Γ .bot (height+2^245+2048) := by
  let D := HF.Formula.mem σ (α 5)
  have j := Force.addContext Γ D
  have z : Pf (D::Γ) (entry (α 0) S S) (2^248) :=
    (R.trn.map j).check (a:=σ) (get List.mem_cons_self) (pad (Order.extra D par) (by decide))
  have fixed := pad (z.inlineProof R.short) (show _ ≤ 2^248+2^242 by decide)
  refine pad (Readback.withTable (d:=height+2^245+4) s.early s.laws paid
    (⟨C',B',q⟩ : Site n) Z T S σ x (α 0) ?_) (by decide)
  intro n₁ Δ f k F tab
  have L := R.map k
  have ck := carryCheck k par
  have dense : Dense Δ ((⟨C,B,q⟩ : Site n).map f) ((⟨C',B',q⟩ : Site n).map f) (f Z) (f T) (f h₀)
      (f σ) (f x) (f (α 0)) F :=
    tab.dense L.toBase (pad ck (by decide)) (old.map k) (Marks.map m k)
  have seq := tab.history L.early L.low (pad ck (by decide)) dense (tab.single L)
  let P := History ((⟨C,B,q⟩ : Site n).map f) (f h₀) (f S) (f x) F
  have h := Force.addContext Δ P
  have kh := comp k h
  exact pad (Exclusion.cut seq (historySize ..)
    (fromHistory (F:=F) (s.map kh) (R.map kh) (old.map kh)
      (carry kh lt) (carryCheck kh par) (get List.mem_cons_self)
      (Dense.map dense h) (carryEdge kh low) (carry kh fixed)
      (carryValid kh vo) (carryEdge kh zo) (Next.map next kh))) (by decide)

private theorem startWindow (s : Scope Γ α p t η r x C B A C' B' r' x' q)
    (paid : Ready Γ [test.rule]) (R : Base Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5) Z h₀)
    (tx : Transport Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5))
    (old : Old.Name Γ (⟨C,B,q⟩ : Site n) x (α 0) Y)
    (lt : Pf Γ (.mem σ η) 0) (par : Pf Γ (checkAt S σ) 0)
    (lo : Pf Γ (edge (⟨C,B,q⟩ : Site n) h₀ q) 0)
    (seq : Pf Γ (History (⟨C',B',q⟩ : Site n) Z S Y T) 0)
    (vo : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) o) 512) (zo : Pf Γ (edge (⟨C',B',q⟩ : Site n) Z o) (2^245))
    (m : Marks Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) Z h₀ σ Y T)
    (next : Next Γ (⟨C',B',q⟩ : Site n) o r' T Y) : Pf Γ .bot (height+2^245+2048) := by
  have ord := s.graph.toCore.ord s.graph.first
  have short := Order.Compose.trans ord s.old.shorter lt
  have D : Window Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5) Z h₀ σ S Y T :=
    ⟨R,tx,pad ord (by decide),pad short (by decide),pad seq (by decide)⟩
  exact fromWindow s D paid old lt par lo vo zo m next

private theorem projectAll (s : Scope Γ α p t η r x C B A C' B' r' x' q) :
    Projects Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5) := by
  intro n₁ Δ f j u v h vu vv va a e
  exact (s.map j).edgeDown (z:=u) (y:=v) (h:=h) vu vv va a e

theorem start (s : Scope Γ α p t η r x C B A C' B' r' x' q)
    (paid : Ready Γ [test.rule])
    (tx : Transport Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5))
    (ramps : Ramps Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5))
    (old : Old.Name Γ (⟨C,B,q⟩ : Site n) x (α 0) Y)
    (lt : Pf Γ (.mem σ η) 0) (par : Pf Γ (checkAt S σ) 0)
    (hist : Pf Γ (History (⟨C',B',q⟩ : Site n) q S Y T) (2^248+2^247+10214))
    (vo : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) o) 512) (oq : Pf Γ (edge (⟨C',B',q⟩ : Site n) o q) 512)
    (vz : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) Z) 512) (zo : Pf Γ (edge (⟨C',B',q⟩ : Site n) Z o) (2^245))
    (vh : Pf Γ (Force.valid (⟨C,B,q⟩ : Site n) h₀) 512) (cut : Pf Γ (cutF Z (α 5) h₀) 512)
    (m : Marks Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) Z h₀ σ Y T)
    (next : Next Γ (⟨C',B',q⟩ : Site n) o r' T Y) : Pf Γ .bot (2^249+2^248) := by
  have W : Base Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5) Z h₀ :=
    ⟨s.early,s.later,ramps,projectAll s,vz,vh,cut⟩
  have vq : Pf Γ (Force.valid (⟨C',B',q⟩ : Site n) q) 512 := pad s.there (by decide)
  have vq₀ : Pf Γ (Force.valid (⟨C,B,q⟩ : Site n) q) 512 := pad s.here (by decide)
  have zq := chainJoin s.later.O vq vo vz zo oq
  have seq := belowSequence s.later vq vz zq hist
  let P := edge (⟨C',B',q⟩ : Site n) Z q
  have k := Force.addContext Γ P
  have low : Pf (P::Γ) (edge (⟨C,B,q⟩ : Site n) h₀ q) (2^246) :=
    projectAll s k Z q h₀ (Order.extra P vz) (Order.extra P vq₀) (Order.extra P vh)
      (Order.extra P cut) (get List.mem_cons_self)
  let Q := edge (⟨C,B,q⟩ : Site n) h₀ q
  let H := History (⟨C',B',q⟩ : Site n) Z S Y T
  have hq := low.inlineProof zq
  have l : Force.extend id Γ (H::Q::Γ) :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ u)
  have result := startWindow (Z:=Z) (o:=o) (S:=S) (σ:=σ) (T:=T)
    (s.map l) (paid.map l) (W.map l) (tx.map l) (old.map l)
    (Order.extra H (Order.extra Q lt)) (Order.extra H (Order.extra Q par))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (Order.extra H (Order.extra Q vo)) (Order.extra H (Order.extra Q zo))
    (Marks.map m l) (Next.map next l)
  have step := Exclusion.cut (Order.extra Q seq) (historySize ..) result
  exact pad (Exclusion.cut hq (edgeSize ..) step) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end

set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf K Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done)
open HeadForcing
open HeadForcing.Dependent (History Link)
open HeadForcing.Dependent.Transition
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Readback (Next)
variable {α : Fin 7 → Fin n} {η C C' B B' r' x' A : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Scope.replies (s : Scope Γ α p t η r x C B A C' B' r' x' q)
    (paid : Ready Γ [Readback.test.rule])
    (tx : Transport Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 0) (α 5))
    (ramps : Ramps Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5))
    (dc : Decision Γ (⟨C,B,q⟩ : Site n) (⟨C',B',q⟩ : Site n) (α 5) q η)
    (old : Old.Name Γ (⟨C,B,q⟩ : Site n) x (α 0) Y) :
    Replies Γ (⟨C',B',q⟩ : Site n) q η Y r' := by
  intro m Δ f j a i T lt ci hist
  let ξ := three (f r') T (f Y)
  have C₀ := s.later.map j
  refine pad (regularEx (P:=andF (.mem 0 3) (entry 1 2 0)) (σ:=ξ)
    (d:=2^249+2^247+2^243) (e:=2^250+2^246+2^245)
    C₀.O (by decide +kernel) ?_) (by decide)
  intro k Θ g z o vo oq use
  have path := comp j z
  have h := carryHistory z hist
  have ck := carryCheck z ci
  have m := carry z lt
  have ask : Next Θ ((⟨C',B',q⟩ : Site n).map (g ∘ f)) o (g (f r')) (g T) (g (f Y)) := by
    intro l Λ b w u vu uo y
    refine pad (use w u vu uo ?_) (by decide)
    unfold ξ
    rw [SetArithmetic.three_map]
    exact y
  have ov := pad oq (show 0 ≤ 512 by decide)
  refine dc path o (g a) (g i) (g (f Y)) (g T) vo ov m ck h ?_
  intro n₁ Ξ b u Z h₀ vz zo vh cut marks
  have all := comp path u
  have v := carryValid u vo
  have link := carryEdge u ov
  have a₁ := carry u m
  have c₁ := carryCheck u ck
  have h₁ := carryHistory u h
  exact Readback.start (s.map all) (paid.map all) (tx.map all) (ramps.map all)
    (old.map all) a₁ c₁ h₁
    v link vz zo vh cut marks (Next.map ask u)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
