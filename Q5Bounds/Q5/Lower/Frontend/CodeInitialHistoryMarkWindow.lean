import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMixed
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkDense
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReflect
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkBase
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkRows
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryPush
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortEarlier

/-! # Agreement of two later readings of earlier marks -/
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

open GraphKit.Orders (cutF)
open Atoms.EqLogic (carryActive carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Short.Inject (flipEq)
variable {κ h h₀ o k J I s A P L u' b' : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem cutAt {a b : HF.Formula n} (t : Pf Γ a d) (u : Pf (a::Γ) b e)
    (small : depth a ≤ 600) (little : depth b ≤ 600) :
    Pf Γ b (max d e + 4) := by
  refine (t.cut u).enlarge ?_ (by omega)
  simp only [price,depth,K]
  omega

theorem edgeSize (V : Site n) (v o : Fin n) : depth (edge V v o) ≤ 600 :=
  (Atoms.EqLogic.edgeDepth ..).le.trans (by decide)

theorem linkBound (V : Site n) (v o i b : Fin n) : depth (Link V v o i b) ≤ 600 :=
  (Source.Forcing.Realize.Critical.forceDepth (entry (0:Fin 3) 1 2)
    v V.carrier V.order (three o i b)).trans (by decide +kernel)

theorem historySize (V : Site n) (v o i b : Fin n) : depth (History V v i b o) ≤ 600 :=
  (Source.Forcing.Realize.Critical.forceDepth (seqFormula (0:Fin 3) 1 2)
    v V.carrier V.order (three o i b)).trans (by decide +kernel)

theorem eqSize (V : Site n) (v o i : Fin n) : depth (eqAt V v o i) ≤ 600 :=
  (Atoms.EqLogic.eqDepth ..).trans (by decide)

theorem graphSize (E x y : Fin n) : depth (entry E x y) ≤ 600 := of_decide_eq_true rfl

theorem entries {a : Nat} (C : Short.Rules Γ V) (vp : Pf Γ (Force.valid V p) 512)
    (hist : Pf Γ (History V p S Y T) a)
    (one : Pf Γ (Link V p T i x) d) (two : Pf Γ (Link V p T i y) e) :
    Pf Γ (eqAt V p x y) (max (max a d) (max e (2^248))+20) := by
  let H := History V p S Y T
  let L := Link V p T i x
  let R := Link V p T i y
  have j : Force.extend id Γ (R::L::H::Γ) :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ (.tail _ u))
  have same : Pf (R::L::H::Γ) (eqAt V p x y) (2^247+3000) :=
    Coordinates.entryEquality (i:=S) (Y:=Y) (s:=T) (j:=i)
      (C.map j) (carryValid j vp) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (cutAt hist (cutAt (Order.extra H one)
    (cutAt (Order.extra L (Order.extra H two)) same (linkBound ..) (eqSize ..))
    (linkBound ..) (eqSize ..)) (historySize ..) (eqSize ..)) (by omega)

theorem adjustFirst (C : Short.Rules Γ V) (vp : Pf Γ (Force.valid V p) 512)
    (same : Pf Γ (eqAt V p i I) d) (h : Pf Γ (Link V p T i b) e) :
    Pf Γ (Link V p T I b) (max d (max e (2^246))+12) := by
  let P := eqAt V p i I
  have R := C.A.map (Force.addContext Γ P)
  have refl := pad (ap (C.A.here.refl p b) vp) (show _ ≤ 2^245 by decide)
  have si : Pf (P::Γ) P (2^245) := get List.mem_cons_self
  have so := Power.Recode.Common.MixedHistory.replace R (Order.extra P vp) si
    (Order.extra P refl) (Order.extra P h)
  exact pad (cutAt same so (eqSize ..) (linkBound ..)) (by omega)

theorem belowSequence {a : Nat} (C : Short.Rules Γ V) (vp : Pf Γ (Force.valid V p) a)
    (vr : Pf Γ (Force.valid V r) 512) (rp : Pf Γ (edge V r p) d)
    (seq : Pf Γ (History V p S Y T) e) :
    Pf Γ (History V r S Y T) (max (max a d) (max e (2^239))+1600) := by
  let A := Force.valid V p
  let B := edge V r p
  have j : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ u)
  have v : Pf (B::A::Γ) (Force.valid V p) 512 := get (.tail _ List.mem_cons_self)
  have h : Pf (B::A::Γ) (History V r S Y T) (max e (2^239)+1500) :=
    refineHistory (C.O.map j) v (carryValid j vr) (get List.mem_cons_self)
      (carryHistory j seq)
  exact pad (cutAt vp (cutAt (Order.extra A rp) h (edgeSize ..) (historySize ..))
    (of_decide_eq_true rfl) (historySize ..)) (by omega)

theorem belowEntry {a : Nat} (C : Short.Rules Γ V) (vp : Pf Γ (Force.valid V p) a)
    (vr : Pf Γ (Force.valid V r) 512) (rp : Pf Γ (edge V r p) d)
    (l : Pf Γ (Link V p T i b) e) :
    Pf Γ (Link V r T i b) (max (max a d) (max e (2^239))+1600) := by
  let A := Force.valid V p
  let B := edge V r p
  have j : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ u)
  have v : Pf (B::A::Γ) (Force.valid V p) 512 := get (.tail _ List.mem_cons_self)
  have h : Pf (B::A::Γ) (Link V r T i b) (max e (2^239)+1500) :=
    Short.belowLink (C.O.map j) v (carryValid j vr) (get List.mem_cons_self)
      (Short.carryLink j l)
  exact pad (cutAt vp (cutAt (Order.extra A rp) h (edgeSize ..) (linkBound ..))
    (of_decide_eq_true rfl) (linkBound ..)) (by omega)

structure Window (Γ : List (HF.Formula n)) (w V : Site n)
    (E κ Z h₀ σ S Y T : Fin n) : Prop extends Base Γ w V κ Z h₀ where
  trn : Transport Γ w V E κ
  ord : Pf Γ (ordinalFormula κ) (2^241)
  short : Pf Γ (.mem σ κ) (2^241)
  hist : Pf Γ (History V Z S Y T) (2^248+2^241)

theorem Window.map (s : Window Γ w V E κ Z h₀ σ S Y T) (k : Force.extend f Γ Δ) :
    Window Δ (w.map f) (V.map f) (f E) (f κ) (f Z) (f h₀) (f σ) (f S) (f Y) (f T) := by
  have a := carry k s.ord
  rw [Order.Compose.renOrd] at a
  exact ⟨s.toBase.map k,s.trn.map k,a,carry k s.short,carryHistory k s.hist⟩

theorem Window.check (s : Window Γ w V E κ Z h₀ σ S Y T)
    (lt : Pf Γ (.mem j σ) 512) (ci : Pf Γ (checkAt i j) 512) :
    Pf Γ (entry E i i) (2^248+2^242) := by
  have low := Order.Compose.trans s.ord s.short lt
  let A := HF.Formula.mem j κ
  let B := checkAt i j
  have k : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ u)
  have b : Pf (B::A::Γ) (entry E i i) (2^248) :=
    (s.trn.map k).check (a:=j) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad ((b.inlineProof (Order.extra A ci)).inlineProof low) (by decide)

theorem Window.adjust (s : Window Γ w V E κ Z h₀ σ S Y T)
    (vr : Pf Γ (Force.valid w r) 512) (first : Pf Γ (entry E i i) (2^248+2^242))
    (last : Pf Γ (entry E I I) (2^248+2^242))
    (same : Pf Γ (eqAt w r i I) (2^248+2^242)) :
    Pf Γ (eqAt V r i I) (2^248+2^243) := by
  let A := entry E i i
  let B := entry E I I
  let D := eqAt w r i I
  have j : Force.extend id Γ (D::B::A::Γ) :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ (.tail _ u))
  have e : Pf (D::B::A::Γ) (eqAt V r i I) (2^246+200) :=
    (s.trn.map j).equal (x:=i) (y:=I) (carryValid j vr)
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
      (get List.mem_cons_self)
  exact pad (cutAt first (cutAt (Order.extra A last)
    (cutAt (Order.extra B (Order.extra A same)) e (eqSize ..) (eqSize ..))
    (graphSize ..) (eqSize ..)) (graphSize ..) (eqSize ..)) (by decide)

theorem Window.hits (s : Window Γ w V E κ Z h₀ σ S Y T)
    (M : Mark Γ w V Z T X σ E p a i b u)
    (vh : Pf Γ (Force.valid w h) 512) (hp : Pf Γ (edge w h p) (2^245))
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) (2^245))
    (rh : Pf Γ (edge V r h) (2^245)) :
    Pf Γ (Link V r T i u) (2^247) := by
  have rp := ap (ap (ap (ap (ap (s.later.O.trans p h r) (s.ramps.up M.valid))
    (s.ramps.up vh)) vr) rh) (s.ramps.edgeUp vh M.valid hp)
  exact pad (usePromise M.row vr rz rp) (by decide)

theorem lowerEquality {a : Nat} (C : Short.Rules Γ V) (vp : Pf Γ (Force.valid V p) a)
    (vr : Pf Γ (Force.valid V r) 512) (rp : Pf Γ (edge V r p) d)
    (eq : Pf Γ (eqAt V p x y) e) :
    Pf Γ (eqAt V r x y) (max (max a d) (max e (2^245))+16) := by
  let A := Force.valid V p
  have j := Force.addContext Γ A
  have v : Pf (A::Γ) (Force.valid V p) 512 := get List.mem_cons_self
  have out := (C.A.map j).lowerEq v (Order.extra A vr) (Order.extra A rp) (Order.extra A eq)
  exact pad (cutAt vp out (of_decide_eq_true rfl) (eqSize ..)) (by unfold Force.T; omega)

theorem Window.laterMatch (s : Window Γ w V E κ Z h₀ σ S Y T)
    (M : Mark Γ w V Z T X σ E p a i b u)
    (N : Mark Γ w V Z T X σ E P A I b' u')
    (vh : Pf Γ (Force.valid w h) 512)
    (hp : Pf Γ (edge w h p) (2^245)) (hP : Pf Γ (edge w h P) (2^245))
    (same : Pf Γ (eqAt w h i I) (2^248+2^242))
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) (2^245))
    (rh : Pf Γ (edge V r h) (2^245)) :
    Pf Γ (eqAt V r u u') (2^248+2^246) := by
  have first := s.check (pad M.lt (by decide)) (pad M.check (by decide))
  have last := s.check (pad N.lt (by decide)) (pad N.check (by decide))
  have eq := s.adjust vh first last same
  have old := lowerEquality s.later (s.ramps.up vh) vr rh eq
  have l := s.hits M vh hp vr rz rh
  have u' := s.hits N vh hP vr rz rh
  have a := belowSequence s.later s.live vr rz s.hist
  exact pad (entries s.later vr a (adjustFirst s.later vr old l) u') (by decide)

local notation "indexCost" => (2^248+30000)
local notation "matchCost" => (2^248+2^246+2^245+3000)

theorem Window.matching (s : Window Γ w V E κ Z h₀ σ S Y T)
    (M : Mark Γ w V Z T X σ E p a i b u)
    (N : Mark Γ w V Z T X σ E P A I b' u')
    (vh : Pf Γ (Force.valid w h) 512) (low : Pf Γ (edge w h h₀) (2^245))
    (hp : Pf Γ (edge w h p) (2^245)) (hP : Pf Γ (edge w h P) (2^245))
    (same : Pf Γ (eqAt w h i I) (2^248+2^242)) :
    Pf Γ (eqAt w h b b') (2^248+2^246+2^245) := by
  refine s.trn.reflect s.ramps s.early s.later s.live s.low s.cut vh low
    (pad M.name (by decide)) (pad N.name (by decide)) ?_
  intro m Δ f j r vr rz rh
  exact (s.map j).laterMatch (M.map j) (N.map j) (carryValid j vh)
    (carryEdge j hp) (carryEdge j hP) (carryEq j same) vr rz rh

theorem Window.paired (s : Window Γ w V E κ Z h₀ σ S Y T)
    (vq : Pf Γ (Force.valid w q) 512) (vr : Pf Γ (Force.valid w r) 512)
    (low : Pf Γ (edge w r h₀) (2^245)) (rq : Pf Γ (edge w r q) (2^239))
    (one : Observed Γ w V Z T X σ E q x y indexCost)
    (two : Observed Γ w V Z T X σ E r x z indexCost) :
    Pf Γ (eqAt w r y z) matchCost := by
  obtain ⟨p,a,i,b,u,M,qp,ix,by'⟩ := one.row
  obtain ⟨p',a',i',b',u',N,rp,jx,bz⟩ := two.row
  have ra := chainJoin s.early.O M.valid vq vr rq qp
  have ix' := s.early.A.lowerEq vq vr rq ix
  have by₁ := s.early.A.lowerEq vq vr rq by'
  have mid := ap (ap (ap (s.early.A.here.trans r i x i') vr) ix') (flipEq s.early.A vr jx)
  have join := s.matching M N vr low (pad ra (by decide)) (pad rp (by decide))
    (pad mid (by decide))
  have yb := flipEq s.early.A vr by₁
  have yb' := ap (ap (ap (s.early.A.here.trans r y b b') vr) yb) join
  exact pad (ap (ap (ap (s.early.A.here.trans r y b' z) vr) yb') bz) (by decide)

private theorem singleAt (tab : Table Γ w V Z T S σ X E F)
    (s : Window Γ w V E κ Z h₀ σ S Y T) :
    Single Γ w h₀ F (matchCost+10000) := by
  have C := s.early
  intro m Δ f k p i x y vp base left right
  refine pad (Decide.regular (σ:=two x y) (d:=matchCost+8100) (C.A.map k) vp (.eq 0 1)
    (by decide) ?_) (by decide)
  intro n₁ Γ₁ f₁ j₁ v vv low deny
  rw [SetArithmetic.two_map] at deny
  have k₁ := comp k j₁
  have L := C.map k₁
  have vp₁ := carryValid j₁ vp
  have l := Short.belowLink L.O vp₁ vv (pad low (by decide)) (Short.carryLink j₁ left)
  have r := Short.belowLink L.O vp₁ vv (pad low (by decide)) (Short.carryLink j₁ right)
  refine pad ((tab.map k₁).observe (d:=matchCost+4500) L vv (pad l (by decide)) ?_) (by decide)
  intro n₂ Γ₂ f₂ j₂ s₂ vs sv o₁
  have k₂ := comp k₁ j₂
  have M := C.map k₂
  have vv₂ := carryValid j₂ vv
  have r₂ := Short.belowLink M.O vv₂ vs sv (Short.carryLink j₂ r)
  refine pad ((tab.map k₂).observe (d:=matchCost+200) M vs (pad r₂ (by decide)) ?_) (by decide)
  intro n₃ Γ₃ f₃ j₃ t vt ts o₂
  have all := comp k₂ j₃
  have back := comp j₂ j₃
  have vs' := carryValid j₃ vs
  have vv₃ := carryValid j₃ vv₂
  have tv := chainJoin (C.O.map all) vv₃ vs' vt ts (carryEdge j₃ sv)
  have vp₃ := carryValid (comp j₁ back) vp
  have last := carryEdge back low
  have first := carryEdge (comp j₁ back) base
  have bp := chainJoin (C.O.map all) (carryValid all s.low) vp₃ vt
    (chainJoin (C.O.map all) vp₃ vv₃ vt tv last) first
  have e := (s.map all).paired vs' vt (pad bp (by decide)) ts (o₁.map j₃) o₂
  have no := Decide.carryNotEq (w:=((w.map f).map f₁)) (p:=v) (x:=f₁ x) (y:=f₁ y) back deny
  exact pad (Decide.denyEq vt tv no e) (by decide)

theorem Table.single (tab : Table Γ w V Z T S σ X E F)
    (s : Window Γ w V E κ Z h₀ σ S Y T) :
    Pf Γ (tr h₀ w.carrier w.order (three F S X) (functional 0)) (2^248+2^247) := by
  exact pad (Single.force (singleAt tab s) s.early.O s.low S X) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end

/-! # Comparing the marked sequence with the given history

After the earlier rule returns a move, the marked history has a graph
representative U with image L. To compare L with T at a later condition
below Z and h, first project and find a mark, then lift back. -/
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

open Atoms.EqLogic (carryEq)
open GraphKit.Orders (cutF)
open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Short.Inject (flipEq)
variable {κ h h₀ o k J I s A P L U X' : Fin n}
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem changeTable (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p F U) d) (link : Pf Γ (Link w p F i b) e) :
    Pf Γ (Link w p U i b) (max (max d e) (2^246)+16) := by
  let A := eqAt w p F U
  have h := Force.addContext Γ A
  have R := C.A.map h
  have v := carryValid h vp
  have e₀ : Pf (A::Γ) (eqAt w p F U) 512 := get List.mem_cons_self
  have self (j : Fin n) : Pf (A::Γ) (eqAt w p j j) (2^245) :=
    pad (ap (R.here.refl p j) v) (by decide)
  have now : EqualAt (A::Γ) w p (three F i b) (three U i b) (2^245) :=
    ⟨Fin.cases (pad e₀ (by decide)) (Fin.cases (self i) (fun _ => self b)),
      Fin.cases (pad (R.symmetry v e₀) (by decide)) (Fin.cases (self i) (fun _ => self b))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have out := ap (now.transfer R v (by decide) sm) (Order.extra A link)
  exact pad (cutAt eq out (eqSize ..) (linkBound ..)) (by omega)

structure Bridge (Γ : List (HF.Formula n)) (w V : Site n)
    (E κ Z h₀ σ S Y T X F h U L : Fin n) : Prop where
  window : Window Γ w V E κ Z h₀ σ S Y T
  par : Pf Γ (checkAt S σ) 512
  marks : Dense Γ w V Z T h₀ σ X E F
  high : Pf Γ (Force.valid w h) 512
  start : Pf Γ (edge w h h₀) (2^239)
  pair : Pf Γ (entry E U L) 0
  eq : Pf Γ (eqAt w h F U) (2^246)

theorem Bridge.map (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L) (k : Force.extend f Γ Δ) :
    Bridge Δ (w.map f) (V.map f) (f E) (f κ) (f Z) (f h₀) (f σ) (f S)
      (f Y) (f T) (f X) (f F) (f h) (f U) (f L) :=
  ⟨s.window.map k,carryCheck k s.par,Dense.map s.marks k,carryValid k s.high,
    carryEdge k s.start,carry k s.pair,carryEq k s.eq⟩

theorem Bridge.represented (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (vp : Pf Γ (Force.valid w p) 512) (ph : Pf Γ (edge w p h) (2^246))
    (lt : Pf Γ (.mem j σ) 24) (ci : Pf Γ (checkAt i j) 24)
    (name : Pf Γ (entry E b u) 2048) (row : Pf Γ (Link w p F i b) (2^248+9100)) :
    Pf Γ (Link V p L i u) (2^248+2^243) := by
  have eq := s.window.early.A.lowerEq s.high vp ph s.eq
  have hit := changeTable s.window.early vp eq row
  have fixed := s.window.check (pad lt (by decide)) (pad ci (by decide))
  let A := entry E i i
  let B := Link w p U i b
  have k : Force.extend id Γ (B::A::Γ) := Atoms.EqLogic.keep fun _ t => .tail _ (.tail _ t)
  have out : Pf (B::A::Γ) (Link V p L i u) (2^248+200) :=
    (s.window.trn.map k).link (x:=i) (carryValid k vp) (pad (carry k s.pair) (by decide))
      (get (.tail _ List.mem_cons_self)) (pad (carry k name) (by decide)) (get List.mem_cons_self)
  exact pad (cutAt fixed (cutAt (Order.extra A hit) out (linkBound ..) (linkBound ..))
    (graphSize ..) (linkBound ..)) (by unfold Force.T; decide)

theorem Bridge.twoReadings (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (vp : Pf Γ (Force.valid w p) 512) (ph : Pf Γ (edge w p h) (2^246))
    (lt : Pf Γ (.mem j σ) 24) (ci : Pf Γ (checkAt i j) 24)
    (name : Pf Γ (entry E b u) 2048) (row : Pf Γ (Link w p F i b) (2^248+9100))
    (pr : Pf Γ (promised V Z T p i u) 512)
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) (2^246))
    (rp : Pf Γ (edge V r p) (2^245)) (same : Pf Γ (eqAt V r I i) (2^247))
    (hist : Pf Γ (History V r S X' L) (2^247))
    (one : Pf Γ (Link V r L I x) (2^247)) (two : Pf Γ (Link V r T I y) (2^247)) :
    Pf Γ (eqAt V r x y) (2^248+2^244) := by
  have D := s.window.later
  have known := s.represented vp ph lt ci name row
  have left := belowEntry D (s.window.ramps.up vp) vr rp known
  have right := usePromise pr vr rz rp
  have later := belowSequence D s.window.live vr rz s.window.hist
  have first := entries D vr hist (adjustFirst D vr same one) left
  have last := entries D vr later right (adjustFirst D vr same two)
  exact pad (ap (ap (ap (D.A.here.trans r x u y) vr) first) last) (by decide)

theorem Bridge.agreeCheck (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (vr : Pf Γ (Force.valid V r) 512) (rz : Pf Γ (edge V r Z) (2^244))
    (rh : Pf Γ (edge V r h) (2^244))
    (lt : Pf Γ (.mem j σ) 24) (ci : Pf Γ (checkAt i j) 24)
    (same : Pf Γ (eqAt V r I i) 512)
    (hist : Pf Γ (History V r S X' L) (2^245))
    (one : Pf Γ (Link V r L I x) (2^246+4096))
    (two : Pf Γ (Link V r T I y) (2^246+4096))
    (vo : Pf Γ (Force.valid V o) 512) (ro : Pf Γ (edge V r o) (2^239))
    (no : Pf Γ (Decide.notEq V o x y) 512) : Pf Γ .bot (2^249+2^246+2^244) := by
  have D := s.window
  refine pad (D.ramps.project (d:=2^249+2^246+1024) vr s.high (pad rh (by decide)) ?_)
    (by decide)
  intro n₁ Δ f k a va cut ah
  have R := s.map k
  have vh := carryValid k s.high
  have ah₀ := chainJoin R.window.early.O R.window.low vh va ah (carryEdge k s.start)
  let P := edge (w.map f) a (f h₀)
  have l := Force.addContext Δ P
  have kl := comp k l
  refine pad (Exclusion.cut ah₀ (edgeSize ..)
    (s.marks (d:=2^248+2^247) kl (f j) (f i) a (carry kl lt) (carryCheck kl ci)
      (Order.extra P va) (get List.mem_cons_self) ?_)) (by decide)
  intro n₂ Θ g m p b u vp pa name _ row pr
  have path := comp kl m
  have lm := comp l m
  have N := s.map path
  have va' := carryValid lm va
  have vr' := carryValid path vr
  have c := shiftCut lm cut
  refine pad (N.window.ramps.lift (d:=2^248+2^245) vr' va' c vp pa ?_) (by decide)
  intro n₃ Ξ d t v vv vt vp'
  have all := comp path t
  have B := s.map all
  have C := B.window.later
  have back := comp lm t
  have va₂ := carryValid back va
  have vh₂ := carryValid all s.high
  have vp₂ := carryValid t vp
  have vr₂ := carryValid all vr
  have pa₂ := carryEdge t pa
  have ah₂ := carryEdge back ah
  have ph := chainJoin B.window.early.O vh₂ va₂ vp₂ pa₂ ah₂
  have vz := chainJoin C.O B.window.live vr₂ vv vt (carryEdge all rz)
  have same₂ := carryEq all same
  have e := C.A.lowerEq vr₂ vv vt same₂
  have seq := belowSequence C vr₂ vv vt (carryHistory all hist)
  have l₁ := belowEntry C vr₂ vv vt (Short.carryLink all one)
  have l₂ := belowEntry C vr₂ vv vt (Short.carryLink all two)
  have ok := carry t pr
  rw [promisedMap] at ok
  have row₂ := Short.carryLink t row
  have image := carry t name
  have eq := B.twoReadings vp₂ (pad ph (by decide)) (carry all lt) (carryCheck all ci)
    image row₂ ok vv (pad vz (by decide)) vp' (pad e (by unfold Force.T; decide))
    (pad seq (by decide)) (pad l₁ (by decide)) (pad l₂ (by decide))
  have vo₂ := carryValid all vo
  have t₀ := chainJoin C.O vo₂ vr₂ vv vt (carryEdge all ro)
  have no₂ := Decide.carryNotEq (w:=V) (p:=o) (x:=x) (y:=y) all no
  exact pad (Decide.denyEq vv t₀ no₂ eq) (by decide)

theorem Bridge.agrees (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (vh : Pf Γ (Force.valid V h) 512)
    (vp : Pf Γ (Force.valid V p) 512) (pz : Pf Γ (edge V p Z) 512)
    (ph : Pf Γ (edge V p h) 512) (hist : Pf Γ (History V p S X' L) (2^241)) :
    Coordinates.Agrees Γ V p S L T (2^249+2^247) := by
  intro m Δ f k r I x y vr rp inside one two
  have R := s.map k
  have D := R.window.later
  refine pad (Decide.regular (σ:=SetArithmetic.two x y) (d:=2^249+2^247-1000)
    D.A vr (.eq 0 1) (by decide) ?_) (by decide)
  intro m₁ Θ g j v vv rv no
  rw [SetArithmetic.two_map] at no
  have path := comp k j
  have C := s.window.later.map path
  have vr' := carryValid j vr
  have old := Foundation.carryMem j inside
  have idx := lower C.A vr' vv rv old
  refine pad (Normal.readMember (e:=2^249+2^246+2^244+128)
    C.E C.O vv (carryCheck path s.par) idx ?_) (by decide)
  intro m₂ Ξ l t o a i vo ov lt ck ei
  have all := comp path t
  have jt := comp j t
  have N := s.map all
  have A := N.window
  have Q := A.later
  have vv₁ := carryValid t vv
  have vr₁ := carryValid jt vr
  have vp₁ := carryValid all vp
  have rv₁ := carryEdge t rv
  have rp₁ := carryEdge jt rp
  have oy := chainJoin Q.O vr₁ vv₁ vo ov rv₁
  have op' := chainJoin Q.O vp₁ vr₁ vo oy rp₁
  have oz := chainJoin Q.O A.live vp₁ vo op' (carryEdge all pz)
  have oh := chainJoin Q.O (carryValid all vh) vp₁ vo op' (carryEdge all ph)
  have l₁ := Short.carryLink jt one
  have l₂ := Short.carryLink jt two
  have l₃ := belowEntry Q vr₁ vo oy l₁
  have l₄ := belowEntry Q vr₁ vo oy l₂
  have seq := belowSequence Q vp₁ vo op' (carryHistory all hist)
  have deny := Decide.carryNotEq (w:=((V.map f).map g)) (p:=v) (x:=g x) (y:=g y) t no
  exact pad (N.agreeCheck vo (pad oz (by decide)) (pad oh (by decide)) lt ck ei
    (pad seq (by decide)) (pad l₃ (by decide)) (pad l₄ (by decide))
    vv₁ (pad ov (by decide)) deny) (by decide)

theorem Bridge.equalAt (s : Bridge Γ w V E κ Z h₀ σ S Y T X F h U L)
    (vp : Pf Γ (Force.valid V p) 512)
    (pz : Pf Γ (edge V p Z) (2^245)) (ph : Pf Γ (edge V p h) (2^245))
    (hist : Pf Γ (History V h S X' L) (2^248+200)) :
    Pf Γ (eqAt V p L T) (2^249+2^247+2^242) := by
  have D := s.window
  have vh := D.ramps.up s.high
  have seq := belowSequence D.later vh vp ph hist
  have src := belowSequence D.later D.live vp pz D.hist
  let A := History V p S X' L
  let B := History V p S Y T
  let C := edge V p Z
  let Q := edge V p h
  let H := Force.valid V h
  let Δ := H::Q::C::B::A::Γ
  have k : Force.extend id Γ Δ :=
    Atoms.EqLogic.keep fun _ u => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ u))))
  have first : Pf Δ A (2^241) := get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have last : Pf Δ B (2^241) := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have v : Pf Δ (Force.valid V p) 512 := carryValid k vp
  have read : Coordinates.Agrees Δ V p S L T (2^249+2^247) :=
    (s.map k).agrees (X':=X') (get List.mem_cons_self) v
      (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self)) first
  have e : Pf Δ (eqAt V p L T) (2^249+2^247+2^241) :=
    Coordinates.sameHistory' (D.later.map k) v read first last
  have u := cutAt (Order.extra Q (Order.extra C (Order.extra B (Order.extra A vh))))
    e (of_decide_eq_true rfl) (eqSize ..)
  have q := cutAt (Order.extra C (Order.extra B (Order.extra A ph))) u (edgeSize ..) (eqSize ..)
  have c := cutAt (Order.extra B (Order.extra A pz)) q (edgeSize ..) (eqSize ..)
  have b := cutAt (Order.extra A src) c (historySize ..) (eqSize ..)
  exact pad (cutAt seq b (historySize ..) (eqSize ..)) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end
