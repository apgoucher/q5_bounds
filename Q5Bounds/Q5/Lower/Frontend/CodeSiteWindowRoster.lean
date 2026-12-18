import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullHead
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullRank
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseOriginStep
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTrigger

/-! Install an independent singleton row at an unused ordinal. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done bounded)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid)
open Decide
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U W M x y c p j q a l H s t r v u θ β : Fin n} {α : Fin 19 → Fin n}

open Order.Compose (small)
open Transversal (assigned)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF cutF)
open Q5Bounds.Frontend.SetProof.Order (extra)
variable {C R κ N X D B T : Fin n}

open GraphKit.Orders (stepF coordinateF)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
variable {k : Fin n}
open GraphKit.Orders (inLevelF dep_in)
open Prepared.Bearing.HeadSite.Five.Mixing (typedSize packageType)
namespace Insert

open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
open private Common.diagonal from Q5Bounds.Q5.Lower.Frontend.CodeSitePowerCommonLift
open private Order.Compose.Joint.GuardRow.put Order.Compose.Joint.GuardRow.witness
  Order.Compose.Joint.GuardRow.withRow from Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRow
open Prepared.Bearing.HeadSite.Five.Mixing (contain subGuard)
open Order.Compose.Joint.Ordinals (asRelation rawJoin)
open GraphKit.Orders (dep_relation)

/-- The consumer of the fresh row needs a condition and its actual assignment. -/
def Need (Γ : List (HF.Formula n)) (w : Site n) (H σ p y : Fin n) (d : Nat) : Prop :=
  ∀ {k} {Ξ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Ξ →
    ∀ h i, Pf Ξ (.mem i (g σ)) 48 → Pf Ξ (.mem h (g H)) 48 →
    Pf Ξ (Force.valid (w.map g) h) 512 → Pf Ξ (edge (w.map g) h (g p)) 512 →
    Pf Ξ (assigned (w.map g) (g σ) h i (g y)) 512 → Pf Ξ .bot d

theorem Need.map (k : Need Γ w H σ p y d) (i : Force.extend f Γ Δ) :
    Need Δ (w.map f) (f H) (f σ) (f p) (f y) d := fun j => k (comp i j)

open private NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel

theorem Fresh.singleton (h : Fresh Γ p s q z σ i y a)
    (iy : Pf Γ (inLevelF y σ) 0) (ia : Pf Γ (inLevelF a σ) 0) :
    Pf Γ (Order.Compose.raw s) (2^120+256) := by
  let P := HF.Formula.mem 0 s.succ
  have ext := added P Γ
  have u := h.map ext
  have r := moveRow (x:=0) u.laws.ground.equality u.one u.row
    (get (Γ:=P :: Γ.map (rename Fin.succ)) List.mem_cons_self)
  have v := (done r).leftRight ((done u.coord).leftRight ((done u.index).leftRight
    ((done (Rank.carryIn ext iy)).leftRight (done (Rank.carryIn ext ia)))))
  have typed := packageType (Hit.mk (v (typedSize ..)) (typedSize ..))
  have ranks := singletonRanks h.laws.ground h.one
  have indices := singletonIndices h.laws.ground h.one h.row h.index
  have sz := small (depthRaw s)
  rw [Order.Compose.rawEq] at sz ⊢
  exact pad (((done typed).imp.all.leftRight ((done ranks).leftRight (done indices))) sz) (by decide)

/-- The diagram of the order may use either the rank where a row is
inserted, or a higher rank. Only the carrier and the rule for writing
edges are needed from the order description. -/
structure Window (Γ : List (HF.Formula n)) (w : Site n) (θ H b : Fin n) : Prop where
  lo : CheckRank.Frame Γ θ H
  env : Order.Compose.Joint.Ordinals.Inputs Γ
  pair : pairLaw n ∈ Γ
  un : Atoms.Equation.Unions Γ
  high : θ = b ∨ ∃ M, CheckRank.Frame Γ b M ∧ Pf Γ (.mem θ b) 24
  carrier : Pf Γ (describes carrierF w.carrier b) 128
  post : ∀ {k d} {Ξ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Ξ →
    ∀ {p q}, Pf Ξ (GraphKit.Orders.relationF (g b) p q) d →
    Pf Ξ (GraphKit.Orders.relationF (g b) q q) d →
    Pf Ξ (entry (g w.order) p q) (max d 512 + 256)

theorem Window.map (Z : Window Γ w θ H b) (j : Force.extend f Γ Δ) :
    Window Δ (w.map f) (f θ) (f H) (f b) := by
  have c := carry j Z.carrier
  rw [describes,Line.rename_comp,SetArithmetic.two_map] at c
  refine ⟨Z.lo.map j,Z.env.map j,Graph.carryPair j Z.pair,Z.un.map j,?_,c,
    fun i => Z.post (comp j i)⟩
  rcases Z.high with e | ⟨M,u,v⟩
  · exact .inl (congrArg f e)
  · exact .inr ⟨f M,u.map j,carry j v⟩

private theorem Window.write (Z : Window Γ w θ H b) {x y : Fin n}
    (i : Pf Γ (GraphKit.Orders.relationF b x y) d)
    (j : Pf Γ (GraphKit.Orders.relationF b y y) d) :
    Pf Γ (entry w.order x y) (max d 512 + 256) :=
  Z.post (Atoms.EqLogic.keep fun _ m => m) i j

theorem Fresh.finish (h : Fresh Γ p s q z σ i y a) (Z : Window Γ w θ H b)
    (hist : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b p p) 0)
    (iy : Pf Γ (inLevelF y σ) 0) (ia : Pf Γ (inLevelF a σ) 0)
    (ea : Pf Γ (empty a) 0) (iq : Pf Γ (inLevelF q θ) 0) (m : Pf Γ (.mem z q) 120)
    (go : Need Γ w H σ p y d) : Pf Γ .bot (max d (2^220)+2^209) := by
  have rs := h.singleton iy ia
  have rawS : Hit (Order.Compose.raw s :: Γ) (Order.Compose.raw s) 72 := ⟨get List.mem_cons_self,small (depthRaw ..)⟩
  have ext := Force.addContext Γ (Order.Compose.raw s)
  have rawQ := rawJoin (Z.env.map ext) (h.map ext).split
    ((unpack step).right.right.left.shiftRaw ext) rawS
  have high : Pf Γ (inLevelF q b) (2^120) := by
    rcases Z.high with eq | ⟨M,t,lt⟩
    · rw [eq] at iq
      exact pad iq (by decide)
    · exact pad (mono t.ground (ordOfReg t.reg)
        (NameChild.existsLevel (unpack step).left.pf) lt iq) (by decide)
  have k := h.refineStep hist step high
    (pad (rawQ.inlineProof rs) (by decide))
  have pq := asRelation (pad hist (by decide)) (pad k (by decide))
  have diag := asRelation (pad hist (by decide)) (pad (stepSelf k) (by decide))
  have link := Z.write pq
    (asRelation (pad hist (by decide)) (pad step (by decide)))
  have self := Z.write diag diag

  have bound : depth carrierF ≤ 420 := (dep_relation 1 0 0).trans (by decide)
  have valid := (Order.spec Z.carrier q bound).2
  rw [Order.renameCarrier] at valid
  have vq : Pf Γ (Force.valid w q) (2^200+37) := ap valid diag
  have mq := memOfIn (Z.lo.ground.uniformAt (ordOfReg Z.lo.reg)) Z.lo.lev iq
  let A := Force.valid w q
  let B := HF.Formula.mem q H
  let C := edge w q p
  let D := assigned w σ q i y
  have u := contain m h.row
  have v := Transversal.assignedIntro (w:=w) (u:=q) (h:=q) (z:=a) (σ:=σ) (i:=i) (y:=y)
    (get (Γ:=A :: Γ) List.mem_cons_self) (Order.extra A self)
    (Order.extra A (pad ea (by decide))) (Order.extra A (pad u (by decide)))
  have e : Force.extend id Γ (D :: C :: B :: A :: Γ) := Atoms.EqLogic.keep fun _ i =>
    .tail _ (.tail _ (.tail _ (.tail _ i)))
  have out := go e q i (pad (carry e h.index) (by decide))
    (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t := out.inlineProof (Order.extra C (Order.extra B v))
  exact pad (((t.inlineProof (Order.extra B (Order.extra A link))).inlineProof
    (Order.extra A mq)).inlineProof vq) (by omega)

open private Order.Compose.Joint.regularRow from Q5Bounds.Q5.Lower.Frontend.ForcingJointRank

theorem install (Z : Window Γ w θ H b)
    (hist : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b p p) 0)
    (ip : Pf Γ (inLevelF p θ) 0) (coord : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ θ) 0) (ii : Pf Γ (.mem i σ) 0) (limit : Pf Γ (Order.Compose.idx p σ i) 24)
    (iy : Pf Γ (inLevelF y σ) 0) (ia : Pf Γ (inLevelF a σ) 0)
    (ea : Pf Γ (empty a) 0) (go : Need Γ w H σ p y d) :
    Pf Γ .bot (max d (2^222)+2^210) := by
  apply pad (d:=max 4 (max (2^149) (max d (2^220)+2^209+2^120)+3)+48+600) _ (by omega)
  refine Order.Compose.Joint.GuardRow.withRow (Q:=.bot) Z.pair σ i y a
    (of_decide_eq_true rfl) ?_
  intro m Δ f k z row
  have drow := Order.Compose.Joint.regularRow (Z.map k).lo (carry k lt)
    (Hit.mk row (of_decide_eq_true rfl)) (carry k ii) (Rank.carryIn k iy) (Rank.carryIn k ia)
  refine Order.Compose.Joint.GuardRow.witness (Q:=.bot) (Atoms.Equation.makeSet (Z.map k).pair z z)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro Θ e s
  have bnd := singletonLevel ((Z.map k).map e).lo (t:=0) (z:=z.succ) s (Rank.carryIn e drow)
  refine Order.Compose.Joint.GuardRow.put (Q:=.bot) bnd (small (dep_in ..)) (of_decide_eq_true rfl) ?_
  intro Φ l ins
  have a₁ := comp k (comp e l)
  have j := Z.map a₁
  refine Order.Compose.Joint.GuardRow.withUnion (Q:=.bot) j.env j.pair j.un j.lo.reg (Rank.carryIn a₁ ip) ins (of_decide_eq_true rfl) ?_
  intro r Ξ g' u q union iq
  have ke := comp (comp e l) u
  have all := comp k ke
  have z₁ := Z.map all
  have yp := Rank.carryIn all iy
  have ap := Rank.carryIn all ia
  have st := stepCarry all step
  have single : Pf Ξ (doubleton (g' z.succ) (g' z.succ) (g' 0)) 0 := carry (comp l u) s
  have member := z₁.env.ground.equality.leftMem (pad single (by decide))
  have mem := ((Hit.mk (subGuard union).2 (of_decide_eq_true rfl)).atSlot (g' z.succ)).ap member
  have cc := carry all coord
  rw [renCoord] at cc
  have args : Fresh Ξ (g' (f p).succ) (g' 0) q (g' z.succ) (g' (f σ).succ)
      (g' (f i).succ) (g' (f y).succ) (g' (f a).succ) := ⟨z₁.env,single,carry ke row,
    Order.Compose.Joint.GuardRow.covered union,pad (subGuard union).1 (by decide),carry all limit,cc,carry all ii⟩
  have hst := carry all hist
  rw [Order.renameHistory] at hst
  exact args.finish z₁ hst st yp ap
    (carry all ea) iq (pad mem.pf (by decide)) (go.map all)

/-- The old allIndices law supplies a strict bound i on the indices at σ.
Since i belongs to σ, i itself may be used for the new row. -/
private theorem choose (Z : Window Γ w θ H b)
    (hist : Pf Γ (history g b) 0) (step : Pf Γ (stepF g b p p) 0)
    (ip : Pf Γ (inLevelF p θ) 0) (co : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ θ) 0) (iy : Pf Γ (inLevelF y σ) 0)
    (ea : Pf Γ (empty a) 0) (go : Need Γ w H σ p y d) :
    Pf Γ .bot (max d (2^223)+2^211) := by
  have h := (unpack step).right.right.left.fields.right.right.atSlot σ
  simp only [rename,renCoord,Order.Compose.indices,Line.rename_ex,Line.rename_and,renIdx] at h
  have data : Hit Γ (Order.Compose.indices p σ) 123 := h.ap co
  have e := Union.opening data
  let A := HF.Formula.mem 0 σ.succ
  let E := inLevelF a.succ σ.succ
  have h₀ := data.opened.left.pf
  have v := (Z.map e).lo.below (pad (carry e lt) (by decide))
  have rank := fromLower v.ground v.ordinal v.existsLevel
    (lowerOfBound h₀ (CheckRank.emptyBound (y:=a.succ) (pad (carry e ea) (by decide)) 0))
  let Θ := andF (.mem 0 σ.succ) (Order.Compose.idx p.succ σ.succ 0) :: Γ.map (rename Fin.succ)
  have k := comp (Force.addContext Θ A) (Force.addContext _ E)
  have j := comp e k
  have gh := carry j hist
  rw [Order.renameHistory] at gh
  have cc := carry j co
  rw [renCoord] at cc
  have z := install (Z.map j) gh (stepCarry j step) (Rank.carryIn j ip) cc
    (carry j lt) (i:=0) (get (.tail _ List.mem_cons_self)) (carry k data.opened.right.pf)
    (Rank.carryIn j iy) (a:=a.succ) (get List.mem_cons_self) (carry j ea) (go.map j)
  refine pad (data.elim (p:=.bot) (e:=max d (2^222)+2^210+2^103) ?_ (of_decide_eq_true rfl)) (by omega)
  exact (done ((z.inlineProof (Order.extra A rank)).inlineProof h₀)).raise (by omega)

theorem fromWindow (Z : Window Γ w θ H b)
    (hist : Hit Γ (ex (Order.witness b p p)) 513) (ip : θ = b ∨ Pf Γ (.mem p H) (2^108))
    (co : Pf Γ (coordinateF σ) 0) (lt : Pf Γ (.mem σ θ) 0)
    (iy : Pf Γ (inLevelF y σ) (2^200)) (zero : Pf Γ (ex (empty 0)) 512)
    (go : Need Γ w H σ p y d) :
    Pf Γ .bot (max d (2^246)+2^241) := by
  have k := Union.opening hist
  let A := history (0 : Fin (n+1)) b.succ
  let B := stepF 0 b.succ p.succ p.succ

  let X := inLevelF p.succ θ.succ
  let Y := inLevelF y.succ σ.succ
  let Θ := Order.witness b p p :: Γ.map (rename Fin.succ)
  have j : Force.extend id Θ (Y :: X :: B :: A :: Θ) :=
    Atoms.EqLogic.keep fun _ m => .tail _ (.tail _ (.tail _ (.tail _ m)))
  have h := comp k j
  have z : Hit (Y :: X :: B :: A :: Θ) (ex (empty 0)) 512 :=
    ⟨carry h zero,of_decide_eq_true rfl⟩
  have l := Union.opening z
  have g := comp h l
  have gh : Pf (Y :: X :: B :: A :: Θ) A 0 :=
    get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have gi := carry l gh
  unfold A at gi
  rw [Order.renameHistory] at gi
  have cc := carry g co
  rw [renCoord] at cc
  have st : Pf (Y :: X :: B :: A :: Θ) B 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have xv : Pf (Y :: X :: B :: A :: Θ) X 0 := get (.tail _ List.mem_cons_self)
  have yv : Pf (Y :: X :: B :: A :: Θ) Y 0 := get List.mem_cons_self
  have x := choose (Z.map g) gi (stepCarry l st) (Rank.carryIn (σ:=Fin.succ) l xv) cc
    (carry g lt) (Rank.carryIn (σ:=Fin.succ) l yv) (a:=0) z.opened.pf (go.map g)
  have a := z.elim (p:=.bot) (e:=max d (2^223)+2^211) (done x) (of_decide_eq_true rfl)
  have pa : Pf Θ X (2^109) := by
    rcases ip with eq | mem
    · subst θ
      exact pad (unpack hist.opened.right.pf).left.pf (by decide)
    · exact pad (Rank.carryIn k (inOfMem Z.lo.lev mem)) (by decide)
  have s := a.inlineProof (Order.extra X (Order.extra B (Order.extra A (Rank.carryIn k iy))))
  have b₁ := s.inlineProof (Order.extra B (Order.extra A pa))
  have b₂ := b₁.inlineProof (Order.extra A hist.opened.right.pf)
  refine pad (hist.elim (p:=.bot) (e:=max d (2^224)+2^212+2^201) ?_ (of_decide_eq_true rfl)) (by omega)
  exact (done (b₂.inlineProof hist.opened.left.pf)).raise (by omega)

theorem start (Z : Region Γ w θ H b M)
    (vr : Pf Γ (Force.valid w p) 512) (ip : Pf Γ (.mem p H) (2^108))
    (co : Pf Γ (coordinateF σ) 0) (lt : Pf Γ (.mem σ θ) 0)
    (iy : Pf Γ (inLevelF y σ) (2^200)) (zero : Pf Γ (ex (empty 0)) 512)
    (go : Need Γ w H σ p y d) :
    Pf Γ .bot (max d (2^246)+2^241) := by
  apply fromWindow (b:=b) _ (Common.diagonal Z vr) (.inr ip) co lt iy zero go
  refine ⟨Z.lo,Z.env,Z.pair,Z.un,.inr ⟨M,Z.hi,Z.lt⟩,Z.table.carrier,?_⟩
  intro _ _ _ _ f _ _ a c
  exact (Z.map f).table.write (Z.map f).pair a c

end Insert

theorem Region.roster (Z : Region Γ w θ H b M) (co : Pf Γ (coordinateF σ) 0)
    (lt : Pf Γ (.mem σ θ) 0) (z : Pf Γ (ex (empty 0)) 512)
    (below : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (.mem y (f u)) 48 → Pf Δ (inLevelF y (f σ)) (2^200)) :
    Roster Γ w u H σ := by
  intro m d Δ f e j p ju ph vp go
  have cc := carry e co
  rw [renCoord] at cc
  exact Insert.start (Z.map e) vp ph cc (carry e lt) (below e j ju) (carry e z) go

theorem Query.roster (h : Query Ω Γ α θ H u β M t y σ C R κ p X D) :
    Roster Γ (targetSite α) u H σ := by
  refine h.zone.roster h.slice.coord h.slice.below h.paid.zero ?_
  intro m Δ f e y mem
  have k := h.map e
  have r := (Hit.mk k.size (small (boundedDepth ..))).atSlot y
  rw [rename,renIn] at r
  have l := k.zone.lo.below (pad k.slice.below (by decide))
  exact pad (mono l.ground l.ordinal l.existsLevel k.slice.above (r.ap mem).pf) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
