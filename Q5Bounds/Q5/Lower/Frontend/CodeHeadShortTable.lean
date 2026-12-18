import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCompose

/-! # The six-parameter comparison table for short histories

Only the early and late orders, the cone and the cutoff are sent
to Separation. The tag and the two projections are existential data.
The body of the comparison is a formula about the larger order. -/
set_option pp.maxSteps 2500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
namespace Dependent.Transition
variable {n m d h e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p q z s i κ I X Y R B V H L U J T t b y a : Fin n}

namespace Short
open GraphKit.Orders (cutF)
open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W : Site n} {v u r x c l F : Fin n}

namespace Comparison
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open GraphKit (depth_and depth_ex)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {j k u' v' g a' b' : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

def under (W : Site n) (p x y : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 W.carrier.succ) (.imp (entry W.order.succ 0 x.succ)
    (.imp (entry W.order.succ 0 p.succ) (entry W.order.succ 0 y.succ))))

def side (w : Site n) (F κ p x v : Fin n) : HF.Formula n :=
  andF (andF (.mem x F) (cutF x κ v)) (andF (Force.valid w v) (edge w p v))

def fields (w W : Site n) (F κ r c l p s x y u v : Fin n) : HF.Formula n :=
  andF (op x y s) (andF (andF (op c l r) (doubleton p p l))
    (andF (andF (Force.valid w p) (checkAt c s))
      (andF (side w F κ p x u) (andF (side w F κ p y v) (under W p x y)))))

def clause (w W : Site n) (F κ r : Fin n) : HF.Formula n :=
  let g : Fin n → Fin (n+8) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘
    Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (ex (ex (ex
    (fields (w.map g) (W.map g) (g F) (g κ) (g r) 7 6 5 4 3 2 1 0))))))))

theorem underMap (f : Fin n → Fin m) :
    rename f (under W p x y) = under (W.map f) (f p) (f x) (f y) := rfl

theorem sideMap (f : Fin n → Fin m) :
    rename f (side w F κ p x v) = side (w.map f) (f F) (f κ) (f p) (f x) (f v) := by
  simp only [side,Line.rename_and,Order.Compose.renCut]
  rfl

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields w W F κ r c l p s x y u v) = fields (w.map f) (W.map f)
      (f F) (f κ) (f r) (f c) (f l) (f p) (f s) (f x) (f y) (f u) (f v) := by
  simp only [fields,Line.rename_and,Decide.renCheck,sideMap,underMap]
  rfl

theorem clauseMap (f : Fin n → Fin m) :
    rename f (clause w W F κ r) = clause (w.map f) (W.map f) (f F) (f κ) (f r) := by
  simp only [clause,Line.rename_ex,fieldsMap]
  rfl

theorem underSize (W : Site n) (p x y : Fin n) : depth (under W p x y) ≤ 30 := by
  have ht (i : Fin n) : depth (entry W.order.succ 0 i.succ) = 24 := rfl
  simp only [under,depth,ht]
  decide

theorem sideSize (w : Site n) (F κ p x v : Fin n) : depth (side w F κ p x v) ≤ 80 := by
  have h : depth (cutF x κ v) ≤ 70 := GraphKit.Orders.dep_cut ..
  simp only [side,depth_and,Force.valid,depth,Atoms.EqLogic.edgeDepth]
  omega

theorem fieldsSize (w W : Site n) (F κ r c l p s x y u v : Fin n) :
    depth (fields w W F κ r c l p s x y u v) ≤ 110 := by
  have a := sideSize w F κ p x u
  have b := sideSize w F κ p y v
  have d := underSize W p x y
  have l' : depth (doubleton p p l) ≤ 30 := of_decide_eq_true rfl
  simp only [fields,depth_and,Force.valid,depth,Decide.CheckSeparation.checkHeight,
    Decide.CheckSeparation.orderedHeight]
  omega

theorem clauseSize (w W : Site n) (F κ r : Fin n) : depth (clause w W F κ r) ≤ 140 := by
  simp only [clause,depth_ex]
  have big {d : Nat} (h : d ≤ 110) : d+3+3+3+3+3+3+3+3 ≤ 140 := by omega
  exact big (fieldsSize ..)

def test : BoundedName.Test 6 :=
  ⟨clause (n:=7) ⟨3,4,3⟩ ⟨5,6,5⟩ 1 2 0,by decide,(clauseSize ..).trans (by decide)⟩

def args (w W : Site n) (F κ : Fin n) : Fin 6 → Fin n :=
  Fin.cases F (Fin.cases κ (Fin.cases w.carrier (three w.order W.carrier W.order)))

theorem atRow (w W : Site n) (F κ r : Fin n) :
    test.atRow (args w W F κ) r = clause w W F κ r := by
  unfold BoundedName.Test.atRow test
  dsimp only
  rw [clauseMap]
  rfl

theorem params (f : Fin n → Fin m) : f ∘ args w W F κ =
    args (w.map f) (W.map f) (f F) (f κ) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))))
local notation "heightBudget" => (2^248+1000000:Nat)

theorem universal (a : Arc Γ w W F κ p x y heightBudget) :
    Pf Γ (under W p x y) (heightBudget+10) := by
  let V := Force.valid (W.map Fin.succ) 0
  let X := edge (W.map Fin.succ) 0 x.succ
  let P := edge (W.map Fin.succ) 0 p.succ
  let Θ := P :: X :: V :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Θ :=
    fun _ h => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have u := a.below j 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact ((done u).imp.imp.imp.all) ((underSize ..).trans (by decide))

private theorem sideAt (m : Pf Γ (.mem x F) 512) (c : Pf Γ (cutF x κ v) 512)
    (a : Pf Γ (Force.valid w v) 512) (e : Pf Γ (edge w p v) heightBudget) :
    Goal Γ (side w F κ p x v) (heightBudget+48) :=
  ((done m).leftRight (done c)).leftRight ((done a).leftRight (done e))

private theorem dataAt (h : Arc Γ w W F κ p x y heightBudget)
    (vs : Pf Γ (Force.valid w p) 512)
    (cx : Pf Γ (cutF x κ u) 512) (vu : Pf Γ (Force.valid w u) 512) (pu : Pf Γ (edge w p u) heightBudget)
    (cy : Pf Γ (cutF y κ v) 512) (vv : Pf Γ (Force.valid w v) 512) (pv : Pf Γ (edge w p v) heightBudget)
    (xy : Pf Γ (op x y s) 0) (check : Pf Γ (checkAt c s) 0)
    (tag : Pf Γ (doubleton p p l) 0) (o : Pf Γ (op c l r) 0) :
    Goal Γ (fields w W F κ r c l p s x y u v) (heightBudget+192) := by
  have la := sideAt h.left cx vu pu
  have lb := sideAt h.right cy vv pv
  have g := la.leftRight (lb.leftRight (done (universal h)))
  exact ((done xy).leftRight (((done o).leftRight (done tag)).leftRight
    (((done vs).leftRight (done check)).leftRight g))).raise (by decide)

theorem includeRow (h : Arc Γ w W F κ p x y heightBudget)
    (vp : Pf Γ (Force.valid w p) 512)
    (xy : Pf Γ (op x y s) 0) (check : Pf Γ (checkAt c s) 0)
    (tag : Pf Γ (doubleton p p l) 0) (o : Pf Γ (op c l r) 0) :
    Pf Γ (clause w W F κ r) (heightBudget+288) := by
  obtain ⟨u,cx,vu,pu⟩ := h.first
  obtain ⟨v,cy,vv,pv⟩ := h.second
  have ans : Goal Γ (clause w W F κ r) (heightBudget+288) := by
    unfold clause
    refine Goal.witness (d:=heightBudget+276) c ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+264) l ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+252) p ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+240) s ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+228) x ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+216) y ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+204) u ?_
    simp only [Line.rename_ex]
    refine Goal.witness (d:=heightBudget+192) v ?_
    simp only [fieldsMap]
    exact dataAt h vp cx vu pu cy vv pv xy check tag o
  exact ans ((clauseSize ..).trans (by decide))

end Comparison
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

