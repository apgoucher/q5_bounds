import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCone
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortLookup

/-! # The ground relation of decisions below an upper condition

An index x and a condition y qualify when y forces an entry of S
at a check of x, with output a child active in Y at y itself.
For a singleton-tagged Y, its own lookup therefore supplies the
origin of the output. The registration has four free parameters.
Its bounding set only needs to contain the product of I and F. -/
set_option pp.maxSteps 1800
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq carryActive)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Order.Compose (Hit Goal done iffF)
open GroundRules (Ready Rule)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {W : Site n} {f : Fin n → Fin m} {rules : List Rule}
  {v z y j b x r c u I J F R B Y S : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Source.Forcing.Realize.Critical (forceDepth)
open Hierarchy.FirstHead (renameAtomic)

def fields (W : Site n) (Y S x y j b : Fin n) :=
  andF (checkAt j x) (andF (Atoms.EqLogic.active W y b Y) (Link W y S j b))

def decision (W : Site n) (Y S x y : Fin n) :=
  let f : Fin n → Fin (n+2) := Fin.succ ∘ Fin.succ
  ex (ex (fields (W.map f) (f Y) (f S) (f x) (f y) 1 0))

def selects (W : Site n) (Y S r : Fin n) :=
  let f : Fin n → Fin (n+2) := Fin.succ ∘ Fin.succ
  ex (ex (andF (op 1 0 (f r)) (decision (W.map f) (f Y) (f S) 1 0)))

def describes (W : Site n) (Y S B R : Fin n) :=
  HF.Formula.all (iffF (.mem 0 R.succ)
    (andF (.mem 0 B.succ) (selects (W.map Fin.succ) Y.succ S.succ 0)))

theorem fieldsMap (f : Fin n → Fin m) : rename f (fields W Y S x y j b) =
    fields (W.map f) (f Y) (f S) (f x) (f y) (f j) (f b) := by
  simp only [fields,Line.rename_and,Decide.renCheck,Link,tr,renameAtomic,SetArithmetic.three_map]
  rfl

theorem decisionMap (f : Fin n → Fin m) : rename f (decision W Y S x y) =
    decision (W.map f) (f Y) (f S) (f x) (f y) := by
  simp only [decision,Line.rename_ex,fieldsMap]
  rfl

theorem selectsMap (f : Fin n → Fin m) : rename f (selects W Y S r) =
    selects (W.map f) (f Y) (f S) (f r) := by
  simp only [selects,Line.rename_ex,Line.rename_and,decisionMap]
  rfl

theorem describesMap (f : Fin n → Fin m) : rename f (describes W Y S B R) =
    describes (W.map f) (f Y) (f S) (f B) (f R) := by
  simp only [describes,iffF,rename,Line.rename_and,selectsMap]
  rfl

theorem fieldsSize (W : Site n) (Y S x y j b : Fin n) :
    depth (fields W Y S x y j b) ≤ 210 := by
  have l : depth (Link W y S j b) ≤ 182 :=
    (forceDepth (entry 0 1 2) y W.carrier W.order (three S j b)).trans (by decide +kernel)
  have a := Atoms.EqLogic.activeDepth W y b Y
  have c := Decide.CheckSeparation.checkHeight j x
  rw [fields,depth_and,depth_and]
  omega

theorem decisionSize (W : Site n) (Y S x y : Fin n) :
    depth (decision W Y S x y) ≤ 216 := by
  unfold decision
  rw [depth_ex,depth_ex]
  exact Nat.add_le_add_right (Nat.add_le_add_right (fieldsSize ..) 3) 3

theorem selectsSize (W : Site n) (Y S r : Fin n) :
    depth (selects W Y S r) ≤ 230 := by
  have h := decisionSize ((W.map Fin.succ).map Fin.succ) Y.succ.succ S.succ.succ 1 0
  have a := Decide.Graph.ordDepth (1 : Fin (n+2)) 0 r.succ.succ
  change depth (ex (ex (andF (op 1 0 r.succ.succ)
    (decision ((W.map Fin.succ).map Fin.succ) Y.succ.succ S.succ.succ 1 0)))) ≤ 230
  rw [depth_ex,depth_ex,depth_and]
  omega

theorem describesSize (W : Site n) (Y S B R : Fin n) :
    depth (describes W Y S B R) ≤ 250 := by
  have z := selectsSize (W.map Fin.succ) Y.succ S.succ 0
  simp only [describes,depth,iffF,depth_and]
  omega

def filter : HF.Formula 5 := selects ⟨1,2,1⟩ 3 4 0

def rule : Rule := Rule.separate (n:=4) filter (by decide)
  ((selectsSize ..).trans (by decide))

structure Table (Γ : List (HF.Formula n)) (W : Site n) (Y S I F B R : Fin n) : Prop where
  pairs : Normal.ProductBound Γ I F B
  law : Pf Γ (describes W Y S B R) 0

theorem Table.map (t : Table Γ W Y S I F B R) (i : Force.extend f Γ Δ) :
    Table Δ (W.map f) (f Y) (f S) (f I) (f F) (f B) (f R) :=
  ⟨Normal.ProductBound.map t.pairs i, by rw [← describesMap]; exact carry i t.law⟩

theorem Table.row (t : Table Γ W Y S I F B R) (r : Fin n) :
    Hit Γ (iffF (.mem r R) (andF (.mem r B) (selects W Y S r))) 2 := by
  have p := Hit.mk t.law ((describesSize ..).trans (by decide))
  unfold describes at p
  have u := p.atSlot r
  simp only [iffF,rename,Line.rename_and,selectsMap] at u
  exact u

private theorem separate (ready : Ready Γ rules) (paid : rule ∈ rules)
    (W : Site n) (Y S B : Fin n) :
    Pf Γ (ex (describes (W.map Fin.succ) Y.succ S.succ B.succ 0)) 10 := by
  have i : Rule.separate (n:=4) filter (by decide)
      ((selectsSize ..).trans (by decide)) ∈ rules := paid
  have h := ready.separate i B (Fin.cases W.carrier (three W.order Y S))
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,filter,selectsMap] at h
  exact h

theorem withTable (ready : Ready Γ rules) (paid : rule ∈ rules) (C : Rules Γ W)
    (un : Atoms.Equation.Unions Γ) (pwr : Order.closed n Hierarchy.FirstHead.powerLaw ∈ Γ)
    (Y S I F : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B R, Table Δ (W.map f) (f Y) (f S) (f I) (f F) B R → Pf Δ .bot d) :
    Pf Γ .bot (max 10 d+240) := by
  refine pad (Normal.withProduct (d:=max 10 d+48) I F C.E C.pair un pwr ?_) (by omega)
  intro m Δ f j H g
  let A := describes ((W.map f).map Fin.succ) (f Y).succ (f S).succ H.succ 0
  have k := Order.added A Δ
  have h := go (comp j k) H.succ 0 ⟨g.map k,get List.mem_cons_self⟩
  have sz : depth (ex A) ≤ 430 := by
    have a : depth A ≤ 250 := describesSize ..
    rw [depth_ex]; omega
  exact (separate (ready.map j) paid (W.map f) (f Y) (f S) H).exE (q:=.bot) h
    (Order.room sz) (of_decide_eq_true rfl)

private theorem addDecision (ck : Pf Γ (checkAt j x) 512)
    (act : Pf Γ (Atoms.EqLogic.active W y b Y) 512) (link : Pf Γ (Link W y S j b) d) :
    Pf Γ (decision W Y S x y) (max 512 d+72) := by
  have h : Goal Γ (decision W Y S x y) (max 512 d+72) := by
    unfold decision
    refine Goal.witness (d:=max 512 d+60) j ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=max 512 d+48) b ?_
    rw [fieldsMap,fieldsMap]
    exact ((done ck).leftRight ((done act).leftRight (done link))).raise (by omega)
  exact h ((decisionSize ..).trans (by decide))

private theorem present (xy : Pf Γ (op x y r) 0)
    (h : Pf Γ (decision W Y S x y) d) : Pf Γ (selects W Y S r) (d+48) := by
  have t : Goal Γ (selects W Y S r) (d+48) := by
    unfold selects
    refine Goal.witness (d:=d+36) x ?_
    rw [Line.rename_ex]
    refine Goal.witness (d:=d+24) y ?_
    simp only [Line.rename_and,decisionMap]
    exact ((done xy).leftRight (done h)).raise (by omega)
  exact t ((selectsSize ..).trans (by decide))

theorem Table.put (t : Table Γ W Y S I F B R) (pair : Order.pairLaw n ∈ Γ)
    (ix : Pf Γ (.mem x I) 24) (fy : Pf Γ (.mem y F) 24)
    (ck : Pf Γ (checkAt j x) 512) (act : Pf Γ (Atoms.EqLogic.active W y b Y) 512)
    (link : Pf Γ (Link W y S j b) d) : Pf Γ (entry R x y) (max 512 d+400) := by
  refine pad (Atoms.Equation.openOne (q:=entry R x y) (e:=max 512 d+300)
    (Order.makePairs pair x y) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ k xy
  have bound := t.pairs k x.succ y.succ 0 (carry k ix) (carry k fy) (pad xy (by decide))
  have h := (t.map k).row 0
  have w := carry k (addDecision ck act link)
  rw [decisionMap] at w
  have r := present xy w
  have m := ap h.right.pf (((done bound).leftRight (done r)) h.right.assume.size)
  exact pad (Decide.Graph.entryIntro xy m) (by omega)
end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
end
