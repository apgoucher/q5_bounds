import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortRecords
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerShortDense
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCandidate
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeBase
/-! Project the selector graph, including the starting pair, and build the mixed condition with the prescribed cut. -/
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

open Order.Compose (small)
open Transversal (assigned assignedMap assignedSize)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.opening from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionStageCutoff
variable {b g z h i σ j' : Fin n}

open GraphKit.Orders (carrierF edgeF cutF relationF)
open Prepared.Bearing.HeadSite.PinBuild (readCarrier rawOfMember)
open Prepared.Bearing.HeadSite.Five (cutOrder)
open private LowTag.Cut.readEdge from Q5Bounds.Q5.Lower.Frontend.CodeJointLowCompare
variable {C R κ N X D B T : Fin n}

open QuotientRows (Names cost)
open HeadForcing.Dependent (Link History)
open HeadForcing.Dependent.Transition (GoodAt StepAt)
open HeadForcing.Dependent.Transition.Short (Admits Arc Earlier issue CheckedMoves)
open GraphCollect.Assemble.Gap.Early.Index.DC.First (chainJoin)
open Force (checkAt)
variable {Y : Fin n}

open GroundRules (Ready Rule)
open Order.Compose (iffF ordOfReg)
open HeadForcing.Normal (ProductBound withProduct)
open HeadForcing.Dependent.Transition (carryHistory carryPrefix)
open HeadForcing.Dependent.Transition.Short (Rules)
open Hierarchy.FirstHead (powerLaw)
open Prepared.Bearing.HeadSite.Five.Mixing (spec specMap specSize headCut mixRule)
open private Prepared.Bearing.HeadSite.Five.inRank
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open GraphKit.Orders (inLevelF)
namespace MixedHistory.Projected
variable {K₀ G E L k : Fin n} {laws : List Rule}

/-- Forget the index for purposes of inserting rows, retaining the
whole graph G for the later support and consistency proofs. -/
def body (G r j q k x h : Fin n) :=
  andF (op j q k) (andF (op k x h) (andF (.mem h G) (op q x r)))

def traced (G r : Fin n) :=
  let f : Fin n → Fin (n+5) := Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ
  ex (ex (ex (ex (ex (body (f G) (f r) 4 3 2 1 0)))))

def pick (G v t r : Fin n) := orF (op v t r) (traced G r)

def describes (G v t B E : Fin n) :=
  HF.Formula.all (iffF (.mem 0 E.succ)
    (andF (.mem 0 B.succ) (pick G.succ v.succ t.succ 0)))

theorem bodyMap (f : Fin n → Fin m) :
    rename f (body G r j q k x h) = body (f G) (f r) (f j) (f q) (f k) (f x) (f h) := by
  simp only [body,Line.rename_and]
  rfl

theorem traceMap (f : Fin n → Fin m) :
    rename f (traced G r) = traced (f G) (f r) := by
  simp only [traced,Line.rename_ex,bodyMap]
  rfl

theorem pickMap (f : Fin n → Fin m) :
    rename f (pick G v t r) = pick (f G) (f v) (f t) (f r) := by
  simp only [pick,orF,rename,traceMap]
  rfl

theorem describesMap (f : Fin n → Fin m) :
    rename f (describes G v t B E) = describes (f G) (f v) (f t) (f B) (f E) := by
  simp only [describes,iffF,rename,Line.rename_and,pickMap]
  rfl

def filter : HF.Formula 4 := pick 1 2 3 0

theorem filterSize : depth filter ≤ 80 := by decide +kernel

theorem pickSize (G v t r : Fin n) : depth (pick G v t r) ≤ 80 := by
  have h := (depth_rename (Fin.cases r (three G v t)) filter).le.trans filterSize
  unfold filter at h
  rw [pickMap] at h
  exact h

theorem describesSize (G v t B E : Fin n) : depth (describes G v t B E) ≤ 128 := by
  have h := pickSize G.succ v.succ t.succ 0
  simp only [describes,iffF,depth_and,depth]
  omega

def rule : Rule := Rule.separate (n:=3) filter (by decide) (filterSize.trans (by decide))

structure Image (Γ : List (HF.Formula n)) (w : Site n) (C G v t B E : Fin n) : Prop where
  pairs : ProductBound Γ C w.carrier B
  law : Pf Γ (describes G v t B E) 0

theorem Image.map (t' : Image Γ w C G v t B E) (k : Force.extend f Γ Δ) :
    Image Δ (w.map f) (f C) (f G) (f v) (f t) (f B) (f E) :=
  ⟨ProductBound.map t'.pairs k,by rw [← describesMap]; exact carry k t'.law⟩

theorem Image.row (t' : Image Γ w C G v t B E) (r : Fin n) :
    Hit Γ (iffF (.mem r E) (andF (.mem r B) (pick G v t r))) 2 := by
  have p := Hit.mk t'.law ((describesSize ..).trans (by decide))
  unfold describes at p
  have b := p.atSlot r
  simp only [iffF,rename,Line.rename_and,pickMap] at b
  exact b

private theorem separate (h : Ready Γ laws) (paid : rule ∈ laws) (G v t B : Fin n) :
    Pf Γ (ex (describes G.succ v.succ t.succ B.succ 0)) 8 := by
  have j : Rule.separate (n:=3) filter (by decide) (filterSize.trans (by decide)) ∈ laws := paid
  have k := h.separate j B (three G v t)
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,filter,pickMap] at k
  exact k

theorem withImage (h : Ready Γ laws) (paid : rule ∈ laws) (Z : Region Γ w θ H b M)
    (pwr : Order.closed n powerLaw ∈ Γ) (C G v t : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B E, Image Δ (w.map f) (f C) (f G) (f v) (f t) B E → Pf Δ .bot d) :
    Pf Γ .bot (max 8 d+240) := by
  refine pad (withProduct (d:=max 8 d+48) C w.carrier Z.env.ground.equality Z.pair
    Z.un pwr ?_) (by omega)
  intro m Δ f k D rows
  let P := describes (f G).succ (f v).succ (f t).succ D.succ 0
  have j := Order.added P Δ
  have ans := go (comp k j) D.succ 0 ⟨ProductBound.map rows j,get List.mem_cons_self⟩
  have sz : depth (ex P) ≤ 430 := by
    have a : depth P ≤ 128 := describesSize ..
    rw [depth_ex]; omega
  exact (separate (h.map k) paid (f G) (f v) (f t) D).exE
    (q:=.bot) ans (Order.room sz) (of_decide_eq_true rfl)

private theorem tracedRow (key : Pf Γ (op j q k) 0) (row : Pf Γ (op k x h) 0)
    (mem : Pf Γ (.mem h G) (2^240+500)) (tag : Pf Γ (op q x r) 0) :
    Goal Γ (traced G r) (2^240+632) := by
  unfold traced
  refine Goal.witness (d:=2^240+620) j ?_
  simp only [Line.rename_ex,bodyMap]
  refine Goal.witness (d:=2^240+608) q ?_
  simp only [Line.rename_ex,bodyMap]
  refine Goal.witness (d:=2^240+596) k ?_
  simp only [Line.rename_ex,bodyMap]
  refine Goal.witness (d:=2^240+584) x ?_
  rw [Line.rename_ex,bodyMap]
  refine Goal.witness (d:=2^240+572) h ?_
  rw [bodyMap]
  exact (done key).leftRight ((done row).leftRight ((done mem).leftRight (done tag)))

private theorem Image.within (t' : Image Γ w C G v t B E)
    (vq : Pf Γ (.mem q C) 512) (vx : Pf Γ (Force.valid w x) 512)
    (tag : Pf Γ (op q x r) 0) : Pf Γ (.mem r B) 2400 := by
  let A := HF.Formula.mem q C
  let X := Force.valid w x
  have k := comp (Force.addContext Γ A) (Force.addContext _ X)
  have val := t'.pairs k q x r (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (pad (Order.extra X (Order.extra A tag)) (by decide))
  exact pad ((val.inlineProof (Order.extra A vx)).inlineProof vq) (by decide)

private theorem Image.write (t' : Image Γ w C G v t B E)
    (pair : Order.pairLaw n ∈ Γ) (vq : Pf Γ (.mem q C) 512) (vx : Pf Γ (Force.valid w x) 512)
    (insert : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (op (f q) (f x) r) 0 → Pf Δ (pick (f G) (f v) (f t) r) (2^240+650)) :
    Pf Γ (entry E q x) (2^240+900) := by
  refine pad (Atoms.Equation.openOne (q:=entry E q x) (e:=2^240+810) (Order.makePairs pair q x)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ i pr
  have row := (t'.map i).row 0
  have a := (t'.map i).within (carry i vq) (carryValid i vx) pr
  have b := insert i 0 pr
  have yes := ap row.right.pf (((done a).leftRight (done b)) row.right.assume.size)
  exact pad (Decide.Graph.entryIntro pr yes) (by decide)

theorem Image.initial (t' : Image Γ w C G v t B E)
    (pair : Order.pairLaw n ∈ Γ) (vv : Pf Γ (.mem v C) 512) (vt : Pf Γ (Force.valid w t) 512) :
    Pf Γ (entry E v t) (2^240+900) := by
  refine t'.write pair vv vt ?_
  intro m Δ f i r tag
  have sz := (pickSize (f G) (f v) (f t) r).trans (by decide : 80 ≤ 430)
  unfold pick at sz
  exact pad (Greatest.Permutation.Switch.left tag sz) (by decide)

theorem Image.fromTable (t' : Image Γ w C G v t B E)
    (pair : Order.pairLaw n ∈ Γ) (vq : Pf Γ (.mem q C) 512) (vx : Pf Γ (Force.valid w x) 512)
    (key : Pf Γ (op j q k) 0) (row : Pf Γ (op k x h) 0)
    (mem : Pf Γ (.mem h G) (2^240+500)) : Pf Γ (entry E q x) (2^240+900) := by
  refine t'.write pair vq vx ?_
  intro m Δ f i r tag
  have sz := (pickSize (f G) (f v) (f t) r).trans (by decide : 80 ≤ 430)
  have tr := tracedRow (j:=f j) (q:=f q) (k:=f k) (x:=f x) (h:=f h) (G:=f G)
    (carry i key) (carry i row) (carry i mem) tag
  unfold pick at sz
  have z : depth (traced (f G) r) ≤ 430 := by
    unfold orF at sz
    simp only [depth] at sz
    omega
  exact pad (Greatest.Permutation.Switch.right (tr z) sz) (by decide)

private theorem cut (Z : Region Γ w θ H b M) (S : Slice Γ θ β σ C R κ)
    (vv : Pf Γ (.mem v C) 512) (h : Pf Γ (spec z M v C w.carrier θ E) 0) :
    Pf Γ (cutF z θ v) (2^158) := by
  let P := HF.Formula.mem v C
  let V := Order.Compose.level b M
  have i := comp (Force.addContext Γ P) (Force.addContext _ V)
  have a := Z.map i
  have lo := Prepared.Bearing.HeadSite.Five.inRank (D:=C) (s:=θ) (y:=v)
    (pad (S.map i).choice.carrier (by decide)) (get (.tail _ List.mem_cons_self))
  have c := headCut a.env (ordOfReg a.lo.reg) (ordOfReg a.hi.reg)
    (pad a.lt (by decide)) (get List.mem_cons_self) (Order.extra V (Order.extra P h)) lo
  exact pad ((c.inlineProof (Order.extra P Z.hi.lev)).inlineProof vv) (by decide)

theorem withCandidate (ready : Ready Γ laws) (paid : mixRule ∈ laws)
    (Z : Region Γ w θ H b M) (S : Slice Γ θ β σ C R κ)
    (vv : Pf Γ (.mem v C) 512) (E : Fin n)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z, Pf Δ (spec z (f M) (f v) (f C) (f w.carrier) (f θ) (f E)) 0 →
        Pf Δ (cutF z (f θ) (f v)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^158)+64) := by
  let P := spec 0 M.succ v.succ C.succ w.carrier.succ θ.succ E.succ
  let D := cutF 0 θ.succ v.succ
  have i := Order.added P Γ
  have h : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have c := cut (z:=0) (E:=E.succ) (Z.map i) (S.map i) (carry i vv) h
  have j := Force.addContext (P :: Γ.map (rename Fin.succ)) D
  have z := go (comp i j) 0 (Order.extra D h) (get List.mem_cons_self)
  have ans := Greatest.Permutation.cite (Q:=.bot) c
    ((GraphKit.Orders.dep_cut ..).trans (by decide)) (of_decide_eq_true rfl) z
  have sz : depth (ex P) ≤ 430 := by
    have a : depth P ≤ 150 := specSize ..
    rw [depth_ex]; omega
  have sep := Prepared.Bearing.HeadSite.Five.Mixing.separate
    (ready _ paid) M v C w.carrier θ E
  exact pad (sep.exE (q:=.bot) ans (Order.room sz) (of_decide_eq_true rfl)) (by omega)

/-- All registered tails are covered wherever their selector is active.
For the initial pair the selector is exactly the retained head v. -/
def Secures (Γ : List (HF.Formula n)) (w : Site n) (C E z : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ q x, Pf Δ (.mem q (f C)) 512 → Pf Δ (Force.valid (w.map f) x) 512 →
      Pf Δ (entry (f E) q x) (2^240+900) →
      Pf Δ (covers (w.map f) (f z) q x) (2^242)

theorem Secures.map (h : Secures Γ w C E z) (i : Force.extend f Γ Δ) :
    Secures Δ (w.map f) (f C) (f E) (f z) := fun j => h (comp i j)

theorem Image.covered (t' : Image Γ w C G v t B E)
    (pair : Order.pairLaw n ∈ Γ) (ok : Secures Γ w C E z) :
    Records.Covered Γ w C G z := by
  intro m Δ f i j q k x r vq vx key row mem
  have hit := (t'.map i).fromTable (Decide.Graph.carryPair i pair) vq vx key row mem
  exact pad (ok i q x vq vx hit) (by decide)

theorem Image.first (t' : Image Γ w C G v t B E)
    (Z : Region Γ w θ H b M) (low : LowTag.Cut Γ t θ H p)
    (high : Force.Preorder Γ w) (vv : Pf Γ (.mem v C) 512)
    (vt : Pf Γ (Force.valid w t) 512) (vz : Pf Γ (Force.valid w z) 512)
    (cz : Pf Γ (cutF z θ v) 0) (ok : Secures Γ w C E z) :
    Pf Γ (edge w z t) (2^244) := by
  have l : LowTag.Cut Γ z θ H v :=
    ⟨Z.lo,⟨pad cz (by decide),small (GraphKit.Orders.dep_cut ..)⟩,low.incl⟩
  have zv := (l.projects (w:=w) Z.hi Z.lt Z.table Z.pair vz).2.2
  have zz := ap (high.refl z) vz
  have cv : Pf Γ (covers w z v t) (2^242) :=
    ok (Atoms.EqLogic.keep (fun _ h => h)) v t vv vt (t'.initial Z.pair vv vt)
  let P := covers w z v t
  have e := useCover (w:=w) (q:=z) (a:=v) (s:=t) (get (Γ:=P :: Γ) List.mem_cons_self)
    (Order.extra P vz) (Order.extra P zz) (Order.extra P zv)
  exact pad (e.inlineProof cv) (by decide)

structure Verified (Γ : List (HF.Formula n)) (w : Site n) (C E z : Fin n) : Prop where
  valid : Pf Γ (Force.valid w z) moveBudget
  secure : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    Pf Δ (Force.valid (w.map f) (f z)) 512 → Secures Δ (w.map f) (f C) (f E) (f z)

/-- The only remaining obligations for the explicit mixed set. -/
def Safe (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n}
    {θ H u β M t y σ C R κ p X D U B T K₀ L G F E z},
    Query Ω Γ α θ H u β M t y σ C R κ p X D →
    Names Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ X U B T →
    ∀ i a s v, (Pf Γ (.mem i σ) 24 ∨ i = σ) → Pf Γ (checkAt a i) 24 →
      Pf Γ (.mem v C) 512 → Pf Γ (entry R v p) (2^239+18) →
      Pf Γ (History ⟨C,R,α 16⟩ v a X s) (2^247) →
      Pf Γ (GoodAt ⟨C,R,α 16⟩ v a s U B T D) (2^247) →
    Records.Table Γ ⟨C,R,θ,targetSite α,u,σ,y⟩ i v s K₀ L G →
    Image Γ (targetSite α) C G v t F E →
    Pf Γ (spec z M v C (α 14) θ E) 0 → Pf Γ (cutF z θ v) 0 →
    Verified Γ (targetSite α) C E z

def fees : List Rule := [rule,mixRule]

theorem Safe.bound (paid : ∀ r ∈ fees, closedAtInput r.sentence ∈ Ω)
    (safe : Safe Ω) : Records.Bound Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T K₀ L G a names i b s v hi cb vv vp hist ok tab e go
  have h : Ready Γ fees := fun r hr => BoundedName.receipt a.scope (paid r hr) _ List.mem_cons_self
  refine pad (withImage (d:=max moveBudget e + 2^242) h List.mem_cons_self
    a.zone a.paid.basis.power C G v t ?_) (by omega)
  intro m Δ f j F E image
  have r := a.map j
  refine pad (withCandidate (d:=max moveBudget e+2^240) (h.map j)
    (.tail _ List.mem_cons_self) r.zone r.slice (carry j vv) E ?_) (by omega)
  intro o Ξ g l z desc cz
  have jl := comp j l
  have r' := a.map jl
  have hi' : Pf Ξ (.mem (g (f i)) (g (f σ))) 24 ∨ g (f i) = g (f σ) := by
    rcases hi with lt | eq
    · have lt' := carry jl lt
      exact .inl lt'
    · exact .inr (congrArg (g ∘ f) eq)
  have vv' := carry jl vv
  have vp' := carry jl vp
  have image' := image.map l
  have cb' := carryCheck jl cb
  have hist' := carryHistory jl hist
  have ok' := carryPrefix jl ok
  have valid := safe r' (names.map jl) (g (f i)) (g (f b)) (g (f s)) (g (f v)) hi'
    cb' vv' vp' hist' ok'
    (tab.map jl) image' desc cz
  let P := Force.valid (targetSite ((g ∘ f) ∘ α)) z
  have k := Force.addContext Ξ P
  have vz : Pf (P :: Ξ) P 512 := get List.mem_cons_self
  have r'' := r'.map k
  have image'' := image'.map k
  have guard : Secures (P :: Ξ) (targetSite ((g ∘ f) ∘ α)) (g (f C)) (g E) z :=
    valid.secure k vz
  have first := image''.first r''.zone r''.start.cut (Union.preorderAt r''.scope)
    (Order.extra P vv') r''.live vz (Order.extra P cz) guard
  have reply := go (comp jl k) z vz (pad (Order.extra P cz) (by decide)) first
    (image''.covered r''.zone.pair guard)
  exact pad (Greatest.Permutation.cite (Q:=.bot) valid.valid
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) reply) (by unfold moveBudget; omega)

theorem Safe.history (paid : ∀ r ∈ Records.rule :: fees, closedAtInput r.sentence ∈ Ω)
    (safe : Safe Ω) : HistoryClosure Ω :=
  Mixing.history (Records.Bound.mixing (paid _ List.mem_cons_self)
    (safe.bound (fun r hr => paid r (.tail _ hr))))

end MixedHistory.Projected

open Greatest.Permutation (cite pairInj changeFirst)
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
namespace MixedHistory.Projected
variable {G E L K₀ F k J : Fin n}

private theorem fromBody (eq : Order.EqEnv Γ)
    (h' : Hit Γ (body G r j q k x h) 0) (tag : Pf Γ (op p y r) 24) :
    Pf Γ (op j p k) 14000 ∧ Pf Γ (entry G k y) 14000 := by
  unfold body at h'
  obtain ⟨qp,xy⟩ := pairInj eq h'.right.right.right.pf tag
  have a := changeFirst eq (op (1:Fin 3) 0 2) (of_decide_eq_true rfl) (two j k) qp
    h'.left.pf
  have e := Decide.Graph.entryIntro h'.right.left.pf h'.right.right.left.pf
  have b := changeFirst eq (entry (1:Fin 3) 2 0) (of_decide_eq_true rfl) (two G k) xy e
  exact ⟨pad a (by decide),pad b (by decide)⟩

private theorem openTrace (h : Hit Γ (traced G r) e)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j q k x a, Hit Δ (body (f G) (f r) j q k x a) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max e d + 240) := by
  unfold traced at h
  refine pad (Union.single (Q:=.bot) (d:=d+192) h (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₁ h₁ _
  refine pad (Union.single (Q:=.bot) (d:=d+144) h₁ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₂ h₂ _
  refine pad (Union.single (Q:=.bot) (d:=d+96) h₂ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₃ h₃ _
  refine pad (Union.single (Q:=.bot) (d:=d+48) h₃ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₄ h₄ _
  refine pad (Union.single (Q:=.bot) (d:=d) h₄ (of_decide_eq_true rfl) ?_) (by omega)
  intro _ j₅ h₅ _
  exact go (comp j₁ (comp j₂ (comp j₃ (comp j₄ j₅)))) 4 3 2 1 0 h₅

private theorem splitHere (eq : Order.EqEnv Γ)
    (tag : Pf Γ (op p y r) 24) (hit : Pf Γ (pick G v t r) 256)
    (initial : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f v) (f p)) 0 → Pf Δ (.eq (f t) (f y)) 0 → Pf Δ .bot d)
    (past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j k, Pf Δ (op j (f p) k) 0 → Pf Δ (entry (f G) k (f y)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+16000) := by
  let P := op v t r
  have i := Force.addContext Γ P
  have no : Pf Γ (P.imp .bot) (d+1024) := by
    have a : Pf (P :: Γ) (op v t r) 0 := get List.mem_cons_self
    obtain ⟨vp,ty⟩ := pairInj (eq.map i) a (Order.extra P tag)
    let A := HF.Formula.eq v p
    let B := HF.Formula.eq t y
    have j := comp (Force.addContext (P :: Γ) A) (Force.addContext _ B)
    have h := initial (comp i j) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    have z := cite (Q:=.bot) (Order.extra A ty) (of_decide_eq_true rfl) (of_decide_eq_true rfl) h
    have out := cite (Q:=.bot) vp (of_decide_eq_true rfl) (of_decide_eq_true rfl) z
    exact out.impI.enlarge (of_decide_eq_true rfl) (by omega)
  have tr : Hit Γ (traced G r) (d+1100) :=
    ⟨pad (ap hit no) (by omega), of_decide_eq_true rfl⟩
  refine pad (openTrace (d:=d+15000) tr ?_) (by omega)
  intro m Δ f j a b k x h witness
  have tag' : Pf Δ (op (f p) (f y) (f r)) 24 := carry j tag
  obtain ⟨key,row⟩ := fromBody (eq.map j) witness tag'
  let A := op a (f p) k
  let B := entry (f G) k (f y)
  have l := comp (Force.addContext Δ A) (Force.addContext _ B)
  have ans := past (comp j l) a k (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have z := cite (Q:=.bot) (Order.extra A row) (of_decide_eq_true rfl) (of_decide_eq_true rfl) ans
  exact pad (cite key (of_decide_eq_true rfl) (of_decide_eq_true rfl) z) (by omega)

theorem Image.split (img : Image Γ w C G v t B E) (eq : Order.EqEnv Γ)
    (hit : Pf Γ (entry E p y) e)
    (initial : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Pf Δ (.eq (f v) (f p)) 0 → Pf Δ (.eq (f t) (f y)) 0 → Pf Δ .bot d)
    (past : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ j k, Pf Δ (op j (f p) k) 0 → Pf Δ (entry (f G) k (f y)) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max e d+16200) := by
  unfold entry at hit
  refine pad (Atoms.Equation.openOne (q:=.bot) (e:=d+16000) hit
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ i law
  have a := Hit.mk law (of_decide_eq_true rfl)
  have h := (((img.map i).row 0).left.ap a.right.pf).right.pf
  exact splitHere (eq.map i) a.left.pf (pad h (by decide))
    (fun j => initial (comp i j)) (fun j => past (comp i j))

end MixedHistory.Projected

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
