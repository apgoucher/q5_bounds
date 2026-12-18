import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraph
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCompose

/-! # Publishing and reading checked indices at a common condition -/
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
open Transversal (assigned assignedMap assignedSize)
open Decide (carryCheck)
open Decide.Graph (carryPair)
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open Hierarchy.FirstHead (renameAtomic)
open Atoms.Equation (joinIntro)
open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Union.single from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionFilterRead
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private PathName.replace from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDecode
open Power.Recode.Common (downIndex Agreement)

structure Mark (Γ : List (HF.Formula n)) (w : Site n) (σ E p a i b u : Fin n) : Prop where
  valid : Pf Γ (Force.valid w p) 512
  lt : Pf Γ (.mem a σ) 512
  check : Pf Γ (checkAt i a) 512
  name : Pf Γ (entry E u b) 512
  row : Pf Γ (assigned w σ p a u) 512

theorem Mark.map (h : Mark Γ w σ E p a i b u) (k : Force.extend f Γ Δ) :
    Mark Δ (w.map f) (f σ) (f E) (f p) (f a) (f i) (f b) (f u) := by
  have r := carry k h.row
  rw [assignedMap] at r
  exact ⟨carryValid k h.valid,carry k h.lt,carryCheck k h.check,carry k h.name,r⟩

/-- Open the seven existential witnesses of either kind of index record. -/
theorem readSeven {P : HF.Formula (n+7)} (row : Hit Γ (ex (ex (ex (ex (ex (ex (ex P))))))) 51)
    (go : ∀ {Δ : List (HF.Formula (n+7))}, Force.extend (fun i => i.succ.succ.succ.succ.succ.succ.succ) Γ Δ →
      Hit Δ P 0 → Pf Δ .bot d) : Pf Γ .bot (d+600) := by
  refine pad (Union.single (Q:=.bot) (d:=d+432) row (of_decide_eq_true rfl) ?_) (by omega)
  intro _ i h₁ s₁
  refine pad (Union.single (d:=d+360) h₁ s₁ ?_) (by omega)
  intro _ j h₂ s₂
  refine pad (Union.single (d:=d+288) h₂ s₂ ?_) (by omega)
  intro _ k h₃ s₃
  refine pad (Union.single (d:=d+216) h₃ s₃ ?_) (by omega)
  intro _ l h₄ s₄
  refine pad (Union.single (d:=d+144) h₄ s₄ ?_) (by omega)
  intro _ u h₅ s₅
  refine pad (Union.single (d:=d+72) h₅ s₅ ?_) (by omega)
  intro _ v h₆ s₆
  refine pad (Union.single (d:=d) h₆ s₆ ?_) (by omega)
  intro Ξ e h _
  exact go (comp i (comp j (comp k (comp l (comp u (comp v e)))))) h

private theorem read (row : Hit Γ (test.atRow (params w σ E) r) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z c p a i b u, Hit Δ (fields (w.map f) (f σ) (f E) (f r) z c p a i b u) 0 →
      Pf Δ .bot d) : Pf Γ .bot (d+600) := by
  rw [evalRow] at row
  unfold clause at row
  exact readSeven row fun h v => go h 6 5 4 3 2 1 0 v

theorem put (h : Name Γ w σ E H F) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op z c r) d) (tag : Pf Γ (doubleton p p c) d)
    (v : Pf Γ (Force.valid w p) d) (low : Pf Γ (entry E u b) d)
    (lt : Pf Γ (.mem a σ) d) (chk : Pf Γ (checkAt i a) d)
    (pr : Pf Γ (pairAt w p i b z) d) (go : Pf Γ (assigned w σ p a u) d) :
    Pf Γ (.mem r F) (d+292) := by
  have row : Order.Compose.Goal Γ (fields w σ E r z c p a i b u) (d+168) := by
    unfold fields
    exact ((done go).leftRight ((done pr).leftRight ((done o).leftRight ((done tag).leftRight
      ((done v).leftRight ((done lt).leftRight ((done chk).leftRight (done low)))))))).raise
      (by omega)
  have ok : Order.Compose.Goal Γ (clause w σ E r) (d+252) := by
    unfold clause
    refine Order.Compose.Goal.witness (d:=d+240) z ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+228) c ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+216) p ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+204) a ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+192) i ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+180) b ?_
    simp only [Line.rename_ex,fieldsMap]
    refine Order.Compose.Goal.witness (d:=d+168) u ?_
    rw [fieldsMap]
    exact row
  rw [←evalRow] at ok
  exact pad (h.put (e:=d+252) l (ok ((depth_rename ..).le.trans
    (test.size.trans (by decide))))) (by omega)

/-- Both index graphs publish the same tagged pair. The client supplies
only the final membership deduction for its own row predicate. -/
theorem publishIndexTag {I : Fin n} (C : Short.Rules Γ w)
    (bi : Pf Γ (Atoms.Equation.bounded w I S) 24) (gr : HeadForcing.Dependent.Transition.Ground Γ w I Y H)
    (vp : Pf Γ (Force.valid w p) 512) (parent : Pf Γ (checkAt S σ) 512)
    (lt : Pf Γ (.mem a σ) 512) (ck : Pf Γ (checkAt i a) 512)
    (y : Pf Γ (Atoms.EqLogic.active w p b Y) 512)
    (post : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z c r, Pf Δ (pairAt (w.map f) (f p) (f i) (f b) z) (2^248+6200) →
      Pf Δ (doubleton (f p) (f p) c) 0 → Pf Δ (op z c r) 0 →
      Pf Δ (.mem r (f H)) (2^246+3200) → Pf Δ (.mem r (f F)) (2^248+6492)) :
    Pf Γ (Link w p F i b) (2^248+9000) := by
  obtain ⟨D,M,L,ε,bd,mix,union,c⟩ := gr.data
  have ix := Decide.Graph.realiseAt w p C.E C.pair C.zero C.uniq parent lt ck
  have xI := (Atoms.Equation.child (w:=w) (D:=I) (s:=p) (u:=i)
    (Order.extra (Atoms.EqLogic.active w p i S) bi) (Force.get List.mem_cons_self)).inlineProof ix
  have yD := (Atoms.Equation.child (w:=w) (D:=D) (s:=p) (u:=b)
    (Order.extra (Atoms.EqLogic.active w p b Y) bd) (Force.get List.mem_cons_self)).inlineProof y
  have xl := joinIntro union (C.E.leftMem mix) xI
  have yl := joinIntro union (C.E.rightMem mix) yD
  have sz := Source.Forcing.Realize.Critical.forceDepth (entry 0 1 2)
    p w.carrier w.order (three F i b)
  have n₂ : depth (entry (0:Fin 3) 1 2) = 24 := by decide +kernel
  rw [n₂] at sz
  refine pad (c.withPair (Q:=Link w p F i b) (d:=2^248+8000)
    (k:=2^246) C.A C.O C.E C.pair vp (pad xl (by decide)) (pad yl (by decide))
    (sz.trans (by decide)) ?_) (by decide)
  intro m Δ f j z pr room
  let A := C.A.map j
  let O := C.O.map j
  have pair := carryPair j C.pair
  have v := carryValid j vp
  unfold Link tr
  rw [renameAtomic,SetArithmetic.three_map]
  let P := doubleton (f p).succ (f p).succ 0
  let Q := op z.succ.succ 1 0
  let Θ := P :: Δ.map (rename Fin.succ)
  let Ξ := Q :: Θ.map (rename Fin.succ)
  have k := Order.added P Δ
  have l := Order.added Q Θ
  have g := comp k l
  have tag : Pf Ξ (doubleton (f p).succ.succ (f p).succ.succ 1) 0 :=
    carry l (Force.get (u:=P) List.mem_cons_self)
  have o : Pf Ξ Q 0 := Force.get List.mem_cons_self
  have pr' := carryAt g pr
  rw [SetArithmetic.three_map] at pr'
  have posted := post (comp j g) z.succ.succ 1 0 pr' tag o (room g 1 0 tag o)
  have vg := carryValid g v
  have active := Filter.activateAt vg vg (pad (ap ((O.map g).refl _) vg) (by decide))
    tag (Decide.Graph.entryIntro o posted) (by decide)
  have size := (Atoms.EqLogic.activeDepth (w.map f) (f p) z (f F)).trans (by decide : _ ≤ 430)
  have ac := (Order.makePairs (Decide.Graph.carryPair k pair) z.succ 0).exE
    (q:=rename Fin.succ (Atoms.EqLogic.active (w.map f) (f p) z (f F))) (e:=2^248+6800)
    (by rw [Line.rename_comp]; exact pad active (by decide))
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename]; exact size))
  have act := (Atoms.Equation.makeSet pair (f p) (f p)).exE (q:=Atoms.EqLogic.active (w.map f) (f p) z (f F)) ac
    (of_decide_eq_true rfl) (Order.room size)
  exact pad (link A O v pr (Decide.childMember A v act)) (by unfold Force.T; omega)

theorem Table.insert (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (edge : Pf Γ (entry E u b) (2^246))
    (parent : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem a σ) 512) (ck : Pf Γ (checkAt i a) 512)
    (y : Pf Γ (Atoms.EqLogic.active w p b Y) 512) (go : Pf Γ (assigned w σ p a u) (2^246)) :
    Pf Γ (Link w p F i b) (2^248+9000) := by
  obtain ⟨I,H,bi,gr,db⟩ := tab.witnesses
  refine publishIndexTag C bi gr vp parent lt ck y ?_
  intro _ _ f j z c r pr tag o room
  have moved := carry j go
  rw [assignedMap] at moved
  exact put (d:=2^248+6200) (carryName db j) (pad room (by decide))
    (pad o (by decide)) (pad tag (by decide)) (pad (carryValid j vp) (by decide))
    (pad (carry j edge) (by decide)) (pad (carry j lt) (by decide))
    (pad (carryCheck j ck) (by decide)) pr (pad moved (by decide))

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem Table.inspect (tab : Table Γ w S σ Y E F) (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (obs : Pf Γ (Atoms.EqLogic.active w q z F) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p a i b u, Mark Δ (w.map f) (f σ) (f E) p a i b u →
      Pf Δ (edge (w.map f) (f q) p) (2^239) →
      Pf Δ (pairAt (w.map f) (f q) i b (f z)) (2^240) → Pf Δ .bot d) :
    Pf Γ .bot (d+1200) := by
  obtain ⟨_,_,_,_,h⟩ := tab.witnesses
  refine pad (h.readActive (q:=.bot) (d:=d+600) obs (of_decide_eq_true rfl) ?_) (by omega)
  intro m Δ f l tag r o stamp _ row
  rw [paramsMap] at row
  refine read (d:=d) row ?_
  intro k Ξ g j z' c p a i b u hit
  unfold fields at hit
  have e := comp l j
  have sub := hit.right.right
  obtain ⟨eq,lo⟩ := unpackLabel (w:=w.map (g ∘ f)) (q:=g (f q)) (C.E.map e)
    sub.left.pf sub.right.left.pf
    (show Pf Ξ (op (g (f z)) (g tag) (g r)) 24 from carry j o) (carry j stamp)
  have pos := sub.right.right
  have M : Mark Ξ (w.map (g ∘ f)) (g (f σ)) (g (f E)) p a i b u :=
    ⟨pad pos.left.pf (by decide),pad pos.right.left.pf (by decide),
      pad pos.right.right.left.pf (by decide),pad pos.right.right.right.pf (by decide),
      pad hit.left.pf (by decide)⟩
  have low := pad lo (by decide : 4400 ≤ 2^239)
  have pa := pairBelow (C.O.map e) M.valid (carryValid e vq) low
    (PathName.replace (C.E.map e) eq hit.right.left.pf)
  exact go e p a i b u M low (pad pa (by decide))

open Search.Reflection
open Atoms.EqLogic (carryEq)

local notation "D₀" => (2^248+30000)
local notation "D₁" => (2^248+55000)

variable {a' i' b' u' p' : Fin n}

private theorem changeIndex (eq : Order.EqEnv Γ) (e : Pf Γ (.eq a a') 0)
    (h : Pf Γ (assigned w σ p a u) (2^245+512)) :
    Pf Γ (assigned w σ p a' u) (2^245+519) := by
  let P := assigned (w.map Fin.succ) σ.succ p.succ 0 u.succ
  let f : Fin (n+1) → Fin n := Fin.cases a id
  let g : Fin (n+1) → Fin n := Fin.cases a' id
  have c : ∀ j, Pf Γ (.eq (f j) (g j)) 512 :=
    Fin.cases (pad e (by decide)) fun j => pad (eq.refl j) (by decide)
  have sz : depth P ≤ 96 := assignedSize ..
  have v := eq.substitute P (sz.trans (by decide)) f g c
  unfold P at v
  rw [assignedMap,assignedMap] at v
  have r : Pf Γ ((assigned w σ p a u).imp (assigned w σ p a' u)) (2^215) :=
    pad v (by have := assignedSize (w.map Fin.succ) σ.succ p.succ 0 u.succ; omega)
  exact pad (ap r h) (by decide)

private theorem graphEqual (eq : Order.EqEnv Γ) (fn : Pf Γ (functional E) 0)
    (a : Pf Γ (entry E u b) 512) (a' : Pf Γ (entry E u' b') 512)
    (e : Pf Γ (.eq u u') (2^246+2^245+1200)) : Pf Γ (.eq b b') (2^246+2^245+3000) := by
  have eu : ∀ i, Pf Γ (.eq (three E u b i) (three E u' b i)) (2^246+2^245+1200) :=
    Fin.cases (pad (eq.refl _) (by decide)) (Fin.cases e
      (Fin.cases (pad (eq.refl _) (by decide)) fun i => i.elim0))
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 32 := by decide +kernel
  have m := eq.substitute (entry (0:Fin 3) 1 2) (sm.trans (by decide)) _ _ eu
  have base : Hit Γ (functional E) 0 := ⟨fn,of_decide_eq_true rfl⟩
  have same : Hit Γ ((entry E u' b).imp ((entry E u' b').imp (.eq b b'))) 6 :=
    ((base.atSlot u').atSlot b).atSlot b'
  exact pad (ap (ap same.pf (ap m a)) a') (by omega)

theorem matching (C : Short.Rules Γ w) (agree : Agreement Γ w σ)
    (fn : Pf Γ (functional E) 0) (M : Mark Γ w σ E p a i b u) (N : Mark Γ w σ E p' a' i' b' u')
    (vr : Pf Γ (Force.valid w r) 512) (rp : Pf Γ (edge w r p) (2^244))
    (rp' : Pf Γ (edge w r p') (2^244)) (eq : Pf Γ (.eq a a') 0) :
    Pf Γ (eqAt w r b b') (2^247+15000) := by
  have L := downIndex C.O M.valid vr (pad rp (by decide)) M.row
  have R := downIndex C.O N.valid vr (pad rp' (by decide)) N.row
  let P := HF.Formula.mem a' σ
  have j := Force.addContext Γ P
  let T := assigned w σ r a' u
  have k := Force.addContext (P::Γ) T
  have g : Pf (T::P::Γ) (.eq u u') (2^246) :=
    agree (comp j k) (r:=r) (i:=a') (Order.extra T (Order.extra P vr))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
      (Order.extra T (Order.extra P R))
  have common := (g.inlineProof (Order.extra P (changeIndex C.E eq L))).inlineProof N.lt
  have e := graphEqual C.E fn M.name N.name (pad common (by decide))
  let W := HF.Formula.eq b b'
  have l := Force.addContext Γ W
  have out := Decide.toForced (C.E.map l) (C.A.map l) (carryValid l vr)
    (x:=b) (y:=b') (get List.mem_cons_self)
  exact pad (out.inlineProof e) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
