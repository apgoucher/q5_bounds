import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryMarkName
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingGraphRows

/-! # Registering and recognizing marked entries -/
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
open Atoms.EqLogic (active memAt eqAt)
open GroundRules (Ready Rule)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w V : Site n} {X T Z : Fin n} {f : Fin n → Fin m}
  {S Y F E σ p q r z c a i b u x y j H t v : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

open private Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private PathName.replace from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionDecode

structure Mark (Γ : List (HF.Formula n)) (w V : Site n) (Z T X σ E p a i b u : Fin n) : Prop where
  valid : Pf Γ (Force.valid w p) 512
  lt : Pf Γ (.mem a σ) 168
  check : Pf Γ (checkAt i a) 168
  name : Pf Γ (entry E b u) 512
  enabled : Pf Γ (Atoms.EqLogic.active w p b X) 512
  row : Pf Γ (promised V Z T p i u) 512

theorem Mark.map (h : Mark Γ w V Z T X σ E p a i b u) (k : Force.extend f Γ Δ) :
    Mark Δ (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) (f p) (f a) (f i) (f b) (f u) := by
  have r := carry k h.row
  rw [promisedMap] at r
  exact ⟨carryValid k h.valid,carry k h.lt,carryCheck k h.check,carry k h.name,Atoms.EqLogic.carryActive k h.enabled,r⟩

private theorem read (row : Hit Γ (test.atRow (params w V Z T X σ E) r) 51)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ z c p a i b u, Hit Δ (fields (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) (f r) z c p a i b u) 0 →
      Pf Δ .bot d) : Pf Γ .bot (d+600) := by
  rw [evalRow] at row
  unfold clause at row
  exact readSeven row fun h v => go h 6 5 4 3 2 1 0 v

theorem put (h : Name Γ w V Z T X σ E H F) (l : Pf Γ (.mem r H) d)
    (o : Pf Γ (op z c r) d) (tag : Pf Γ (doubleton p p c) d)
    (v : Pf Γ (Force.valid w p) d) (low : Pf Γ (entry E b u) d)
    (lt : Pf Γ (.mem a σ) d) (chk : Pf Γ (checkAt i a) d)
    (pr : Pf Γ (pairAt w p i b z) d) (go : Pf Γ (point w V Z T X p i b u) d) :
    Pf Γ (.mem r F) (d+292) := by
  have row : Order.Compose.Goal Γ (fields w V Z T X σ E r z c p a i b u) (d+168) := by
    unfold fields
    exact ((done go).leftRight ((done pr).leftRight ((done o).leftRight ((done tag).leftRight
      ((done v).leftRight ((done lt).leftRight ((done chk).leftRight (done low)))))))).raise
      (by omega)
  have ok : Order.Compose.Goal Γ (clause w V Z T X σ E r) (d+252) := by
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

theorem Table.insert (tab : Table Γ w V Z T S σ X E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (edge : Pf Γ (entry E b u) (2^246))
    (parent : Pf Γ (checkAt S σ) 512) (lt : Pf Γ (.mem a σ) 512) (ck : Pf Γ (checkAt i a) 512)
    (y : Pf Γ (Atoms.EqLogic.active w p b X) 512) (go : Pf Γ (point w V Z T X p i b u) (2^246)) :
    Pf Γ (Link w p F i b) (2^248+9000) := by
  obtain ⟨I,H,bi,gr,db⟩ := tab.witnesses
  refine publishIndexTag C bi gr vp parent lt ck y ?_
  intro _ _ f j z c r pr tag o room
  have moved := carry j go
  rw [pointMap] at moved
  exact put (d:=2^248+6200) (carryName db j) (pad room (by decide))
    (pad o (by decide)) (pad tag (by decide)) (pad (carryValid j vp) (by decide))
    (pad (carry j edge) (by decide)) (pad (carry j lt) (by decide))
    (pad (carryCheck j ck) (by decide)) pr (pad moved (by decide))

theorem Table.inspect (tab : Table Γ w V Z T S σ X E F) (C : Short.Rules Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (obs : Pf Γ (Atoms.EqLogic.active w q z F) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ p a i b u, Mark Δ (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) p a i b u →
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
  have M : Mark Ξ (w.map (g ∘ f)) (V.map (g ∘ f)) (g (f Z)) (g (f T)) (g (f X)) (g (f σ)) (g (f E)) p a i b u :=
    ⟨pad pos.left.pf (by decide),pad pos.right.left.pf (by decide),
      pad pos.right.right.left.pf (by decide),pad pos.right.right.right.pf (by decide),
      pad hit.left.left.pf (by decide),pad hit.left.right.pf (by decide)⟩
  have low := pad lo (by decide : 4400 ≤ 2^239)
  have pa := pairBelow (C.O.map e) M.valid (carryValid e vq) low
    (PathName.replace (C.E.map e) eq hit.right.left.pf)
  exact go e p a i b u M low (pad pa (by decide))

open HeadForcing.Normal (noStrays)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
local notation "ordinaryRow" => HeadForcing.Normal.row
variable {η : Fin n}

private theorem readMem {σ : Fin 4 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order σ (.mem 0 1)) 0) :
    Pf Γ (memAt w p (σ 0) (σ 1)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem coded (tab : Table Γ w V Z T t η Y E F)
    (C : Short.Rules Γ w) (_vp : Pf Γ (Force.valid w p) 512)
    (parent : Pf Γ (checkAt t η) 512) (mem : Pf Γ (memAt w p x F) 0) :
    Pf Γ (tr p w.carrier w.order (Fin.cases x (three F t Y)) (ex (ex ordinaryRow))) (2^248) := by
  let σ : Fin 4 → Fin n := Fin.cases x (three F t Y)
  refine pad (regularEx (P:=ex ordinaryRow) (σ:=σ) (d:=2^247+6200) (e:=2^247+9000)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j u vu up take
  refine pad (Foundation.witness (k:=2^247+8700) (Foundation.carryMem j mem)
    vu (pad up (by decide)) ?_) (by decide)
  intro l Ξ g k v z vv vu' act eq
  have a := comp j k
  refine pad ((tab.map a).inspect (d:=2^247+7200) (C.map a) vv act ?_) (by decide)
  intro r Λ h l' p d i b u M hp pr
  have all := comp a l'
  have back := comp k l'
  have live := carryValid l' vv
  have range := lower (C.A.map all) M.valid live hp (Decide.childMember (C.A.map all) M.valid M.enabled)
  have eq' := Atoms.EqLogic.carryEq l' eq
  have c := closeRow (C.map all) live (Decide.carryCheck all parent) M.lt M.check
    (pad range (by unfold Force.T; decide)) eq' pr (h (g (f F)))
  refine pad (take back (h v) live (pad (carryEdge l' vu') (by decide)) ?_) (by decide)
  have arg : ((h ∘ g) ∘ f) ∘ σ = Fin.cases (h (g (f x)))
      (three (h (g (f F))) (h (g (f t))) (h (g (f Y)))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [arg]
  exact c

theorem Table.noStray (tab : Table Γ w V Z T t η Y E F)
    (C : Short.Rules Γ w) (parent : Pf Γ (checkAt t η) 512) (p : Fin n) :
    Pf Γ (tr p w.carrier w.order (three F t Y) noStrays) (2^248+14) := by
  refine introEvery (φ:=.imp (.mem 0 1) (ex (ex ordinaryRow))) (d:=2^248+10) (by decide +kernel) ?_
  intro m Δ f j x
  rw [SetArithmetic.three_map]
  let σ : Fin 4 → Fin m := Fin.cases x (three (f F) (f t) (f Y))
  refine introAt (σ:=σ) (a:=.mem 0 1) (b:=ex (ex ordinaryRow)) (d:=2^248) (f p)
    (by decide +kernel) ?_
  intro b Θ g k v vv _ h
  have a := comp j k
  have mem := readMem (w:=w.map (g ∘ f)) (σ:=g ∘ σ) h
  have arg : g ∘ σ = Fin.cases (g x) (three (g (f F)) (g (f t)) (g (f Y))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [arg]
  exact coded (x:=g x) (tab.map a) (C.map a) (pad vv (by decide))
    (Decide.carryCheck a parent) mem

open Atoms.EqLogic (carryEq)
local notation "J₀" => (2^248+30000)

/-- A decoded row remembers the condition that originally registered
the mark. It can therefore be compared with another row later. -/
structure Observed (Γ : List (HF.Formula n)) (w V : Site n) (Z T X σ E r x y : Fin n)
    (d : Nat) : Prop where
  row : ∃ p a i b u, Mark Γ w V Z T X σ E p a i b u ∧ Pf Γ (edge w r p) (2^243) ∧
    Pf Γ (eqAt w r i x) d ∧ Pf Γ (eqAt w r b y) d

theorem Table.observe (tab : Table Γ w V Z T S σ X E F) (C : Short.Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (src : Pf Γ (Link w p F x y) (2^241))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r, Pf Δ (Force.valid (w.map f) r) 512 →
        Pf Δ (edge (w.map f) r (f p)) (2^239) →
        Observed Δ (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) r (f x) (f y) J₀ → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^247)+2500) := by
  refine pad (Short.openLink (e:=max d (2^247)+2200) C vp src ?_) (by omega)
  intro m Δ f k v z vv vp' act pair
  refine pad ((tab.map k).inspect (d:=max d (2^247)+750) (C.map k) vv act ?_) (by omega)
  intro l Ξ g j s a i b u h vs o
  have kj := comp k j
  have obs := carry j pair
  rw [Short.Inject.pairRename] at obs
  have vv₁ := carryValid j vv
  refine pad (Short.Inject.inject (e:=d) (C.A.map kj) (C.O.map kj) vv₁ o obs ?_) (by omega)
  intro m' Θ v' e r vr rv eqI eqB
  have all := comp kj e
  have M := h.map e
  have O := C.O.map all
  have vv₂ := carryValid e vv₁
  have rs := chainJoin O M.valid vv₂ vr rv (carryEdge e vs)
  have rp := chainJoin O (carryValid all vp) vv₂ vr rv (carryEdge (comp j e) vp')
  exact go all r vr (pad rp (by decide)) ⟨_,_,_,_,_,M,pad rs (by decide),eqI,eqB⟩

theorem Observed.map (h : Observed Γ w V Z T X σ E q x y d) (k : Force.extend f Γ Δ) :
    Observed Δ (w.map f) (V.map f) (f Z) (f T) (f X) (f σ) (f E) (f q) (f x) (f y) d := by
  obtain ⟨p,a,i,b,u,M,pr,v,t⟩ := h.row
  exact ⟨f p,f a,f i,f b,f u,M.map k,carryEdge k pr,carryEq k v,carryEq k t⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration.Readback
end
