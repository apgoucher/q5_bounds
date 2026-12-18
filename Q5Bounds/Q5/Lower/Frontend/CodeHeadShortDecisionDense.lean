import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortDecisionRead
import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortSupply
import Q5Bounds.Q5.Lower.Frontend.CodeHeadBoundsCloseDeny

/-! # Reading the actual child at a checked index

After the totality clause has supplied a value, membership in Y chooses
an active child at a further refinement. Persist the forced entry and
replace its last argument by that very child before recording it. -/
set_option pp.maxSteps 1200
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

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate memAt

private theorem replaceValue (A : Foundation.Data Γ W) (vy : Pf Γ (Force.valid W y) 512)
    (same : Pf Γ (eqAt W y u b) 512) (value : Pf Γ (Link W y S j u) (2^241)) :
    Pf Γ (Link W y S j b) (2^246) := by
  have refl (x : Fin n) : Pf Γ (eqAt W y x x) (2^245) :=
    pad (ap (A.here.refl y x) vy) (by decide)
  have slot : EqualAt Γ W y (three S j u) (three S j b) (2^245) :=
    ⟨Fin.cases (refl S) (Fin.cases (refl j) (Fin.cases (pad same (by decide)) fun i => i.elim0)),
     Fin.cases (refl S) (Fin.cases (refl j)
       (Fin.cases (pad (A.symmetry vy same) (by decide)) fun i => i.elim0))⟩
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  exact pad (ap (slot.transfer A vy (by decide) sm) value) (by decide +kernel)

theorem activeValue (C : Rules Γ W) (vz : Pf Γ (Force.valid W z) 512)
    (hi : Pf Γ (memAt W z j J) (2^245))
    (law : Pf Γ (History W z J Y S) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y b, Pf Δ (Force.valid (W.map f) y) 512 → Pf Δ (edge (W.map f) y (f z)) (2^241) →
       Pf Δ (Atoms.EqLogic.active (W.map f) y b (f Y)) 512 →
       Pf Δ (Link (W.map f) y (f S) (f j) b) (2^246) → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^246)) e + 360) := by
  refine pad (obtainValue (e:=max (2^245) e + 160) C vz hi law ?_) (by omega)
  intro m Δ f i q u vq qz mem link
  have qq : Pf Δ (edge (W.map f) q q) (2^239) :=
    pad (ap ((C.O.map i).refl q) vq) (by decide)
  refine Foundation.witness (q:=q) (k:=e) (e:=2^239) mem (pad vq (by decide)) qq ?_
  intro l Ξ g k y b vy yq act eq
  have ik := comp i k
  have prior := carryValid k vq
  have step := carryEdge k qz
  have old := carryLink k link
  have yz := chainJoin (C.O.map ik) (carryValid ik vz) prior vy yq step
  have atY := belowLink (C.O.map ik) prior vy (pad yq (by decide)) old
  have fromY := replaceValue (C.A.map ik) vy eq (pad atY (by decide))
  exact go ik y b vy (pad yz (by decide)) act fromY

/-! The separated ground relation is dense in the whole cone. -/
open Greatest.Permutation (cite)

private theorem publish (t : Table Γ W Y S I F B R) (C : Rules Γ W)
    (cone : Cone Γ W v F) (vv : Pf Γ (Force.valid W v) 512)
    (hz : Pf Γ (.mem z F) 512) (ix : Pf Γ (.mem x I) 24) (ck : Pf Γ (checkAt j x) 512)
    (vy : Pf Γ (Force.valid W y) 512) (yz : Pf Γ (edge W y z) (2^241))
    (act : Pf Γ (Atoms.EqLogic.active W y b Y) 512) (link : Pf Γ (Link W y S j b) (2^246))
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      Pf Δ (.mem y F) 512 → Pf Δ (entry R x y) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max (2^247) e + 6) := by
  let P := HF.Formula.mem y F
  let Q := entry R x y
  have i := Force.addContext Γ P
  have k := Force.addContext (P :: Γ) Q
  have fy := cone.extend C.O vv hz vy yz
  have row := (t.map i).put (carryPair i C.pair) (Order.extra P ix)
    (get List.mem_cons_self) (Order.extra P ck) (Order.extra P act) (Order.extra P link)
  have ans := go (comp i k) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (cite fy (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (cite row (of_decide_eq_true rfl) (of_decide_eq_true rfl) ans)) (by omega)

private theorem atCheck (t : Table Γ W Y S I F B R) (C : Rules Γ W)
    (cone : Cone Γ W v F) (vv : Pf Γ (Force.valid W v) 512)
    (ci : Pf Γ (checkAt J I) 512) (hist : Pf Γ (History W v J Y S) (2^248+2^247+10214))
    (ix : Pf Γ (.mem x I) 24) (hz : Pf Γ (.mem z F) 512)
    (vz : Pf Γ (Force.valid W z) 512) (ck : Pf Γ (checkAt j x) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ y, Pf Δ (.mem y (f F)) 512 → Pf Δ (entry (f R) (f x) y) 512 →
        Pf Δ (edge (W.map f) y (f z)) (2^245) → Pf Δ .bot e) :
    Pf Γ .bot (max (2^249) e + 500) := by
  have index := Decide.Graph.realiseAt W z C.E C.pair C.zero C.uniq ci (pad ix (by decide)) ck
  have mem := Decide.childMember C.A vz index
  have hs := refineHistory C.O vv vz (pad (cone.below hz) (by decide)) hist
  refine pad (activeValue (e:=max (2^247) e+6) C vz
    (pad mem (by unfold Force.T; decide)) hs ?_) (by omega)
  intro m Δ f i y b vy yz act link
  refine publish (t.map i) (C.map i) (cone.map i) (carryValid i vv)
    (carry i hz) (carry i ix) (carryCheck i ck) vy yz act link ?_
  intro Ξ k fy got
  have step := carryEdge k yz
  exact go (comp i k) y fy got (pad step (by decide))

theorem Table.dense (t : Table Γ W Y S I F B R) (C : Rules Γ W)
    (cone : Cone Γ W v F) (vv : Pf Γ (Force.valid W v) 512)
    (ci : Pf Γ (checkAt J I) 512) (hist : Pf Γ (History W v J Y S) (2^248+2^247+10214)) :
    Projected.Dense Γ W I F R := by
  intro m Δ f i x z ix hz e go
  refine pad (withCheck (d:=max (2^249) e+1200) (Q:=.bot) (C.checks.map i) x
    (of_decide_eq_true rfl) ?_) (by omega)
  intro l Ξ g k c ck
  let P := Force.valid (W.map (g ∘ f)) (g z)
  have ext := Force.addContext Ξ P
  have all := comp (comp i k) ext
  have vz := (cone.map (comp i k)).valid (carry k hz)
  have ans : Pf (P :: Ξ) .bot (max (2^249) e+500) := by
    refine atCheck (t.map all) (C.map all) (cone.map all) (carryValid all vv)
      (carryCheck all ci) (carryHistory all hist) (carry (comp k ext) ix)
      (carry (comp k ext) hz) (get List.mem_cons_self) (pad (Order.extra P ck) (by decide)) ?_
    intro o Ω α s y fy r yz
    exact go (comp (comp k ext) s) y fy r yz
  exact pad (ans.inlineProof vz) (by omega)

theorem withRows (ready : Ready Γ rules) (paid : rule ∈ rules) (C : Rules Γ W)
    (un : Atoms.Equation.Unions Γ) (pwr : Order.closed n Hierarchy.FirstHead.powerLaw ∈ Γ)
    (cone : Cone Γ W v F) (vv : Pf Γ (Force.valid W v) 512)
    (ci : Pf Γ (checkAt J I) 512) (hist : Pf Γ (History W v J Y S) (2^248+2^247+10214))
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ B R, Table Δ (W.map f) (f Y) (f S) (f I) (f F) B R →
        Projected.Dense Δ (W.map f) (f I) (f F) R → Pf Δ .bot d) :
    Pf Γ .bot (max 10 d+240) := by
  refine withTable ready paid C un pwr Y S I F ?_
  intro m Δ f i B R t
  exact go i B R t (t.dense (C.map i) (cone.map i) (carryValid i vv)
    (carryCheck i ci) (carryHistory i hist))
end Q5Bounds.Frontend.SetProof.HeadForcing.Dependent.Transition.Short.Origin
end
