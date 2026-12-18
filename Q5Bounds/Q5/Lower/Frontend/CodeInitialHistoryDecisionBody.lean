import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionRows
/-! # The last mix is at the entire prescribed length
The same checked ordinal is used as the length of the run and as
the final index passed to the mixing operation.
-/
set_option pp.maxSteps 900
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open GraphKit.Orders (cutF)
open Force (Site Pf K get ap pad comp carry carryValid carryEdge checkAt edge)
open GroundRules (Ready Rule)
open HeadForcing.Dependent (History Link Run)
open HeadForcing.Dependent.Transition
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w v : Site n} {α : Fin 7 → Fin n}
  {p t η r x C B T C' B' r' x' q h z i j k a b c I J Y U A X F R κ l s y : Fin n}

open HeadForcing.Dependent.Transition.Short
open DC.First (chainJoin)
open HeadForcing (withCheck)
open Decide (carryCheck)
open Atoms.EqLogic (eqAt carryEq)
open Search.Reflection
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite
open Decide.Graph (carryPair)
open Atoms.EqLogic (memAt)
namespace Resolve

private def ScopedMoves (Γ : List (HF.Formula n)) (w : Site n) (p I X B T t : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x a s v, Pf Δ (.mem x (f I)) 24 → Pf Δ (checkAt a x) 24 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f p)) (2^239+18) →
      Pf Δ (History (w.map f) v a (f X) s) (2^247) →
      Pf Δ (GoodAt (w.map f) v a s (f X) (f B) (f T) (f t)) (2^247) →
      ∀ {e : Nat},
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q y, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) 512 →
          Pf Ξ (memAt (w.map (g ∘ f)) q y (g (f X))) d →
          Pf Ξ (StepAt (w.map (g ∘ f)) q (g a) (g s) y
            (g (f X)) (g (f B)) (g (f T)) (g (f t))) d → Pf Ξ .bot e) →
      Pf Δ .bot (max d e + 2^245 + 3)

private theorem toGood (u : ScopedMoves Γ w p I X B T t d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ci : Pf Γ (checkAt κ I) 512) :
    GoodMoves Γ w p κ X X B T t (max d (2^246)+1) := by
  intro m Δ f j i s v vv pv idx hist ok e go
  have vv' := pad vv (by decide : 0 ≤ 512)
  refine pad (HeadForcing.Normal.readMember (e:=max d e + 2^245 + 3) (E.map j) (O.map j) vv'
    (carryCheck j ci) idx ?_) (by omega)
  intro l Ξ g k q x a vq qv hx ca eq
  have jk := comp j k
  have b := A.map jk
  have o := O.map jk
  have vvp := carryValid jk vp
  have vc := carryValid k vv'
  have pv' := carryEdge k pv
  have qp := chainJoin o vvp vc vq qv pv'
  have sq := carryHistory k hist
  have pre := carryPrefix k ok
  obtain ⟨same,sq',pre'⟩ := checkedAt b o vc vq qv eq sq pre
  refine u jk x a (g s) q hx ca vq (pad qp (by decide)) sq' pre' ?_
  intro r Θ h l z y vz zq vy step
  have hq := carryValid l vq
  have hv := carryValid l vc
  have qv' := carryEdge l qv
  have zv := chainJoin (o.map l) hv hq vz zq qv'
  have map := same.map l
  rw [prefixMap,prefixMap] at map
  have real := backAt (b.map l) hq vz (pad zq (by decide)) map step
  exact go (comp k l) z y vz (pad zv (by decide)) (pad vy (by omega)) real

private theorem restricted (ord : Pf Γ (ordinalFormula κ) 512) (bound : Pf Γ (.mem I κ) 24)
    (u : Mix Γ w p κ X F B T t κ d)
    (meet : Meets Γ w I F B T κ d) (trans : Composes Γ w B d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (pair : Order.pairLaw n ∈ Γ) (zero : Pf Γ (ex (empty 0)) 512)
    (uniq : Decide.CheckUnique.Small Γ) (cy : Pf Γ (checkAt X F) 512) :
    ScopedMoves Γ w p I X B T t (max d (2^244)+2^246+4900) := by
  intro m Δ f j x a s v hx ca vv pv sq pre e go
  have high := carry j ord
  rw [Order.Compose.renOrd] at high
  have up := Order.Compose.trans high (carry j bound) hx
  let P := HF.Formula.mem x (f κ)
  have inc := Force.addContext Δ P
  refine pad (Exclusion.cut up (of_decide_eq_true rfl) (u (e:=max d e + 2^244) (comp j inc)
    x a s v (get List.mem_cons_self) (Order.extra P ca) (Order.extra P vv)
    (Order.extra P pv) (Order.extra P sq) (Order.extra P pre) ?_)) (by omega)
  intro l Ξ g k₀ z Z hz cut ck floor past
  have k : Force.extend g Δ Ξ := comp inc k₀
  have jk := comp j k
  have hv := carryValid k vv
  have ch := carryCheck k ca
  refine meet (e:=e) jk (g x) (g a) (g v) z Z (carry k hx) ch hv hz cut ck ?_
  intro o Θ α r q y b vq qp hy cb lt hit
  have jkr := comp jk r
  have kr := comp k r
  have b' := A.map jkr
  have act := Decide.Graph.realiseAt (w.map (α ∘ (g ∘ f))) q (E.map jkr)
    (carryPair jkr pair) (carry jkr zero) (uniq.map jkr) (carryCheck jkr cy) hy cb
  have value := pad (Decide.childMember b' vq act) (by decide : _ ≤ 2^245)
  have below := carryLink r floor
  have prev : Earlier Θ (w.map (α ∘ (g ∘ f))) (α (g v)) (α (g a)) (α (g s)) (α (g (f B)))
      (α Z) d (2^238+12) := by
    intro v Λ β i
    exact past (comp r i)
  have actv := carryValid r hv
  have step := Composes.step (p:=α (g v)) (q:=q) (s:=α (g s)) (i:=α (g a)) (t:=α (g (f t)))
    (X:=α (g (f X))) (T:=α (g (f T))) (z:=α Z) (y:=b)
    (trans.map jkr) b' (O.map jkr) actv vq qp
    value below hit lt prev
  exact go kr q b vq qp (pad value (by omega)) step

theorem moves (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula κ) 512) (bound : Pf Γ (.mem I κ) 24)
    (ci : Pf Γ (checkAt J I) 512) (cx : Pf Γ (checkAt X F) 512)
    (mix : Mix Γ w p κ X F B T t κ (2^249))
    (meet : Meets Γ w I F B T κ (2^249)) (compose : Composes Γ w B (2^249)) :
    GoodMoves Γ w p J X X B T t (2^249+2^246+4901) :=
  toGood (restricted ord bound mix meet compose C.A C.O C.E C.pair C.zero C.uniq cx)
    C.A C.O C.E vp ci

end Resolve

namespace Resolve
variable {Z H : Fin n}

/-- The ground witnesses, the two names and the action taking the
comparison back to the larger order are retained together. -/
structure Installed (Γ : List (HF.Formula n)) (w v : Site n)
    (κ s I F Y U H R T B : Fin n) : Prop where
  early : Rules Γ w
  same : Pf Γ (Same.allChecks w) (2^246+31)
  route : Preserves Γ w v
  cone : Cone Γ v s F
  table : Origin.Table Γ v Y U I F H R
  lookup : Projected.Lookup Γ w I F R κ T
  read : Read Γ w v F κ B

theorem Installed.map (r : Installed Γ w v κ s I F Y U H R T B) (i : Force.extend f Γ Δ) :
    Installed Δ (w.map f) (v.map f) (f κ) (f s) (f I) (f F) (f Y) (f U)
      (f H) (f R) (f T) (f B) :=
  ⟨r.early.map i,sameMap i r.same,fun k => r.route (comp i k),r.cone.map i,r.table.map i,
    fun k => r.lookup (comp i k),fun k => r.read (comp i k)⟩

theorem Installed.marks (r : Installed Γ w v κ s I F Y U H R T B)
    (vp : Pf Γ (Force.valid w p) 512) (ci : Pf Γ (checkAt J I) 512)
    (seq : Pf Γ (History w p J X y) (2^247))
    (good : Pf Γ (GoodAt w p J y X B T t) (2^247))
    (past : Earlier Γ w p J y B Z (2^249) (2^238+12))
    (cz : Pf Γ (checkAt Z z) 512) : Marks Γ w v z p I Y U := by
  intro m Δ f i j h lt vh hp d go
  have ask : Ask Δ (w.map f) (v.map f) (f z) h j (f Y) (f U) d := fun k => go k
  refine pad (decisionLinks (d:=max d (2^249)+2^244) (r.early.map i)
    (carryValid i vp) (carryCheck i ci) (carryHistory i seq) (carryPrefix i good)
    (Z:=f Z) (fun k => past (comp i k)) lt vh hp ?_) (by omega)
  intro l Ξ g k u a b vu uh ca lt₂ compare
  have next := r.map (comp i k)
  have vh' := carryValid k vh
  have ch := carryCheck (comp i k) cz
  exact links (d:=d) (k:=u) (j:=g j) (h:=g h) (J:=a) (y:=b) next.early next.same next.route next.cone next.table next.lookup next.read
    ch vh' vu uh ca lt₂ compare (ask.map k)

variable {W t₀ T₀ : Fin n}

theorem Installed.dc (L : Installed Γ w v κ s I F Y U H R T B)
    (ready : Ready Γ decisionRules) (laws : Ready Γ PathName.rules)
    (vp : Pf Γ (Force.valid w p) 512)
    (fail : LocalFailure Γ W κ c t₀ η r x w.carrier w.order T₀)
    (pieces : Pieces Γ q w.carrier w.order r x t₀)
    (pq : Pf Γ (edge w p q) (2^245)) (short : Pf Γ (.mem I η) 512)
    (ord : Pf Γ (ordinalFormula I) 24)
    (large : Pf Γ (ordinalFormula κ) 512) (bound : Pf Γ (.mem I κ) 24)
    (ci : Pf Γ (checkAt J I) 24) (cx : Pf Γ (checkAt X F) 512)
    (start : Pf Γ (.mem s F) 512) (ct : Pf Γ (checkAt t s) 512)
    (mix : Mix Γ w p κ X F B T t κ (2^249))
    (meet : Meets Γ w I F B T κ (2^249)) (compose : Composes Γ w B (2^249))
    (go : TakeMarks Γ w v κ s I Y U) :
    Pf Γ .bot (2^250+2^246+24000) := by
  have C := L.early
  have act := Decide.Graph.realiseAt w p C.E C.pair C.zero C.uniq cx start ct
  have first := Decide.childMember C.A vp act
  have ci' := pad ci (by decide : 24 ≤ 512)
  have u : GoodMoves Γ w p J X X B T t (2^249+2^246+4901) := moves C vp large bound ci' cx mix meet compose
  refine pad (GoodMoves.shortRun (k:=2^249+2^248+2^246) u ready
    (.tail _ List.mem_cons_self) (.tail _ (.tail _ List.mem_cons_self))
    C.E C.O C.A C.pair (PathName.unions laws) (PathName.pwr laws) C.zero C.checks C.uniq
    vp fail pieces pq short ord ci' cx first ?_) (by unfold Force.T; decide)
  intro m Δ f i q' d' R' y vq qp tbl run
  have o := carry i ord
  rw [Order.Compose.renOrd] at o
  refine pad (decisionRun (d:=2^249+2^248+2^245) (C.map i) (ready.map i)
    (carryValid i vp) o (carryCheck i ci') vq qp tbl run ?_) (by decide)
  intro l Ξ g j h vh hp seq good
  have ij := comp i j
  refine pad (mix (e:=2^249+2^248+2048) ij (g (f I)) (g (f J)) (g y) h
    (carry (f:=g ∘ f) ij bound) (carryCheck (f:=g ∘ f) ij ci) vh hp seq good ?_) (by decide)
  intro o Θ β k z Z hz cut cz _ past
  have all := comp ij k
  have b := L.map all
  have ccheck := carryCheck all ci'
  have hv := carryValid k vh
  have his := carryHistory k seq
  have gd := carryPrefix k good
  have mk : Marks Θ (w.map (β ∘ g ∘ f)) (v.map (β ∘ g ∘ f)) z (β h) (β (g (f I)))
      (β (g (f Y))) (β (g (f U))) := b.marks hv ccheck his gd (Z:=Z) past cz
  let P := Force.valid (v.map (β ∘ g ∘ f)) z
  have inc := Force.addContext Θ P
  have c := go (comp all inc) z (β h) (get List.mem_cons_self)
    (Order.extra P (pad (b.cone.below hz) (by decide))) (Order.extra P hv)
    (Order.extra P cut) (mk.map inc)
  exact pad (c.inlineProof (b.cone.valid hz)) (by decide)

end Resolve

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
