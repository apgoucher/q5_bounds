import Q5Bounds.Q5.Lower.Frontend.CodeSitePureLift
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPowerSound

/-! # The two inclusions at the common deciding condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open CodeInduction.ForcedFinish
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (activeDepth)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open Force (tr valid edge carryValid carryEdge carryTr N)
open Atoms.EqLogic (eqAt memAt active carryEq)
open Foundation (carryMem)
namespace Power
variable {b : Fin n}

open SetArithmetic (three)
open Order.Compose (sub iffF)
variable {J : Fin n}
local notation "op" => VonNeumannArithmetic.ordered

variable {θ q0 H : Fin n}
namespace Recode

open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

private theorem refute (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (A : Foundation.Data Γ w) (h : Sheet Γ w q0 y u H z)
    (vq : Pf Γ (Force.valid w q0) 512) (vt : Pf Γ (Force.valid w t) 512)
    (vr : Pf Γ (Force.valid w r) 512)
    (tq : Pf Γ (edge w t q0) 512) (rt : Pf Γ (edge w r t) 512)
    (no : Pf Γ (notMem w r a y) 512) (m : Pf Γ (memAt w t a z) Decide.H) :
    Pf Γ .bot (2^246+3000) := by
  have rq := Foundation.chain A (pad vq (by decide)) (pad vt (by decide))
    (pad vr (by decide)) rt tq
  refine pad (Foundation.witness (k:=2^246+1880) m vr rt ?_) (by decide)
  intro k Δ f i v b vv s ac eq
  have D := A.map i
  have c := (h.map i).sound (E.map i) (O.map i) vv ac
  unfold consequence at c
  have l := Foundation.chain D (pad (carryValid i vq) (by decide))
    (pad (carryValid i vr) (by decide)) (pad vv (by decide)) s (carryEdge i rq)
  have ok := ap c.right.pf l
  have yes := Decide.transport D vv (D.symmetry vv eq) (ap (D.here.refl v (f y)) vv) ok
  exact pad (denyMem vv s (carryNotMem i no) yes) (by decide)

attribute [local irreducible] memAt Force.valid edge

theorem Sheet.into (h : Sheet Γ w q0 y u H z) (E : Order.EqEnv Γ)
    (O : Force.Preorder Γ w) (A : Foundation.Data Γ w)
    (vq : Pf Γ (Force.valid w q0) 512) :
    InclusionTest Γ w q0 z y := by
  intro m Δ f i t a vt tq _ az
  unfold memAt
  refine pad (Decide.regular (d:=2^246+3000) (σ:=two a (f y)) (A.map i) vt (.mem 0 1) (by decide) ?_)
    (by decide)
  intro k Ξ g j r vr rt no
  rw [SetArithmetic.two_map] at no
  have l := comp i j
  have vv := carryValid j vt
  have gg := carryEdge j tq
  have b := carryMem j az
  exact refute (w:=w.map (g ∘ f)) (q0:=g (f q0)) (t:=g t) (r:=r) (a:=g a)
    (E.map l) (O.map l) (A.map l) (h.map l) (carryValid l vq) vv vr gg rt no b

attribute [local irreducible] eqAt Atoms.EqLogic.active
private theorem descend (D : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vv : Pf Γ (Force.valid w v) 512)
    (e : Pf Γ (edge w v p) (2^245)) (eq : Pf Γ (eqAt w p x b) 512) :
    Pf Γ (eqAt w v x b) (2^245+4) := by
  have h := (Force.Laws.here D.order).down (r:=2) (.eq 0 1) p v (two x b)
  unfold eqAt at eq ⊢
  exact pad (ap (ap (ap (ap h vp) vv) e) eq) (by decide)

private theorem hit (h : Sheet Γ (targetSite α) q0 y u H z)
    (st : Union.Stage Γ α u θ H) (un : Universe Γ α U W M)
    (A : Foundation.Data Γ (targetSite α))
    (dec : Decision Γ (targetSite α) q0 y u H)
    (vq : Pf Γ (Force.valid (targetSite α) q0) 512)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (vr : Pf Γ (Force.valid (targetSite α) r) 512)
    (tq : Pf Γ (edge (targetSite α) t q0) 512)
    (rt : Pf Γ (edge (targetSite α) r t) 512)
    (no : Pf Γ (notMem (targetSite α) r x z) 512)
    (xy : Pf Γ (memAt (targetSite α) t x y) Decide.H)
    (xu : Pf Γ (memAt (targetSite α) t x u) (2^247+2^245)) :
    Pf Γ .bot (2^247+2^245+256) := by
  have rq := Foundation.chain A (pad vq (by decide)) (pad vt (by decide))
    (pad vr (by decide)) rt tq
  refine pad (Foundation.witness (k:=2^246+2^245) xu vr rt ?_) (by decide)
  intro k Δ f i p b vp pr act eq
  have D := A.map i
  have vt' := carryValid i vt
  have vr' := carryValid i vr
  have pt := Foundation.chain D (pad vt' (by decide)) (pad vr' (by decide))
    (pad vp (by decide)) pr (carryEdge i rt)
  have pq := Foundation.chain D (pad (carryValid i vq) (by decide)) (pad vr' (by decide))
    (pad vp (by decide)) pr (carryEdge i rq)
  have by' := Decide.transport D vp eq (ap (D.here.refl p (f y)) vp)
    (lower D vt' vp pt (carryMem i xy))
  refine dec i p b vp (pad pq (by decide)) act (pad by' (by decide)) ?_
  intro m Ξ g j v s vv vple lo vs link sact pos
  have k := comp i j
  have a := (h.map k).activate (st.map k) (un.map k) vv lo vs link sact pos
  have F := D.map j
  have vp' := carryValid j vp
  have vrl := Foundation.chain F (pad (carryValid j vr') (by decide))
    (pad vp' (by decide)) (pad vv (by decide)) vple (carryEdge j pr)
  have e := descend F vp' vv vple (carryEq j eq)
  have m := assignChild F vv (pad a (by decide)) e
  exact pad (denyMem vv vrl (carryNotMem k no) m) (by decide)

/-- Carry subset inclusion down to a later refinement. -/
private theorem applyInclusion (inc : InclusionTest Γ w p y u)
    (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q0) 512)
    (vt : Pf Γ (Force.valid w t) 512)
    (qp : Pf Γ (edge w q0 p) 512) (tq : Pf Γ (edge w t q0) 512)
    (lx : Pf Γ (named w x) Decide.H) (xy : Pf Γ (memAt w t x y) Decide.H) :
    Pf Γ (memAt w t x u) (2^247+2^245) := by
  have tp := Foundation.chain A (pad vp (by decide)) (pad vq (by decide))
    (pad vt (by decide)) tq qp
  have i := Force.addContext Γ (edge w t p)
  have e : Pf (edge w t p :: Γ) (edge w t p) 512 := get List.mem_cons_self
  have h := inc i t x (carryValid i vt) e (carry i lx) (carryMem i xy)
  exact pad (Deriv.inlineProof h tp) (by decide)

private theorem intoHigh (h : Sheet Γ (targetSite α) q0 y u H z)
    (st : Union.Stage Γ α u θ H) (un : Universe Γ α U W M)
    (A : Foundation.Data Γ (targetSite α))
    (dec : Decision Γ (targetSite α) q0 y u H)
    (inc : InclusionTest Γ (targetSite α) p y u)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q0) 512)
    (qp : Pf Γ (edge (targetSite α) q0 p) 512)
    (vt : Pf Γ (Force.valid (targetSite α) t) 512)
    (tq : Pf Γ (edge (targetSite α) t q0) 512)
    (lx : Pf Γ (named (targetSite α) x) Decide.H)
    (xy : Pf Γ (memAt (targetSite α) t x y) Decide.H) :
    Pf Γ (memAt (targetSite α) t x z) (2^247+2^246) := by
  have xu := applyInclusion inc A vp vq vt qp tq lx xy
  unfold memAt
  refine pad (Decide.regular (d:=2^247+2^245+256)
    (σ:=two x z) A vt (.mem 0 1) (by decide) ?_) (by decide)
  intro m Δ f i r vr rt no
  rw [SetArithmetic.two_map] at no
  exact hit (α:=f ∘ α) (q0:=f q0) (t:=f t) (x:=f x) (r:=r)
    (h.map i) (st.map i) (un.map i) (A.map i) (dec.map i)
    (carryValid i vq) (carryValid i vt) vr (carryEdge i tq) rt no (carryMem i xy) (carryMem i xu)

open Atoms.EqLogic (included liftLower introLower selectChild liftChild introChild)

/-- Introduction with a larger result budget for the use of the
original subset test inside the deciding-condition argument. -/
private theorem includeHigh (A : Foundation.Data Γ w) (C : NameClosure Γ w)
    (ly : Pf Γ (named w y) 512)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ t x, Pf Δ (Force.valid (w.map f) t) 512 →
      Pf Δ (edge (w.map f) t (f q0)) 512 → Pf Δ (named (w.map f) x) Decide.H →
      Pf Δ (memAt (w.map f) t x (f y)) Decide.H →
      Pf Δ (memAt (w.map f) t x (f z)) (2^247+2^246)) :
    Pf Γ (included w q0 y z) (2^247+2^246+14) := by
  have i := liftLower Γ w q0
  have j := liftChild (Atoms.EqLogic.lower Γ w q0) (w.map Fin.succ) 0 y.succ
  have v : Pf (Atoms.EqLogic.lower Γ w q0) (Force.valid (w.map Fin.succ) 0) 512 :=
    get (.tail _ List.mem_cons_self)
  have r : Pf (Atoms.EqLogic.lower Γ w q0) (edge (w.map Fin.succ) 0 q0.succ) 512 :=
    get List.mem_cons_self
  have k := comp i j
  have v' := carryValid j v
  have act : Pf (selectChild (Atoms.EqLogic.lower Γ w q0) (w.map Fin.succ) 0 y.succ)
      (Atoms.EqLogic.active ((w.map Fin.succ).map Fin.succ) (Fin.succ 0) 0 y.succ.succ) 512 :=
    get List.mem_cons_self
  have c := C k (Fin.succ 0) y.succ.succ 0 v' (carry k ly) act
  have b := body k (Fin.succ 0) 0 v' (carryEdge j r) c
    (pad (childMember (A.map k) v' act) (by decide))
  have ch := introChild (Γ:=Atoms.EqLogic.lower Γ w q0) (w:=w.map Fin.succ)
    (q:=0) (x:=y.succ) (y:=z.succ) b
  exact introLower (Γ:=Γ) (w:=w) (p:=q0) (x:=y) (y:=z) ch

/-- The two inclusion proofs can use different local heights. -/
private theorem equality (A : Foundation.Data Γ w) (v : Pf Γ (Force.valid w p) 512)
    (a : Pf Γ (included w p x y) (2^247+2^246+14))
    (b : Pf Γ (included w p y x) (2^247+14)) :
    Pf Γ (eqAt w p x y) (2^247+2^246+24) := by
  let D := included w p y x :: included w p x y :: Γ
  have i : Force.extend id Γ D := Atoms.EqLogic.keep (fun _ h => .tail _ (.tail _ h))
  have e : Pf D (eqAt w p x y) (2^241+30) := Atoms.EqLogic.merge
    (p:=p) (x:=x) (y:=y) (w:=w) (A.map i).expand (carryValid i v)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((e.impI.impI.mp a).mp b).enlarge _ (by decide)
  have h := Atoms.EqLogic.inclDepth w p x y
  have k := Atoms.EqLogic.inclDepth w p y x
  have s := Atoms.EqLogic.eqDepth w p x y
  simp only [price,depth,K]; omega

theorem Sheet.equal (O : Force.Preorder Γ (targetSite α)) (h : Sheet Γ (targetSite α) q0 y u H z)
    (st : Union.Stage Γ α u θ H) (un : Universe Γ α U W M)
    (A : Foundation.Data Γ (targetSite α))
    (dec : Decision Γ (targetSite α) q0 y u H)
    (inc : InclusionTest Γ (targetSite α) p y u)
    (vp : Pf Γ (Force.valid (targetSite α) p) 512)
    (vq : Pf Γ (Force.valid (targetSite α) q0) 512)
    (qp : Pf Γ (edge (targetSite α) q0 p) 512)
    (ly : Pf Γ (named (targetSite α) y) 512)
    (lz : Pf Γ (named (targetSite α) z) (2^243)) :
    Pf Γ (eqAt (targetSite α) q0 y z) (2^248) := by
  have b := includeHigh (z:=z) (q0:=q0) A un.closure ly (by
    intro m Δ f i t x vt tq lx xy
    exact intoHigh (α:=f ∘ α) (t:=t) (x:=x) (p:=f p) (q0:=f q0) (h.map i)
      (st.map i) (un.map i) (A.map i) (dec.map i) (fun j => inc (comp i j))
      (carryValid i vp) (carryValid i vq) (carryEdge i qp) vt tq lx xy)
  have i := Force.addContext Γ (named (targetSite α) z)
  have D := A.map i
  have e : InclusionTest (named (targetSite α) z :: Γ) (targetSite α) q0 z y :=
    (h.map i).into (st.low.ground.equality.map i) (O.map i) D (carryValid i vq)
  have a := e.inclusion D ((un.map i).closure) (get List.mem_cons_self)
  have r := equality D (carryValid i vq) (Atoms.EqLogic.carryIncl i b) a
  exact pad (Deriv.inlineProof r lz) (by decide)

open private basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open Order.Compose.Joint.Ordinals (headClosed)

/-- One deciding refinement for an arbitrary ambient name. Its
positive responses share the same low stage and condition. -/
def Uniform (Γ : List (HF.Formula n)) (w : Site n) (u H : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t y, Pf Δ (Force.valid (w.map f) t) 512 → Pf Δ (named (w.map f) y) 512 →
    (∀ {k} {Ξ : List (HF.Formula k)} {g : Fin m → Fin k}, Force.extend g Δ Ξ →
      ∀ q, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
        Pf Ξ (edge (w.map (g ∘ f)) q (g t)) 512 →
        Decision Ξ (w.map (g ∘ f)) q (g y) (g (f u)) (g (f H)) →
        Pf Ξ .bot (2^248+2048)) → Pf Δ .bot (2^249+2^248)

/-- The two stages and the density statement on the first stage. -/
def Selections (Ω : List (HF.Formula 1)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {α : Fin 19 → Fin n},
    Force.extend α (expanded (target (site Ω))) Γ →
    ∀ {U W M}, Universe Γ α U W M → ∀ u,
    Inside Γ (targetSite α) (α 12) u (57+2^120) →
    (∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ θ H γ J, Union.Stage Δ (f ∘ α) (f u) θ H →
      Union.Stage Δ (f ∘ α) (f u) γ J → Pf Δ (.mem θ γ) 24 →
      Uniform Δ (targetSite (f ∘ α)) (f u) H → Pf Δ .bot (2^250+96)) →
    Pf Γ .bot (2^250+2^249)

private theorem readyAt (e : Force.extend α (expanded (target (site Ω))) Γ)
    (paid : closedAtInput rule.sentence ∈ Ω) :
    GroundRules.Ready Γ [rule] := by
  let Λ := Prepared.Bearing.HeadSite.Five.initial (site Ω)
  have c := (headClosed (setupTheory Λ)).map e
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact c _ (setupKept (Prepared.Bearing.HeadSite.Five.keptInitial
    (Lookup.retained (.tail _ (.tail _ paid)))))

variable {γ : Fin n}

theorem localOf (e : Force.extend α (expanded (target (site Ω))) Γ)
    (un : Universe Γ α U W M) (paid : closedAtInput rule.sentence ∈ Ω)
    (st : Union.Stage Γ α u θ H) (st' : Union.Stage Γ α u γ J)
    (rise : Pf Γ (.mem θ γ) 24) (run : Uniform Γ (targetSite α) u H) :
    Local Γ (targetSite α) u J := by
  intro m Δ f i t y vt ly inc go
  refine run i t y vt ly ?_
  intro k Ξ g j q vq qt dec
  have a := comp i j
  have e' := comp e a
  refine pad (withSheet (d:=2^248+1024) (readyAt e' paid) (targetSite ((g ∘ f) ∘ α))
    q (g y) (g (f u)) (g (f H)) ?_) (by decide)
  intro r Λ l I z table
  have b := comp a I
  have c := comp j I
  have ctx := comp e b
  have S := st.map b
  have E := S.low.ground.equality
  have O := Union.preorderAt ctx
  have R := un.map b
  have lz := S.eligible ctx R (table.live E) table.sub
  have lo := CheckRank.subsetIn S.low (st'.map b).low (carry b rise) table.sub
  have eQ := Sheet.equal (α:=(l ∘ (g ∘ f)) ∘ α) (p:=l (g t)) (q0:=l q)
    (y:=l (g y)) (z:=z) O table S R (basis ctx) (dec.map I)
    (fun k => inc (comp c k)) (carryValid c vt) (carryValid I vq)
    (carryEdge I qt) (carry c ly) lz.live
  exact go c (l q) z (carryValid I vq) (pad (carryEdge I qt) (by decide))
    (pad lo (by decide)) (pad lz.live (by decide)) (table.cover E O) eQ

theorem ofSelections (paid : closedAtInput rule.sentence ∈ Ω) (sel : Selections Ω) :
    Power.Recode Ω := by
  intro n Γ α e U W M un u low go
  refine sel e un u low ?_
  intro m Δ f i θ H γ J st st' rise run
  exact go i γ J st' (localOf (comp e i) (un.map i) paid st st' rise run)

end Recode
end Power
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
