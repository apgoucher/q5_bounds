import Q5Bounds.Q5.Lower.Frontend.CodeSetActive
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankUnionSpec
import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

/-! # Two successive refinements for the reverse direction of Union

Keep the condition r denying a ∈ Z, as well as a path from each current
condition to r. The equality x = u travels down that same path. At a
condition with v ∈ x and a ∈ v, replace x by u and open v ∈ u. This
produces an actual child b with v = b. Transport a ∈ v to a ∈ b and open
it at another refinement. The result is an active c in b with a = c.
Lower the first activity b in u to this last refinement. Cut this lowered
activity into the context so that both arguments of Compress apply at
one condition and to this exact b. The active c in Z now forces a ∈ Z,
contradicting the original denial along the composite path. -/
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
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}

open Prepared.Tag
open Prepared.Bearing.HeadSite (expanded)
open Measure.Pinned (targetSite)
open Force (Bundle tr)
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

open Force (valid edge carryValid carryEdge N)
open Atoms.EqLogic (eqAt memAt carryEq)
open SetArithmetic (three)
variable {s r t z u v a b j : Fin n} {α : Fin 19 → Fin n}

namespace Union
open Atoms.EqLogic (active)

open Foundation (carryMem)
open Atoms.EqLogic (carryActive)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
variable {o : Fin n}

structure Denial (Γ : List (HF.Formula n)) (w : Site n) (r t a x u z : Fin n) (d : Nat) :
    Prop where
  data : Foundation.Data Γ w
  ord : Force.Preorder Γ w
  compress : Compress Γ w u z
  vr : Pf Γ (Force.valid w r) 512
  vt : Pf Γ (Force.valid w t) 512
  edge : Pf Γ (Force.edge w t r) d
  no : Pf Γ (notMem w r a z) 512
  eq : Pf Γ (eqAt w t x u) d

theorem Denial.map (h : Denial Γ w r t a x u z d) (i : Force.extend f Γ Δ) :
    Denial Δ (w.map f) (f r) (f t) (f a) (f x) (f u) (f z) d :=
  ⟨h.data.map i,h.ord.map i,Compress.map h.compress i, carryValid i h.vr, carryValid i h.vt,
    carryEdge i h.edge, carryNotMem i h.no, carryEq i h.eq⟩

theorem Denial.next (h : Denial Γ w r t a x u z d) (i : Force.extend f Γ Δ)
    (s : Fin m) (vs : Pf Δ (Force.valid (w.map f) s) 512)
    (st : Pf Δ (Force.edge (w.map f) s (f t)) 512) :
    Denial Δ (w.map f) (f r) s (f a) (f x) (f u) (f z) (max T d+5) := by
  let g := h.map i
  have a := Foundation.chain g.data (pad g.vr (by decide)) (pad g.vt (by decide))
    (pad vs (by decide)) st g.edge
  exact ⟨g.data,g.ord,g.compress,g.vr,vs,pad a (by unfold T;omega),g.no,
    pad (g.data.lowerEq g.vt vs st g.eq) (by unfold T;omega)⟩

private theorem Denial.last (h : Denial Γ w r t a x u z d)
    (first : Pf Γ (Atoms.EqLogic.active w t b u) (2^240)) (second : Pf Γ (Atoms.EqLogic.active w t c b) 512)
    (ac : Pf Γ (eqAt w t a c) 512) : Pf Γ .bot (max d Decide.H+800) := by
  let e := Force.addContext Γ (Atoms.EqLogic.active w t b u)
  have v := h.compress e t b c (carryValid e h.vt) (get List.mem_cons_self)
    (carryActive e second)
  have l := v.inlineProof first
  have yes := assignChild h.data h.vt (pad l (by decide)) ac
  exact pad (denyMem h.vt h.edge h.no yes) (by unfold Decide.H;omega)

private theorem Denial.second (h : Denial Γ w r t a x u z d)
    (first : Pf Γ (Atoms.EqLogic.active w t b u) 512)
    (ab : Pf Γ (memAt w t a b) (2^245)) : Pf Γ .bot (max d Decide.H+1100) := by
  have self := Force.self h.data.order (pad h.vt (by decide))
  refine pad (Foundation.witness (k:=max (max T d+5) Decide.H+800) ab (pad h.vt (by decide))
    self ?_) (by unfold Decide.H T;omega)
  intro m Δ f i s c vs st second ac
  let j := h.next i s vs st
  have v := Force.active_down (x:=f b) (y:=f u) j.ord (carryValid i h.vt)
    vs (pad st (by decide)) (carryActive i first)
  exact j.last (b:=f b) v second ac

theorem Denial.contradiction (h : Denial Γ w r t a x u z d)
    (vx : Pf Γ (memAt w t v x) (2^245)) (av : Pf Γ (memAt w t a v) 512) :
    Pf Γ .bot (max d Decide.H+1500) := by
  have vu := Decide.transport h.data h.vt (ap (h.data.here.refl t v) h.vt) h.eq vx
  have self := Force.self h.data.order (pad h.vt (by decide))
  refine pad (Foundation.witness (k:=max (max T d+5) Decide.H+1100) vu (pad h.vt (by decide))
    self ?_) (by unfold Decide.H T;omega)
  intro m Δ f i s b vs st first vb
  let j := h.next i s vs st
  have g := lower j.data (carryValid i h.vt) vs st (carryMem i av)
  have l := Decide.transport j.data vs (ap (j.data.here.refl s (f a)) vs) vb g
  exact j.second first (pad l (by decide))

end Union

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
