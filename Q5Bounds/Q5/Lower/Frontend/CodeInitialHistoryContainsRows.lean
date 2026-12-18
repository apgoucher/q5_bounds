import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionFixedAt
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryOld
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryReply

/-! # Inclusion of the old image from membership transfer

A forced member of the old image is densely equal to an active
output. Its tag supplies a valid earlier condition and a literal child
active there. Move the child's membership at that condition and
restrict it along the edge recovered from the tag. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (two)
open Force (Pf Site pad ap comp carryValid carryEdge)
open HeadForcing.Dependent.Transition
open DC.First (tr introAt introEvery)
open Atoms.EqLogic (memAt carryEq)
open Decide (carryNotMem denyMem childMember transport)

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {w v : Site n} {q Y X E x t : Fin n}

namespace Old

def Forward (Γ : List (HF.Formula n)) (w v : Site n) (E x X : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p a b, Pf Δ (Force.valid (w.map f) p) 512 → Pf Δ (entry (f E) a b) 2048 →
      Pf Δ (memAt (w.map f) p a (f x)) (2^246) →
      Pf Δ (Force.valid (v.map f) p) (2^246+1000) ∧
      Pf Δ (memAt (v.map f) p b (f X)) (2^246+1000)

theorem Forward.map (a : Forward Γ w v E x X) (i : Force.extend f Γ Δ) :
    Forward Δ (w.map f) (v.map f) (f E) (f x) (f X) := fun j => a (comp i j)

private theorem respond {r b z : Fin n} (name : Name Γ w x E Y) (A : Foundation.Data Γ w)
    (D : Short.Rules Γ v) (h : Forward Γ w v E x X)
    (vr : Pf Γ (Force.valid v r) 512) (rz : Pf Γ (Force.edge v r z) 512)
    (active : Pf Γ (Atoms.EqLogic.active v r b Y) 512)
    (eq : Pf Γ (Atoms.EqLogic.eqAt v r t b) 512) (no : Pf Γ (Decide.notMem v z t X) 512) :
    Pf Γ .bot (2^246+18000) := by
  refine pad (name.inspect (r:=r) (b:=b) (d:=2^246+15000) D active ?_) (by decide)
  intro k Θ o u p a vp rp act ab
  have live := carryValid u vr
  have old := childMember (A.map u) vp act
  obtain ⟨vp',fresh⟩ := h u p a (o b) vp ab (pad old (by decide))
  have B := D.A.map u
  have lower := (Force.Laws.here B.order).down (r:=2) (.mem 0 1) p (o r) (two (o b) (o X))
  have here : Pf Θ (memAt (v.map o) (o r) (o b) (o X)) (2^246+2000) :=
    pad (ap (ap (ap (ap lower vp') live) rp) fresh) (by decide)
  have hit := transport B live (B.symmetry live (carryEq u eq))
    (ap (B.here.refl (o r) (o X)) live) here
  exact pad (denyMem live (carryEdge u rz) (carryNotMem u no) hit) (by decide)

private theorem member (name : Name Γ w x E Y) (A : Foundation.Data Γ w)
    (D : Short.Rules Γ v) (h : Forward Γ w v E x X)
    (vq : Pf Γ (Force.valid v q) 512) (mem : Pf Γ (memAt v q t Y) 0) :
    Pf Γ (memAt v q t X) (2^246+2^245) := by
  refine pad (Decide.regular (σ:=two t X) (d:=2^246+20000) D.A vq (.mem 0 1) (by decide) ?_)
    (by decide)
  intro m Δ f i z vz zq no
  rw [SetArithmetic.two_map] at no
  refine pad (Foundation.witness (k:=2^246+18000) (Foundation.carryMem i mem) vz zq ?_)
    (by decide)
  intro l Ξ g j r b vr rz active eq
  have ij := comp i j
  exact respond (r:=r) (b:=b) (z:=g z) (t:=g (f t)) (name.map ij)
    (A.map ij) (D.map ij) (h.map ij) vr rz active eq
    (carryNotMem (x:=f t) (y:=f X) j no)

theorem Name.contains (name : Name Γ w x E Y) (A : Foundation.Data Γ w)
    (D : Short.Rules Γ v) (h : Forward Γ w v E x X) (q : Fin n) :
    Pf Γ (PathName.contains v q Y X) (2^247) := by
  refine pad (introEvery (φ:=.imp (.mem 0 1) (.mem 0 2)) (σ:=two Y X)
    (d:=2^246+2^245+10) (by decide) ?_) (by decide)
  intro m Δ f i t
  refine introAt (a:=.mem 0 1) (b:=.mem 0 2) (σ:=Fin.cases t (f ∘ two Y X))
    (d:=2^246+2^245) (f q) (by decide) ?_
  intro l Θ g j z vz _ mem
  have ij := comp i j
  exact member (t:=g t) (q:=z) (name.map ij) (A.map ij) (D.map ij) (h.map ij)
    (pad vz (by decide)) mem

end Old

variable {α : Fin 7 → Fin n} {p η r C B T C' B' r' x' u : Fin n}

/-- Earlier conditions are fixed. Moving membership in the carrier
therefore puts the same condition in the later carrier. -/
theorem Scope.validLater (s : Scope Γ α p t η r x C B T C' B' r' x' q)
    (h : Pf Γ (.mem u C) 512) : Pf Γ (.mem u C') 2000 := by
  have j := Force.addContext Γ (.mem u C)
  have a := s.map j
  have e := conditionFixedShort (q:=u) a.graph.toCore a.low (Force.get List.mem_cons_self)
  have m := applyTwo (P:=.mem 0 1) (by decide) a.graph.part.test e
    (pad a.images.carrier (by decide))
  have r : Pf _ (.mem u C') 1149 :=
    ap (m.left (of_decide_eq_true rfl)) (Force.get (d:=0) List.mem_cons_self)
  exact pad (r.inlineProof h) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
