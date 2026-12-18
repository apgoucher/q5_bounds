import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortTag

/-! # Meeting one dense row over a ground lower bound -/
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
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

/-- Ground density gives a later y below z, its projection q, and
publication of the row at that projection. The input cutoff and
projection are those of the lower bound already obtained by mixing. -/
def Density (Γ : List (HF.Formula n)) (w W : Site n) (I F T κ : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x v z, Pf Δ (.mem x (f I)) 24 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (.mem z (f F)) 512 →
      Pf Δ (cutF z (f κ) v) 512 →
      ∀ {e : Nat}, (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q y, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) 512 →
          Pf Ξ (.mem y (g (f F))) 512 → Pf Ξ (cutF y (g (f κ)) q) 512 →
          Pf Ξ (Force.valid (W.map (g ∘ f)) y) 512 →
          Pf Ξ (Force.valid (W.map (g ∘ f)) (g z)) 512 →
          Pf Ξ (edge (W.map (g ∘ f)) y (g z)) (2^245) →
          Posts Ξ (w.map (g ∘ f)) q (g (f T)) (g x) y → Pf Ξ .bot e) →
      Pf Δ .bot (max (2^249) e + 2^243)

theorem Arc.ofStep (O : Force.Preorder Γ w) (P : Force.Preorder Γ W)
    (vq : Pf Γ (Force.valid w q) 512) (vv : Pf Γ (Force.valid w v) 512)
    (qv : Pf Γ (edge w q v) 512) (hy : Pf Γ (.mem y F) 512)
    (hz : Pf Γ (.mem z F) 512) (cy : Pf Γ (cutF y κ q) 512)
    (cz : Pf Γ (cutF z κ v) 512) (vy : Pf Γ (Force.valid W y) 512)
    (vz : Pf Γ (Force.valid W z) 512) (step : Pf Γ (edge W y z) (2^245)) :
    Arc Γ w W F κ q y z (2^248+1000000) := by
  refine ⟨hy,hz,⟨q,cy,vq,pad (ap (O.refl q) vq) (by decide)⟩,
    ⟨v,cz,vv,pad qv (by decide)⟩,?_⟩
  intro m Δ f k r vr ry _
  exact pad (chainJoin (P.map k) (carryValid k vz) (carryValid k vy) vr ry
    (carryEdge k step)) (by decide)

/-- Every dense row of the cone yields the two links requested by the
short-history argument. The actual check of y is shared by the links. -/
theorem Density.meets (u : Density Γ w W I F T κ) (C : Rules Γ w)
    (P : Force.Preorder Γ W) (write : Write Γ w W F κ B) : Meets Γ w I F B T κ (2^249) := by
  intro m Δ f j x a v z Z hx ca vv hz cv cZ e go
  refine pad (u (e:=max e (2^240)+48) j x v z hx vv hz cv ?_) (by omega)
  intro l Ξ g k q y vq qv hy cy vy vz step row
  have jk := comp j k
  have cut := carry k cv
  rw [Order.Compose.renCut] at cut
  have hv := carryValid k vv
  have A := C.map jk
  have arc := Arc.ofStep A.O (P.map jk) vq hv qv hy (carry k hz) cy cut vy vz step
  have post : Posts Ξ (w.map (g ∘ f)) q (g (f B)) y (g z) := write jk q y (g z) vq arc
  refine pad (withCheck (d:=e) (Q:=.bot) A.checks y (of_decide_eq_true rfl) ?_) (by omega)
  intro o Λ h r b cb
  have t := comp k r
  have D := A.map r
  have vq' := carryValid r vq
  have cb' := pad cb (show 0 ≤ 512 by decide)
  have p1 : Posts Λ ((w.map (g ∘ f)).map h) (h q) (h (g (f B))) (h y) (h (g z)) :=
    fun z => post (comp r z)
  have p2 : Posts Λ ((w.map (g ∘ f)).map h) (h q) (h (g (f T))) (h (g x)) (h y) :=
    fun z => row (comp r z)
  have cz := carryCheck t cZ
  have right := p1.link D vq' cb' cz
  have ca' := carryCheck t ca
  have left := p2.link D vq' (pad ca' (by decide)) cb'
  have hvq := carryEdge r qv
  exact go t (h q) (h y) b vq' hvq (carry r hy) cb' right left
end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

