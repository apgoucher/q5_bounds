import Q5Bounds.Q5.Lower.Frontend.CodeHeadShortChoice

/-! # Choosing a ground index only when the move is requested

The history and the admissible-prefix test move to the checked length.
The produced step moves back to the actual length at the condition
chosen by the response, with the same output name. -/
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
variable {v : Fin n}

theorem belowEqual {r : Nat} {σ τ : Fin r → Fin n} (u : EqualAt Γ w p σ τ (2^245))
    (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239)) :
    EqualAt Γ w q σ τ (2^245+4) :=
  ⟨fun j => pad (A.lowerEq vp vq qp (u.go j)) (by decide),
    fun j => pad (A.lowerEq vp vq qp (u.back j)) (by decide)⟩

private theorem toChecked (A : Foundation.Data Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (e : Pf Γ (eqAt w p i a) 512) :
    EqualAt Γ w p (prefixArgs i s U B T t) (prefixArgs a s U B T t) (2^245) ∧
    EqualAt Γ w p (three s i X) (three s a X) (2^245) := by
  have self (z : Fin n) : Pf Γ (eqAt w p z z) (2^245) :=
    pad (ap (A.here.refl p z) vp) (by decide)
  have ia := pad e (by decide : 512 ≤ 2^245)
  have ai := pad (A.symmetry vp e) (by decide : Force.T ≤ 2^245)
  exact ⟨⟨Fin.cases ia (fun j => self (prefixArgs i s U B T t j.succ)),
           Fin.cases ai (fun j => self (prefixArgs i s U B T t j.succ))⟩,
         ⟨Fin.cases (self s) (Fin.cases ia (fun _ => self X)),
           Fin.cases (self s) (Fin.cases ai (fun _ => self X))⟩⟩

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem checkedAt (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) 512)
    (same : Pf Γ (eqAt w q i a) 512)
    (hist : Pf Γ (History w p i X s) (2^246))
    (ok : Pf Γ (GoodAt w p i s U B T t) 0) :
    EqualAt Γ w q (prefixArgs a s U B T t) (prefixArgs i s U B T t) (2^245) ∧
    Pf Γ (History w q a X s) (2^247) ∧
    Pf Γ (GoodAt w q a s U B T t) (2^247) := by
  obtain ⟨f,g⟩ := toChecked (s:=s) (U:=U) (B:=B) (T:=T) (t:=t) (X:=X) A vq same
  have small : depth (seqFormula (0:Fin 3) 1 2) ≤ 140 := by decide +kernel
  have sz : depth validPrefix ≤ 140 := by decide +kernel
  have qv := pad qp (by decide : 512 ≤ 2^239)
  have sq := refineHistory O vp vq qv hist
  have pre := refinePrefix O vp vq qv ok
  exact ⟨f.flip,pad (ap (g.transfer A vq (by decide) small) sq) (by omega),
    pad (ap (f.transfer A vq (by decide) sz) pre) (by omega)⟩

theorem backAt (A : Foundation.Data Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (same : EqualAt Γ w p (prefixArgs a s U B T t) (prefixArgs i s U B T t) (2^245))
    (step : Pf Γ (StepAt w q a s y U B T t) d) :
    Pf Γ (StepAt w q i s y U B T t) (max d (2^246)+1) := by
  have small : depth validStep ≤ 140 := by decide +kernel
  have eq := (belowEqual same A vp vq qp).fresh A vq y (by decide)
  exact pad (ap (eq.transfer A vq (by decide) small) step) (by omega)

/-- The reduced assignment, with a genuine member of the ground length.
The premises on the history are still at its own forcing condition. -/
def CheckedMoves (Γ : List (HF.Formula n)) (w : Site n) (p I X U B T t : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x a s v, Pf Δ (.mem x (f I)) 24 → Pf Δ (checkAt a x) 24 →
      Pf Δ (Force.valid (w.map f) v) 512 → Pf Δ (edge (w.map f) v (f p)) (2^239+18) →
      Pf Δ (History (w.map f) v a (f X) s) (2^247) →
      Pf Δ (GoodAt (w.map f) v a s (f U) (f B) (f T) (f t)) (2^247) →
      ∀ {e : Nat},
      (∀ {l} {Ξ : List (HF.Formula l)} {g : Fin m → Fin l}, Force.extend g Δ Ξ →
        ∀ q y, Pf Ξ (Force.valid (w.map (g ∘ f)) q) 512 →
          Pf Ξ (edge (w.map (g ∘ f)) q (g v)) 512 →
          Pf Ξ (memAt (w.map (g ∘ f)) q y (g (f X))) d →
          Pf Ξ (StepAt (w.map (g ∘ f)) q (g a) (g s) y
            (g (f U)) (g (f B)) (g (f T)) (g (f t))) d → Pf Ξ .bot e) →
      Pf Δ .bot (max d e + 2^245)

theorem CheckedMoves.good (u : CheckedMoves Γ w p I X U B T t d)
    (A : Foundation.Data Γ w) (O : Force.Preorder Γ w) (E : Order.EqEnv Γ)
    (vp : Pf Γ (Force.valid w p) 512) (ci : Pf Γ (checkAt κ I) 512) :
    GoodMoves Γ w p κ X U B T t (max d (2^246)+1) := by
  intro m Δ f j i s v vv pv idx hist ok e go
  have vv' := pad vv (by decide : 0 ≤ 512)
  refine pad (Normal.readMember (e:=max d e + 2^245) (E.map j) (O.map j) vv'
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

end Short
end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end

