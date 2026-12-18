import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecisionLookup

/-! # Returning an actual decision

Only the ground index and the compared condition are identified.
The name of the value comes directly from the original decision row.
Thus the forced equalities used to read the two checks never have to
become equalities of names. -/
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

open SetArithmetic (three)
open private Short.changeRight
  from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortArc
open private Short.recover
  from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortCompose

namespace Resolve
variable {Z M H o i' o' a' b' : Fin n}

def Ask (Γ : List (HF.Formula n)) (w v : Site n) (z h j Y U : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ k o J b, Pf Δ (Force.valid (w.map f) k) 512 →
      Pf Δ (edge (w.map f) k (f h)) (2^245) →
      Pf Δ (Force.valid (v.map f) o) 512 →
      Pf Δ (checkAt J (f j)) 512 →
      Pf Δ (Atoms.EqLogic.active (v.map f) o b (f Y)) 512 →
      Pf Δ (Link (v.map f) o (f U) J b) 512 →
      Covers Δ (v.map f) (f z) k o → Pf Δ .bot d

theorem Ask.map (u : Ask Γ w v z h j Y U d) (i : Force.extend f Γ Δ) :
    Ask Δ (w.map f) (v.map f) (f z) (f h) (f j) (f Y) (f U) d :=
  fun k => u (comp i k)

private theorem covered (E : Order.EqEnv Γ) (a : Arc Γ w v F κ p i o (2^244+12))
    (u : Pf Γ (.eq z i) 0) : Covers Γ v z p o := by
  intro m Δ f j r vr rz rp
  have ri := Short.changeRight (W:=v.map f) (x:=f z) (y:=f i) (E.map j) (carry j u) rz
  let P := edge (v.map f) r (f i)
  have h : Force.extend f Γ (P :: Δ) := fun _ l => .tail _ (j _ l)
  have end' := a.below h r (Order.extra P vr) (get List.mem_cons_self) (Order.extra P rp)
  apply (ri.cut end').enlarge _ (by decide)
  have dep (s t : Fin m) : depth (edge (v.map f) s t) = 24 := rfl
  simp only [price,depth,K,dep]
  omega

private theorem changeRow (E : Order.EqEnv Γ) (ix : Pf Γ (.eq j i) (2^248+100000))
    (oy : Pf Γ (.eq x o) (2^248+100000)) (hi : Pf Γ (entry R i x) 512) :
    Pf Γ (entry R j o) (2^248+102000) := by
  have same : ∀ k, Pf Γ (.eq (three R i x k) (three R j o k)) (2^248+100010) :=
    Fin.cases (pad (E.refl _) (by decide))
      (Fin.cases (pad (E.symm ix) (by decide))
        (Fin.cases (pad oy (by decide)) fun i => i.elim0))
  have sm : depth (entry (0:Fin 3) 1 2) ≤ 32 := by decide +kernel
  have mp := E.substitute (entry (0:Fin 3) 1 2) (sm.trans (by decide)) _ _ same
  exact pad (ap mp hi) (by decide)

theorem finish (C : Rules Γ w) (agree : Pf Γ (Same.allChecks w) (2^246+31))
    (cone : Cone Γ v s F) (table : Origin.Table Γ v Y U I F H R)
    (vp : Pf Γ (Force.valid w p) 512) (ph : Pf Γ (edge w p h) (2^245))
    (cz : Pf Γ (checkAt Z z) 512) (cj : Pf Γ (checkAt J j) 512)
    (ci : Pf Γ (checkAt a i) 512) (cx : Pf Γ (checkAt b x) 512)
    (ix : Pf Γ (eqAt w p J a) (2^248+30004))
    (ox : Pf Γ (eqAt w p y b) (2^248+30004))
    (row : Pf Γ (entry R i x) 512) (u : Row Γ w v F κ p Z y i' o a' b')
    (end' : Ask Γ w v z h j Y U d) : Pf Γ .bot (max d (2^249)+480) := by
  have gz := Same.toGround agree (pad vp (by decide)) (pad cz (by decide)) (pad u.ca (by decide))
  have gj := Same.toGround agree (pad vp (by decide)) (pad cj (by decide)) (pad ci (by decide))
  have right := Short.recover C.A agree vp cx u.cb ox u.right
  have fact := changeRow C.E (pad (ap gj ix) (by decide)) right row
  let P := HF.Formula.eq z i'
  let Q := Force.valid v o
  have a₁ := Force.addContext Γ P
  have a₂ := Force.addContext (P :: Γ) Q
  have ab := comp a₁ a₂
  have next := (table.map ab).read (e:=d) (C.E.map ab)
    (x:=j) (y:=o) (Order.extra Q (Order.extra P fact))
  have finish : Pf (Q :: P :: Γ) .bot (max (max (2^248+102000) 13000) d + 400) := by
    apply next
    intro m Δ f k l t cl active hit
    have all := comp ab k
    have cov : Covers (Q :: P :: Γ) v z p o := covered (C.E.map ab) (u.laws.map ab) (z:=z)
      (get (.tail _ List.mem_cons_self))
    exact end' all (f p) (f o) l t (carryValid all vp) (carryEdge all ph)
      (carry k (get (u:=Q) List.mem_cons_self)) cl active hit (cov.map k)
  have un := (Order.extra P (cone.valid u.laws.right)).cut finish
  apply ((ap gz u.left).cut un).enlarge _ (by omega)
  exact of_decide_eq_true rfl

end Resolve

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
