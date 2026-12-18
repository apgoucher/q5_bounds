import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryDecision

/-! # Projected decision rows still expose their original ground entry -/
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

namespace Resolve

theorem decode (u : Projected.Lookup Γ w I F R κ T) (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (v : Pf Γ (Link w p T x y) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q i j a b, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) (2^239) →
        Pf Δ (checkAt a i) 512 → Pf Δ (checkAt b j) 512 →
        Pf Δ (eqAt (w.map f) q (f x) a) (2^248+30000) →
        Pf Δ (eqAt (w.map f) q (f y) b) (2^248+30000) →
        Pf Δ (.mem j (f F)) 512 → Pf Δ (entry (f R) i j) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max d (max e (2^248))+2^242) := by
  let bnd := max e (2^248+100000)
  refine pad (openLink (e:=bnd+2^241+700) C vp v ?_) (by unfold bnd; omega)
  intro m Δ f k q c vq qp act pr
  refine pad (u (e:=bnd+650) k q c act ?_) (by unfold bnd; omega)
  intro l Ξ g j _ i t r ord check _ fact
  have kj := comp k j
  refine pad (withCheck (Q:=.bot) (d:=bnd+600) (C.checks.map kj) i
    (of_decide_eq_true rfl) ?_) (by unfold bnd; omega)
  intro o Θ h z a ca
  have kjz := comp kj z
  refine pad (withCheck (Q:=.bot) (d:=bnd+550) (C.checks.map kjz) (h t)
    (of_decide_eq_true rfl) ?_) (by unfold bnd; omega)
  intro o' Λ α z' b cb
  have all := comp kjz z'
  have both := comp z z'
  have jboth := comp j both
  have D := C.map all
  have v₁ := carryValid jboth vq
  have c₁ := carryCheck z' ca
  have c₂ := carryCheck both check
  have ord' : Pf Λ (ordered (α (h i)) (α (h t)) (α (h r))) 24 := carry both ord
  have yes := Inject.checkPair D.A D.E D.O D.pair D.zero D.uniq v₁
    (pad c₁ (by decide)) (pad cb (by decide)) c₂ ord'
  have actual := carry jboth pr
  rw [Inject.pairRename] at actual
  refine pad (Inject.inject (e:=e) D.A D.O v₁ actual yes ?_) (by unfold bnd; omega)
  intro o'' Υ β z'' s vs sq left right
  have full := comp all z''
  have rest := comp jboth z''
  have O := C.O.map full
  have vq' := carryValid rest vq
  have pq := carryEdge rest qp
  have sp := chainJoin O (carryValid full vp) vq' vs sq pq
  have live := fact.map (comp both z'')
  exact go full s (β (α (h i))) (β (α (h t))) (β (α a)) (β b)
    vs (pad sp (by decide)) (pad (carryCheck z'' c₁) (by decide))
    (pad (carryCheck z'' cb) (by decide)) left right live.member live.row

end Resolve

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName.Enumeration
end
