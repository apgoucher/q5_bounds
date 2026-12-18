import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingFinish

/-! # The shorter legal witness selected at a checked coordinate

The selected prefix need only be a sequence. Comparison with a legal
history of that length identifies the prefix, and hence transfers its
least-listed move to the legal history. This produces the desired
entry of the common table without a second induction on legality. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open HeadForcing.Dependent (History Link openEx)
open HeadForcing.Dependent.Transition
open GraphKit (depth)
open Q5Bounds.Theory (ordinalFormula)
open GroundRules (Ready)
open Atoms.EqLogic (eqAt)
open Coordinates (Selection carryLegal lowerLegal)
open private reverseEq from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathDense
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {q η Y B F S T t X p s v b i a j x z R I : Fin n}

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

namespace Transfer

local notation "J" => (2^248+2^247+2^246)

private theorem swap (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (eq : Pf Γ (eqAt w p v t) (2^248+2^247+2^242))
    (h : Pf Γ (pickAt w p v x Y B F S) (2^248)) :
    Pf Γ (pickAt w p t x Y B F S) (J+6000) := by
  have self (y : Fin n) : Pf Γ (eqAt w p y y) J :=
    pad (ap (C.A.here.refl p y) vp) (by decide)
  have rev := reverseEq C.A vp eq
  have pair : EqualAt Γ w p (slots v x Y B F S) (slots t x Y B F S) J :=
    ⟨Fin.cases (pad eq (by decide)) (fun i => self (slots v x Y B F S i.succ)),
     Fin.cases (pad rev (by decide)) (fun i => self (slots v x Y B F S i.succ))⟩
  exact pad (ap (pair.transfer C.A vp (by decide) pickDepth) h)
    (by have := pickDepth; omega)

theorem entryAt (tab : Allocated Γ w I η q Y B F S T)
    (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ord : Pf Γ (ordinalFormula η) 512) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) (2^241))
    (top : Pf Γ (checkAt I η) 512)
    (lt : Pf Γ (.mem a η) 512) (ci : Pf Γ (checkAt i a) 512)
    (ba : Pf Γ (.mem b a) 512) (cj : Pf Γ (checkAt j b) 512)
    (long : Pf Γ (legalAt w p s i Y B F S) (2^246))
    (short : Pf Γ (legalAt w p t j Y B F S) (2^245))
    (selected : Selection Γ w p s j Y B F S v z (2^241))
    (link : Pf Γ (Link w p s j x) (2^241)) :
    Pf Γ (Link w p T j x) (J+35000) := by
  let P := legalAt w p s i Y B F S
  let k := Force.addContext Γ P
  have same := uniquePrefix (C.map k) (Order.extra P vq) (Order.extra P ord)
    (paid.map k) (u.map k) (Order.extra P vp) (Order.extra P pq)
    (Order.extra P lt) (Order.extra P ci) (Order.extra P ba) (Order.extra P cj)
    (get List.mem_cons_self) (Order.extra P short)
    (Order.extra P selected.hist) (pad (Order.extra P selected.past) (by decide))
  have eq := same.inlineProof long
  have hist := Coordinates.history C vp long
  have move := selected.value C vp (pad hist (by decide)) link
  have changed := swap C vp (pad eq (by decide)) move
  have yes := choose (d:=J+6000) C.A C.O vp (pad short (by decide)) changed
  let L := HF.Formula.mem b η
  let h := Force.addContext Γ L
  have hit := (tab.map h).toLink (C.map h) (Order.extra L vp) (Order.extra L vq)
    (pad (Order.extra L pq) (by decide)) (Order.extra L top) (get List.mem_cons_self)
    (Order.extra L cj) (Order.extra L yes)
  exact pad (hit.inlineProof (Order.Compose.trans ord lt ba)) (by decide)

end Transfer

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
