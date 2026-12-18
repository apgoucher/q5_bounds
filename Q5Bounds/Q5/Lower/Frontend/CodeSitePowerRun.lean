import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerRunGood
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerFullReverse
import Q5Bounds.Q5.Lower.Frontend.CodeSitePowerTransitionRead

/-! # The history from dependent choice passes the good-prefix test -/

set_option pp.maxSteps 1500
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get ap pad carry comp edge carryEdge carryValid checkAt)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open Decide (carryCheck)
open HeadForcing.Dependent (Link History nextLaw)
open HeadForcing.Dependent.Transition (GoodAt StepAt prefixArgs prefixMap validStep validPrefix)
open HeadForcing.Dependent.Transition.Short (Rules linkSlots carryLink belowLink)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {U B T D u v t x y z i j a b c I J p q r s κ σ X Y : Fin n}

open HeadForcing.Dependent (Previous readIndex openFour)
open HeadForcing.Dependent.Transition (carryHistory refineHistory params mapTable)
open BoundedName (Table)
local notation "transition" => HeadForcing.Dependent.Transition.test

namespace RunProof
variable {H : Fin n}

private theorem smallerIncludes (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula i) 128)
    (ci : Pf Γ (checkAt I i) 512) (cj : Pf Γ (checkAt J j) 512)
    (ji : Pf Γ (.mem j i) 24) (prev : Pf Γ (Previous w p a s I) (2^242)) :
    Includes Γ w p J a s := by
  intro l Ξ g b q k z vq qp mem hit
  have R := C.map b
  have o := carry b ord
  rw [Order.Compose.renOrd] at o
  have m := smaller R vq o (carryCheck b ci) (carryCheck b cj) (carry b ji) mem
  have rel := Previous.below R.O (carryValid b vp) vq (pad qp (by decide)) (Previous.map b prev)
  exact pad (Previous.use R.O vq rel m hit) (by decide)

theorem restricted (C : Rules Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vv : Pf Γ (Force.valid w v) 512)
    (pv : Pf Γ (edge w p v) (2^241))
    (ord : Pf Γ (ordinalFormula i) 128)
    (ci : Pf Γ (checkAt I i) 512)
    (prev : Pf Γ (Previous w p a s I) (2^241))
    (rows : Rows Γ w v i s U B T D 72) :
    Pf Γ (GoodAt w p I a U B T D) (2^246+2^244) := by
  refine pad (Rows.good (d:=level+11000) ?_ C vp ci) (by decide)
  intro l Ξ g b j J ji cj
  refine pad (rowIntro (d:=level+10500) ?_) (by decide)
  intro m Δ f k q y vq qp read
  have bk := comp b k
  have R := C.map bk
  have hp := carryValid bk vp
  have qv := chainJoin R.O (carryValid bk vv) hp vq qp (carryEdge bk pv)
  have o := carry bk ord
  rw [Order.Compose.renOrd] at o
  have rel := Previous.below R.O hp vq (pad qp (by decide)) (Previous.map bk prev)
  have cx := carryCheck bk ci
  have cy := pad (carryCheck k cj) (by decide : 24 ≤ 512)
  have ij := carry k ji
  have sub : Includes Δ (w.map (f ∘ g)) q (f J) (f (g a)) (f (g s)) :=
    smallerIncludes R vq o cx cy ij (pad rel (by decide))
  have mem := checkedMember R vq cx cy (pad ij (by decide))
  have orig := Previous.use R.O vq rel mem read
  have hit := rowApply vq (pad qv (by decide)) (rows bk (f j) (f J) ij (carryCheck k cj)) orig
  exact pad (transferStep sub R vq hit) (by decide)

private theorem wholeIncludes (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (prev : Pf Γ (Previous w p a s I) (2^241))
    (part : Pf Γ (History w p I X a) (2^241))
    (hist : Pf Γ (History w p κ X s) (2^244)) : Includes Γ w p I s a := by
  intro m Δ f k q j z vq qp mem read
  have R := C.map k
  have v := carryValid k vp
  have b := pad qp (by decide : 0 ≤ 2^239)
  have rel := Previous.below R.O v vq b (Previous.map k prev)
  have sub := refineHistory R.O v vq b (carryHistory k part)
  have all := refineHistory R.O v vq b (carryHistory k hist)
  exact pad (Previous.reverse R vq (pad rel (by decide)) (pad sub (by decide))
    (pad all (by decide)) mem read) (by decide)

private theorem resolved (C : Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (vv : Pf Γ (Force.valid w v) 512) (pv : Pf Γ (edge w p v) (2^241))
    (table : Table Γ transition (params w κ X U B T D) H r)
    (ord : Pf Γ (ordinalFormula i) 128) (ci : Pf Γ (checkAt I i) 512)
    (old : Rows Γ w v i s U B T D 72)
    (hist : Pf Γ (History w p κ X s) (2^244))
    (read : Pf Γ (Link w p s I z) (2^244))
    (part : Pf Γ (History w p I X a) (2^241))
    (prev : Pf Γ (Previous w p a s I) (2^241))
    (hit : Pf Γ (Link w p s I y) (2^241))
    (act : Pf Γ (Link w p r a y) 0) :
    Pf Γ (StepAt w p I s z U B T D) (2^246+2^245+11000) := by
  have good := restricted C vp vv pv ord ci prev old
  have yes := transitionStep C vp table (pad part (by decide)) (pad act (by decide)) good
  have out := transferStep (wholeIncludes C vp prev part hist) C vp yes
  have eq := historyUnique C vp (pad hist (by decide)) (pad hit (by decide)) (pad read (by decide))
  exact pad (stepValue C.A vp eq out) (by decide)

private theorem vecMap (f : Fin n → Fin m) :
    f ∘ Fin.cases s (three r X κ) = Fin.cases (f s) (three (f r) (f X) (f κ)) :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))

theorem Rows.map (u : Rows Γ w v i s U B T D d) (b : Force.extend f Γ Δ) :
    Rows Δ (w.map f) (f v) (f i) (f s) (f U) (f B) (f T) (f D) d :=
  fun j => u (comp b j)

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem checkedRow (C : Rules Γ w) (vv : Pf Γ (Force.valid w v) 512)
    (table : Table Γ transition (params w κ X U B T D) H r)
    (hist : Pf Γ (History w v κ X s) (2^240))
    (law : Pf Γ (tr v w.carrier w.order (Fin.cases s (three r X κ)) nextLaw) 0)
    (ck : Pf Γ (checkAt κ σ) 512)
    (ord : Pf Γ (ordinalFormula i) 128)
    (ci : Pf Γ (checkAt I i) 512) (hi : Pf Γ (.mem i σ) 0)
    (old : Rows Γ w v i s U B T D 72) :
    Pf Γ (RowAt w v I s U B T D) work := by
  refine pad (rowIntro (d:=2^246+2^245+25000) ?_) (by decide)
  intro m Δ f k p z vp pv read
  refine pad (proveStep (e:=2^246+2^245+24000) (C.O.map k) (2^246+2^245+11000) ?_) (by decide)
  intro l Ξ g b q vq qp no
  have kb := comp k b
  have R := C.map kb
  have hv := carryValid kb vv
  have hp := carryValid b vp
  have pv' := carryEdge b pv
  have qv := chainJoin R.O hv hp vq qp pv'
  have len := checkedMember R vq (carryCheck kb ck) (carryCheck kb ci) (pad (carry kb hi) (by decide))
  have all := refineHistory R.O hv vq (pad qv (by decide)) (carryHistory kb hist)
  have rd := carryLink b read
  have here := belowLink R.O hp vq (pad qp (by decide)) rd
  have nw := carryAt kb law
  rw [vecMap] at nw
  have low := descend (a:=nextLaw) R.O (.every .arrow) (by decide +kernel) hv vq
    (pad qv (by decide)) nw
  refine pad (readIndex (i:=g (f I)) (l:=2^246+2^245+21000) R.O vq low len ?_)
    (by decide +kernel)
  intro n' Λ h c t a y vt tq row
  have v₁ := pad vt (by decide : 0 ≤ 512)
  have S := R.map c
  have sub := refineHistory S.O (carryValid c vq) v₁ tq (carryHistory c all)
  have hit := belowLink S.O (carryValid c vq) v₁ tq (carryLink c here)
  refine pad (openFour (d:=2^246+2^245+18000) S.O v₁ row ?_) (by decide)
  intro m' Θ α e u vu ut seq prev src act
  have ce := comp c e
  have j := comp kb ce
  have L := C.map j
  have ht := carryValid e v₁
  have hu := pad vu (by decide : 0 ≤ 512)
  have hq := carryValid ce vq
  have tq' := carryEdge e tq
  have uq := chainJoin L.O hq ht hu ut tq'
  have uv := chainJoin L.O (carryValid j vv) hq hu uq (carry ce qv)
  have fu := carryHistory e sub
  have lnk := carryLink e hit
  have whole := refineHistory L.O ht hu ut fu
  have read' := belowLink L.O ht hu ut lnk
  have o := carry j ord
  rw [Order.Compose.renOrd] at o
  have ans := resolved L hu (carryValid j vv) (pad uv (by decide)) (mapTable table j)
    o (carryCheck j ci) (old.map j) (pad whole (by decide)) (pad read' (by decide))
    seq prev src act
  exact pad (no ce u hu (pad uq (by decide)) ans) (by decide)

theorem solution (C : Rules Γ w) (vv : Pf Γ (Force.valid w v) 512)
    (ready : GroundRules.Ready Γ [goodRunRule]) (ord : Pf Γ (ordinalFormula σ) 24)
    (ck : Pf Γ (checkAt κ σ) 512)
    (table : Table Γ transition (params w κ X U B T D) H r)
    (hist : Pf Γ (History w v κ X s) (2^240))
    (law : Pf Γ (tr v w.carrier w.order (Fin.cases s (three r X κ)) nextLaw) 0) :
    Pf Γ (GoodAt w v κ s U B T D) (2^247) := by
  refine pad (Rows.good (d:=work+32) (RunProof.induction ready ?_) C vv ck) (by decide)
  intro m Δ f k i I hi ci prev
  have o := carry k ord
  rw [Order.Compose.renOrd] at o
  have l := carryAt k law
  rw [vecMap] at l
  exact checkedRow (C.map k) (carryValid k vv) (mapTable table k) (carryHistory k hist) l
    (carryCheck k ck) (Order.Compose.ordinalDown o hi) (pad ci (by decide)) hi
    (before o hi prev)
end RunProof

theorem goodRun (paid : closedAtInput goodRunRule.sentence ∈ Ω) : GoodRun Ω := by
  intro n Γ α θ H u β M t y σ C R κ p X D U B T h _ v bound r s vv _ tbl hist law
  have basis := h.paid.basis
  have facts : Rules Γ ⟨C,R,α 16⟩ :=
    ⟨h.data,h.order,basis.ords.ground.equality,basis.pair,h.paid.zero,basis.unique,h.paid.checks⟩
  exact RunProof.solution facts vv (BoundedName.receipt h.scope paid) h.ordinal
    (pad h.slice.choice.input (by decide)) tbl hist law

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Power.Recode.Common
end
