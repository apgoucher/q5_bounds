import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEarlier
import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryLegal
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingPrefixes

/-! # A least listed move extends the completed shorter history

With a completed history fixed, deny such an extension below v.
For each candidate row, the induction hypothesis makes its index
minimal. The denial therefore excludes the row itself. A single
refinement carrying a listed move now gives a contradiction. -/
set_option pp.maxSteps 2000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three two)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing
open HeadForcing.Dependent (History Link openEx openBoth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (eqAt memAt carryEq)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice (seqFormula)
open Decide (carryCheck)
open Foundation (carryMem)
open Order.Compose (Hit Goal done small)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {q p r s t x y z a b i j u v Y B F S σ T η : Fin n}

open GroundRules (Ready)
open private Short.rawLinkSlots from Q5Bounds.Q5.Lower.Frontend.CodeHeadShortEarlier
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown

namespace Coverage
variable {l h c I J L R X : Fin n}

local notation "J₀" => (2^249+2^246)

namespace Eliminate
open private memberTerm from Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEarlier
open Least (noneBefore indexed witnessF afterMem)
attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem picked (C : Short.Rules Γ w) (vv : Pf Γ (Force.valid w v) 512)
    (cs : Pf Γ (checkAt S σ) 512) (o : Pf Γ (ordinalFormula σ) 512)
    (ih : Pf Γ (prior w v σ s Y B F b) 0)
    (bs : Pf Γ (.mem b σ) 0) (cj : Pf Γ (checkAt j b) 0)
    (vr : Pf Γ (Force.valid w r) 512) (rv : Pf Γ (edge w r v) 0)
    (mem : Pf Γ (memAt w r x Y) 0) (move : Pf Γ (Link w r B s x) 0)
    (listed : Pf Γ (Link w r F j x) 0) :
    Pf Γ (pickAt w r s x Y B F S) J₀ := by
  have minimal := first C o bs ih vv vr rv cj x S
  have live := Decide.Graph.realiseAt w r C.E C.pair C.zero C.uniq cs (pad bs (by decide))
    (pad cj (by decide))
  have yes := Decide.childMember C.A vr live
  let ρ := slots s x Y B F S
  let τ : Fin 7 → Fin n := Fin.cases j ρ
  refine pad (forceBoth (σ:=ρ) (P:=.mem 1 2) (S:=afterMem) (d:=0) (e:=2^248+6800)
    C.A C.O vr (.inr ⟨1,2,rfl⟩) .arrow (by decide +kernel)
    (memberTerm (w:=w) (ρ:=ρ) (u:=1) (v:=2) mem) ?_) (by decide)
  refine forceBoth (P:=entry (3:Fin 6) 0 1) (S:=ex witnessF) (d:=0) (e:=2^248+5200)
    C.A C.O vr (.inl .arrow) .arrow (by decide +kernel) ?_ ?_
  · rw [Short.rawLinkSlots]
    exact move
  refine forceEx (i:=j) (φ:=witnessF) (d:=2^248+3700) C.O vr .arrow (by decide +kernel) ?_
  refine forceBoth (P:=.mem (0:Fin 7) 6) (S:=indexed) (d:=2^247) (e:=2^248+2100)
    C.A C.O vr (.inr ⟨0,6,rfl⟩) .arrow (by decide +kernel)
    (memberTerm (w:=w) (ρ:=τ) (u:=0) (v:=6) (pad yes (by decide))) ?_
  refine forceBoth (P:=entry (5:Fin 7) 0 2) (S:=noneBefore) (d:=0) (e:=2^248+500)
    C.A C.O vr (.inl .arrow) (.every .arrow) (by decide +kernel) ?_ (pad minimal (by decide))
  rw [Short.rawLinkSlots]
  exact listed

theorem exclude (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (vv : Pf Γ (Force.valid w v) 512) (vq' : Pf Γ (edge w v q) 0)
    (cs : Pf Γ (checkAt S σ) 512) (o : Pf Γ (ordinalFormula σ) 512)
    (paid : Ready Γ [registration])
    (legal : Pf Γ (legalAt w q T i Y B F S) (2^249+2^245+12000))
    (deny : ∀ {k} {Ξ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Ξ →
      ∀ p b, Pf Ξ (Force.valid (w.map g) p) 512 →
        Pf Ξ (edge (w.map g) p (g v)) (2^239) →
        Pf Ξ (legalAt (w.map g) p (g T) (g i) (g Y) (g B) (g F) (g S)) J₀ →
        Pf Ξ (pickAt (w.map g) p (g T) b (g Y) (g B) (g F) (g S)) J₀ →
        Pf Ξ .bot (J₀+6500)) :
    Hit Γ (.all (test w v σ T Y B F)) (J₀+6500+33) := by
  refine prove paid ?_
  intro m Δ f k b j r x ih bs cj vr rv mem move listed
  have D := C.map k
  have vv₁ := carryValid k vv
  have vq₁ := carryValid k vq
  have rq := chainJoin D.O vq₁ vv₁ vr rv (carryEdge k vq')
  have o' := carry k o
  rw [Order.Compose.renOrd] at o'
  have sel := picked D vv₁ (carryCheck k cs) o' ih bs cj vr rv mem move listed
  have ok := descend (a:=PathName.legal) D.O .arrow legalDepth vq₁ vr
    (pad rq (by decide)) (Coordinates.carryLegal k legal)
  exact deny k r x vr (pad rv (by decide)) (pad ok (by have := legalDepth; omega)) sel

end Eliminate

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem respond (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (o : Pf Γ (ordinalFormula η) 512) (paid : Ready Γ [coordinateRule])
    (u : UniquePick Γ w q Y B F S)
    (cs : Pf Γ (checkAt S σ) 512) (os : Pf Γ (ordinalFormula σ) 512)
    (extra : Ready Γ [Eliminate.registration]) (hits : Hits Γ w q η Y B F σ) :
    Respond Γ w q η Y B F S := by
  intro m Δ f k a i R v ae ci cov tab hist vv vq' deny
  have D := C.map k
  have vq₁ := carryValid k vq
  have o' := carry k o
  have os' := carry k os
  rw [Order.Compose.renOrd] at o' os'
  have oa := Order.Compose.ordinalDown o' ae
  have ck := pad ci (by decide : 0 ≤ 512)
  have trun : Truncates Δ (w.map f) (f q) a R (f Y) (f B) (f F) (f S) :=
    tab.truncates D vq₁ (pad oa (by decide)) (paid.map k) (u.map k) ck cov
  have legal := Completion.legalTable D vq₁ ck cov tab trun hist
  have none := Eliminate.exclude D vq₁ vv vq' (carryCheck k cs) os' (extra.map k) legal deny
  refine hits k a i R v ae ci hist vv vq' ?_
  intro m₁ Ξ g l p b j x vp pv bs cj mem move listed
  have all := none.map l
  rw [Eliminate.universalMap] at all
  have h := all.atSlot b
  rw [Eliminate.test,Eliminate.rowMap] at h
  exact pad (Eliminate.read h bs cj vp pv mem move listed) (by decide)

open Order.Compose.Joint.Ordinals (Inputs)

theorem fromHits (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (a : Ready Γ rules) (b : Ready Γ [registration]) (paid : Ready Γ [coordinateRule])
    (extra : Ready Γ [Eliminate.registration])
    (o : Pf Γ (ordinalFormula η) 512) (ck : Pf Γ (checkAt t η) 512)
    (K : Inputs Γ) (len : Pf Γ (checkAt S σ) 512) (ol : Pf Γ (ordinalFormula σ) 512)
    (listed : Pf Γ (tr q w.carrier w.order (three F S Y) (functional 0)) (2^247))
    (sub : Pf Γ (contains w q Y X) (2^247))
    (hits : Hits Γ w q η Y B F σ)
    (qp : Pf Γ (edge w q p) (2^249)) (done : Finish Γ w p t η B X) :
    Pf Γ .bot (2^250+1400) :=
  fromResponses C vq a b paid o ck K len ol listed sub
    (respond C vq o paid (Least.uniquePick C vq K len ol listed) len ol extra hits) qp done

end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
