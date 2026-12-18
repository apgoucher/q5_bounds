import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryEliminate

/-! # Excluding all earlier moves at the chosen coordinate -/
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

namespace Eliminate
open private Least.available from Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryFunctional
open private Coordinates.reindexLink from Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryAgreement

private theorem asMember {ρ : Fin 8 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order ρ (.mem 0 1)) 0) :
    Pf Γ (memAt w p (ρ 0) (ρ 1)) 0 := h

private theorem asBot {ρ : Fin 8 → Fin n} {C D : Fin n}
    (h : Pf Γ .bot d) : Pf Γ (tr p C D ρ .bot) d := h

private theorem memberTerm {k : Nat} {ρ : Fin k → Fin n} {u v : Fin k}
    (h : Pf Γ (memAt w p (ρ u) (ρ v)) d) :
    Pf Γ (tr p w.carrier w.order ρ (.mem u v)) d := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private def listedRow : HF.Formula 9 := andF (entry 6 3 0) (entry 7 1 0)

private theorem readAvailable {ρ : Fin 8 → Fin n}
    (C : Short.Rules Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (h : Pf Γ (tr p w.carrier w.order ρ Least.available) 0)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ r x, Pf Δ (Force.valid (w.map f) r) 512 → Pf Δ (edge (w.map f) r (f p)) (2^240) →
        Pf Δ (memAt (w.map f) r x (f (ρ 4))) (2^245) →
        Pf Δ (Link (w.map f) r (f (ρ 5)) (f (ρ 2)) x) (2^240) →
        Pf Δ (Link (w.map f) r (f (ρ 6)) (f (ρ 0)) x) 0 → Pf Δ .bot (2^248+300)) :
    Pf Γ .bot (2^248+400) := by
  refine pad (openEx (a:=andF (.mem 0 5) listedRow) (e:=2^248+370) C.O vp
    (by decide +kernel) h ?_) (by decide)
  intro m Δ f k u x vu up hu
  have D := C.map k
  have v := pad vu (by decide : 0 ≤ 512)
  refine pad (Normal.takeMember (b:=listedRow) (e:=2^248+340) D.A D.O v
    (by decide +kernel) hu ?_) (by decide)
  intro m₁ Ξ g l z vz zu mem both
  have kl := comp k l
  have vz₁ := pad vz (by decide : 0 ≤ 512)
  refine pad (openBoth (a:=entry (6:Fin 9) 3 0) (b:=entry 7 1 0) (e:=2^248+300)
    (C.O.map kl) vz₁ .arrow (by decide +kernel) both ?_) (by decide)
  intro m₂ Θ α a r vr rz move listed
  have all := comp kl a
  have back := comp l a
  have E := C.map all
  have vr₁ := pad vr (by decide : 0 ≤ 512)
  have vu₁ := carryValid back v
  have vz₂ := carryValid a vz₁
  have mem' := carryMem a mem
  have now := lower E.A vz₂ vr₁ rz mem'
  have ru := chainJoin E.O vu₁ vz₂ vr₁ rz (carryEdge a zu)
  have rp := chainJoin E.O (carryValid all vp) vu₁ vr₁ ru (carryEdge back up)
  rw [Short.rawLinkSlots] at move listed
  exact body all r (α (g x)) vr₁ (pad rp (by decide)) (pad now (by decide)) move listed

private theorem rejectEarlier (C : Short.Rules Γ w)
    (o : Pf Γ (ordinalFormula σ) 512) (bs : Pf Γ (.mem b σ) 0)
    (ih : Pf Γ (prior w v σ s Y B F b) 0)
    (vv : Pf Γ (Force.valid w v) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rv : Pf Γ (edge w r v) (2^241)) (cj : Pf Γ (checkAt j b) 0)
    (mem : Pf Γ (memAt w r z j) (2^245))
    (val : Pf Γ (memAt w r x Y) (2^245))
    (move : Pf Γ (Link w r B s x) (2^240)) (listed : Pf Γ (Link w r F z x) 0) :
    Pf Γ .bot (2^248+300) := by
  refine pad (Normal.readMember (e:=2^248+32) C.E C.O vr (pad cj (by decide)) mem ?_) (by decide)
  intro m Δ f k p c i vp pr cb ci same
  have D := C.map k
  have vr' := carryValid k vr
  have pv := chainJoin D.O (carryValid k vv) vr' vp pr (carryEdge k rv)
  have val' := lower D.A vr' vp pr (carryMem k val)
  have move' := Short.belowLink D.O vr' vp (pad pr (by decide)) (Short.carryLink k move)
  have listed' := Coordinates.reindexLink D vr' vp (pad pr (by decide))
    (pad (Short.carryLink k listed) (by decide)) same
  have old := carry k ih
  rw [priorMap] at old
  have z₁ := (Hit.mk old (small (priorSize ..))).atSlot c
  rw [rename,rowMap] at z₁
  have h := z₁.ap cb
  have o' := carry k o
  rw [Order.Compose.renOrd] at o'
  have cs := Order.Compose.trans o' (carry k bs) cb
  exact pad (read (e:=2^248) h (pad cs (by decide)) (pad ci (by decide)) vp
    (pad pv (by decide)) (pad val' (by decide)) (pad move' (by decide)) listed') (by decide)

private theorem unavailable {ρ : Fin 8 → Fin n}
    (C : Short.Rules Γ w) (o : Pf Γ (ordinalFormula σ) 512) (bs : Pf Γ (.mem b σ) 0)
    (ih : Pf Γ (prior w v σ (ρ 2) (ρ 4) (ρ 5) (ρ 6) b) 0)
    (vv : Pf Γ (Force.valid w v) 512) (vp : Pf Γ (Force.valid w p) 512)
    (pv : Pf Γ (edge w p v) (2^239)) (cj : Pf Γ (checkAt (ρ 1) b) 0)
    (mem : Pf Γ (memAt w p (ρ 0) (ρ 1)) (2^244+4))
    (h : Pf Γ (tr p w.carrier w.order ρ Least.available) 0) :
    Pf Γ .bot (2^248+400) := by
  refine readAvailable C vp h ?_
  intro m Δ f k r x vr rp val move listed
  have D := C.map k
  have vp' := carryValid k vp
  have vv' := carryValid k vv
  have rv := chainJoin D.O vv' vp' vr rp (carryEdge k pv)
  have now := lower D.A vp' vr rp (carryMem k mem)
  have o' := carry k o
  have old := carry k ih
  rw [Order.Compose.renOrd] at o'
  rw [priorMap] at old
  exact rejectEarlier D o' (carry k bs) old vv' vr (pad rv (by decide))
    (carryCheck k cj) (pad now (by decide)) val move listed

theorem first (C : Short.Rules Γ w)
    (o : Pf Γ (ordinalFormula σ) 512) (bs : Pf Γ (.mem b σ) 0)
    (ih : Pf Γ (prior w v σ s Y B F b) 0)
    (vv : Pf Γ (Force.valid w v) 512) (vr : Pf Γ (Force.valid w r) 512)
    (rv : Pf Γ (edge w r v) 0) (cj : Pf Γ (checkAt j b) 0) (x S : Fin n) :
    Pf Γ (tr r w.carrier w.order (Fin.cases j (slots s x Y B F S)) Least.noneBefore) (2^248+424) := by
  refine introEvery (φ:=.imp (.mem 0 1) (.imp Least.available .bot)) (by decide +kernel) ?_
  intro n₁ Γ₁ f k z
  let ρ : Fin 8 → Fin n₁ := Fin.cases z (f ∘ Fin.cases j (slots s x Y B F S))
  refine introAt (a:=.mem 0 1) (b:=.imp Least.available .bot) (σ:=ρ) _ (by decide +kernel) ?_
  intro n₂ Γ₂ g l q vq qr mem
  refine introAt (a:=Least.available) (b:=.bot) _ (by decide +kernel) ?_
  intro n₃ Γ₃ α t p vp pq h
  have all := comp (comp k l) t
  have D := C.map all
  have vr' := carryValid all vr
  have vv' := carryValid all vv
  have vq' : Pf Γ₃ (Force.valid (w.map (α ∘ g ∘ f)) (α q)) 512 := pad (carry t vq) (by decide)
  have vp' : Pf Γ₃ (Force.valid (w.map (α ∘ g ∘ f)) p) 512 := pad vp (by decide)
  have pr := chainJoin D.O vr' vq' vp' pq (carry t qr)
  have pv := chainJoin D.O vv' vr' vp' pr (carryEdge all rv)
  have o' := carry all o
  have old := carry all ih
  rw [Order.Compose.renOrd] at o'
  rw [priorMap] at old
  have seen := asMember (w:=w.map (g ∘ f)) (ρ:=g ∘ ρ) (p:=q) mem
  have seen' := carryMem t seen
  have now := lower D.A vq' vp' pq seen'
  have ck := carryCheck all cj
  exact asBot (unavailable (ρ:=α ∘ g ∘ ρ) D o' (carry all bs) old vv' vp'
    (pad pv (by decide)) ck now h)

end Eliminate
end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
