import Q5Bounds.Q5.Lower.Frontend.CodeInitialHistoryHits

/-! # Legality of an allocated shorter table

At a checked predecessor use the already covered move and its legal
witness. Truncation supplies the prefix clause. The checked step then
transports to any name in the domain, by regularity. -/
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

namespace Completion
local notation "A₀" => (2^249+2^245)
open private Exclusion.cut from Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionSite

private theorem asMem {ρ : Fin 7 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order ρ (.mem 0 2)) 0) :
    Pf Γ (memAt w p (ρ 0) (ρ 2)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

theorem mapTrunc (trunc : Truncates Γ w q a T Y B F S) (k : Force.extend f Γ Δ) :
    Truncates Δ (w.map f) (f q) (f a) (f T) (f Y) (f B) (f F) (f S) :=
  fun l => trunc (comp k l)

private theorem descendPresent (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) (2^240))
    (h : Pf Γ (present w q j Y B F S) (2^248+2^247)) :
    Pf Γ (present w p j Y B F S) (2^249) := by
  let L := edge w p q
  have O : Force.Preorder (L :: Γ) w := C.O.map (Force.addContext Γ L)
  have g := descend (a:=ex resultF) O .arrow (presentDepth.trans (by decide))
    (Order.extra L vq) (Order.extra L vp) (get List.mem_cons_self) (Order.extra L h)
  exact pad (g.inlineProof pq) (by have := presentDepth; omega)

private theorem checked (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ci : Pf Γ (checkAt i a) 512) (cov : Covered Γ w q a Y B F S)
    (tab : Allocated Γ w i a q Y B F S T) (trunc : Truncates Γ w q a T Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) (2^239))
    (ba : Pf Γ (.mem b a) 24) (cj : Pf Γ (checkAt j b) 24) :
    Pf Γ (stepAt w p j T i Y B F S) (A₀+9000) := by
  let ρ : Fin 7 → Fin n := Fin.cases j (slots T i Y B F S)
  refine pad (regularEx (p:=p) (P:=ex facts) (σ:=ρ)
    (d:=A₀+7800) (e:=A₀+8900) C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f k v vv vP take
  have D := C.map k
  have vq₁ := carryValid k vq
  have vQ := chainJoin D.O vq₁ (carryValid k vp) vv vP (carryEdge k pq)
  have yes := cov k (f b) (f j) (carry k ba) (carryCheck k cj)
  have ok := descendPresent D vq₁ vv (pad vQ (by decide)) yes
  refine pad (openEx (a:=resultF) (e:=A₀+8600) D.O vv
    (presentDepth.trans (by decide)) ok ?_) (by decide)
  intro m₁ Ξ g l r x vr rv next
  rw [resultF,reindex,slotsMap] at next
  have kl := comp k l
  have vr₁ : Pf Ξ (Force.valid (w.map (g ∘ f)) r) 512 := pad vr (by decide)
  refine pad (openNext (e:=A₀+8100) (C.map kl) vr₁ next ?_) (by decide)
  intro m₂ Θ u h z s vz zr legal sel
  have all := comp kl h
  have back := comp l h
  have E := C.map all
  have vv₂ := carryValid back vv
  have vr₂ := carryValid h vr₁
  have vq₂ := carryValid all vq
  have zv := chainJoin E.O vv₂ vr₂ vz zr (carryEdge h rv)
  have zq := chainJoin E.O vq₂ vv₂ vz zv (carryEdge back vQ)
  have lt := carry all ba
  have ck := carryCheck all cj
  have common := trunc all _ _ z s lt ck vz (pad zq (by decide)) (pad legal (by decide))
  have hist := Coordinates.history E vz legal
  have move := choose E.A E.O vz legal (pad sel (by decide))
  have entry := (tab.map all).toLink E vz vq₂ (pad zq (by decide)) (carryCheck all ci)
    (pad lt (by decide)) (pad ck (by decide)) move
  have row := record E vz ((u ∘ g ∘ f) i) (pad hist (by decide)) common
    (pad entry (by decide)) sel
  let L := edge (w.map (u ∘ g ∘ f)) z (u (g v))
  have ext := Force.addContext Θ L
  have z₁ := carryValid ext vz
  have low : Pf Θ L (2^241) := pad zv (by decide)
  refine pad (Exclusion.cut low ((Atoms.EqLogic.edgeDepth ..).le.trans (by decide))
    (take (comp back ext) z z₁ (get List.mem_cons_self) ?_)) (by decide)
  unfold ρ
  rw [indices]
  exact Order.extra L row

private theorem atMember (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ci : Pf Γ (checkAt i a) 512) (cov : Covered Γ w q a Y B F S)
    (tab : Allocated Γ w i a q Y B F S T) (trunc : Truncates Γ w q a T Y B F S)
    (vp : Pf Γ (Force.valid w p) 512) (pq : Pf Γ (edge w p q) 0)
    (mem : Pf Γ (memAt w p y i) 0) :
    Pf Γ (stepAt w p y T i Y B F S) (A₀+10000) := by
  let ρ : Fin 7 → Fin n := Fin.cases y (slots T i Y B F S)
  refine pad (regularEx (p:=p) (P:=ex facts) (σ:=ρ)
    (d:=A₀+9200) (e:=A₀+9800) C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f k v vv vP take
  have D := C.map k
  have ry := lower D.A (carryValid k vp) vv vP (carryMem k mem)
  refine pad (Normal.readMember (e:=A₀+9300) D.E D.O vv (carryCheck k ci) ry ?_) (by decide)
  intro m₁ Θ g l r b j vr rv ba cj same
  have kl := comp k l
  have E := C.map kl
  have vq₁ := carryValid kl vq
  have vp₁ := carryValid kl vp
  have vv₁ := carryValid l vv
  have rp := chainJoin E.O vp₁ vv₁ vr rv (carryEdge l vP)
  have rq := chainJoin E.O vq₁ vp₁ vr rp (carryEdge kl pq)
  have answer := checked E vq₁ (carryCheck kl ci) (cov.map kl)
    (tab.map kl) (mapTrunc trunc kl) vr (pad rq (by decide)) ba cj
  let L := stepAt (w.map (g ∘ f)) r j (g (f T)) (g (f i)) (g (f Y))
    (g (f B)) (g (f F)) (g (f S))
  have ext := Force.addContext Θ L
  have u := transfer (w:=w.map (g ∘ f)) (T:=g (f T)) (i:=g (f i))
    (Y:=g (f Y)) (B:=g (f B)) (F:=g (f F)) (S:=g (f S))
    (E.map ext) (Order.extra L vr) (Order.extra L same) (get List.mem_cons_self)
  have d : depth L ≤ 600 :=
    (Source.Forcing.Realize.Critical.forceDepth step r (g (f w.carrier)) (g (f w.order))
      (Fin.cases j (slots (g (f T)) (g (f i)) (g (f Y)) (g (f B)) (g (f F)) (g (f S))))).trans
        (by decide +kernel)
  refine pad (Exclusion.cut answer d (take (comp l ext) r
    (Order.extra L vr) (pad (Order.extra L rv) (by decide)) ?_)) (by decide)
  unfold ρ
  rw [indices]
  exact pad u (by decide)

theorem legalTable (C : Short.Rules Γ w) (vq : Pf Γ (Force.valid w q) 512)
    (ci : Pf Γ (checkAt i a) 512) (cov : Covered Γ w q a Y B F S)
    (tab : Allocated Γ w i a q Y B F S T) (trunc : Truncates Γ w q a T Y B F S)
    (hist : Pf Γ (History w q i Y T) (2^248+2^247+10214)) :
    Pf Γ (legalAt w q T i Y B F S) (A₀+12000) := by
  rw [legalAt,shape]
  refine pad (forceBoth (P:=rename (three (0:Fin 6) 1 2) seq) (S:=more)
    (d:=2^249) (e:=A₀+10000+10+4) C.A C.O vq (.inl .arrow) (.every .arrow)
    (by decide +kernel) ?_ ?_) (by decide)
  · rw [reindex,SetArithmetic.three_map]
    exact pad hist (by decide)
  refine introEvery (φ:=.imp (.mem 0 2) step) (by decide +kernel) ?_
  intro m Δ f k y
  let ρ : Fin 7 → Fin m := Fin.cases y (f ∘ slots T i Y B F S)
  refine introAt (σ:=ρ) (a:=.mem 0 2) (b:=step) _ (by decide +kernel) ?_
  intro m₁ Θ g l p vp pq mem
  have kl := comp k l
  have seen := asMem (w:=w.map (g ∘ f)) (p:=p) (ρ:=g ∘ ρ) mem
  unfold ρ
  rw [slotsMap,indices]
  have ck := carryCheck kl ci
  exact atMember (y:=g y) (C.map kl) (carryValid kl vq) ck (cov.map kl)
    (tab.map kl) (mapTrunc trunc kl) (pad vp (by decide)) pq seen

end Completion
end Coverage
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
