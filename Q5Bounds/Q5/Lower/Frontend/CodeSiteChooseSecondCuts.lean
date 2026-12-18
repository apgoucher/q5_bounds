import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeet

/-! # The lower left and lower right restrictions form a graph edge -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (dep_con coordinateF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GroundRules (Ready)
open private Five.registeredClosed from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFour
variable {X h u q : Fin n}

open PinBuild
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.second Five.eqs Five.carrierImages
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {l z : Fin n}

private theorem restrictedAt {j : Fin 8 → Fin n} (r : Five.Arrows Γ j)
    (eqs : Measure.Pinned.Equality Γ)
    (src : Pf Γ (Pin.carrier B (j 2)) 48) (dst : Pf Γ (Pin.carrier D (j 5)) 48)
    (hp : Pf Γ (.mem p B) 0) (linked : Pf Γ (entry (j 0) l z) 0)
    (left : Pf Γ (cutF l (j 2) p) 0) (right : Pf Γ (cutF z (j 5) y) 0) :
    Pf Γ (entry (j 0) p y) (2^105+48) := by
  have H := Five.Arrows.gr r
  have im := H.maps eqs Measure.Pinned.carrierDef (h:=1024) (by decide)
    (u:=j 2) (v:=j 5) (z:=B) (j:=D)
    (pad (Five.Arrows.second r) (by decide)) (pad src (by decide)) (pad dst (by decide))
  have self : Force.extend id Γ Γ := fun p h => by rw [renameId]; exact h
  have has := Five.carrierImages (u:=B) (v:=D) (e:=j 0)
    (Five.Arrows.down r) im self p (pad hp (by decide))
  exact Five.commutePoint (e:=j 0) (t:=j 2) (u:=j 5) (p:=l) (y:=z)
    (a:=p) (b:=y) H eqs (Five.Arrows.second r) has linked left right

attribute [local irreducible] anchor matrix Pin.carrier cutF
private theorem restrictedImage (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (hp : Pf Γ (.mem p (f 8)) 0) (linked : Pf Γ (entry (f 10) l z) 0)
    (left : Pf Γ (cutF l (f 12) p) 0) (right : Pf Γ (cutF z (f 15) y) 0) :
    Pf Γ (entry (f 10) p y) (2^105+48) := by
  have r := Five.arrows (j:=graphMap f) (graphFacts ext).2
  exact restrictedAt (j:=graphMap f) (B:=f 8) (D:=f 2) (p:=p) (l:=l) (z:=z) (y:=y)
    r (Five.eqs ext) (tables ext).u.carrier (tables ext).v.carrier hp linked left right

theorem withMiddleCut (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (lv : Pf Γ (.mem l (f 4)) 0) (zv : Pf Γ (.mem z (f 0)) 0)
    (lz : Pf Γ (entry (f 10) l z) 0) (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ p y, Pf Δ (.mem p (j (f 8))) 0 → Pf Δ (.mem y (j (f 2))) 0 →
      Pf Δ (entry (j (f 10)) p y) 0 →
      Pf Δ (cutF (j l) (j (f 12)) p) 0 → Pf Δ (cutF (j z) (j (f 15)) y) 0 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^223) := by
  have k := (groundAt Ω).map ext
  have data := threeCuts k (graphFacts ext).1 (tables ext)
  have self : Force.extend id Γ Γ := fun p h => by rw [renameId]; exact h
  have cuts := Pin.four (a:=graphMap f) k (graphFacts ext).1
  apply pad (d:=2^100+2311+(2^100+2311+(2^105+48+d))+2^221+2^221) _ (by omega)
  refine withCutAt (s:=f 12) (cuts.2.1 self l) sz ?_
  intro m Δ j v p left
  have smaller : depth (rename j Q) ≤ 430 := by rw [depth_rename]; exact sz
  refine withCutAt (s:=j (f 15)) (cuts.2.2.2 v (j z)) smaller ?_
  intro m' Δ' j' v' y right
  have w := Force.comp v v'
  have a := carry v' left
  rw [renCut] at a
  have b := (data.1.map w).point (carry w lv) a
  have c := (data.2.2.map w).point (carry w zv) right
  let P := HF.Formula.mem (j' p) (j' (j (f 8)))
  let Y := HF.Formula.mem y (j' (j (f 2)))
  let E := entry (j' (j (f 10))) (j' p) y
  have i := Joint.push Δ' P
  have q : Pf (P :: Δ') P 0 := get List.mem_cons_self
  have r := restrictedImage (l:=j' (j l)) (z:=j' (j z)) (p:=j' p) (y:=y)
    (Force.comp ext (Force.comp w i)) q (extra P (carry w lz)) (extra P a) (extra P right)
  have ix := Force.comp i (Force.comp (Joint.push _ Y) (Joint.push _ E))
  have out := use (Force.comp w ix) (j' p) y (extra E (extra Y q))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    (extra E (extra Y (extra P a))) (extra E (extra Y (extra P right)))
  rw [Line.rename_comp]
  exact ((out.inlineProof (extra Y r)).inlineProof (extra P c)).inlineProof b

open private Five.inRank Five.fixedLow from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
open GraphKit.Orders (regularF)
variable {s r : Fin n}

theorem projectEarlier (k : Ground Γ)
    (reg : Pf Γ (regularF η) 512) (low : Pf Γ (.mem s η) 566)
    (st : Pf Γ (.mem η τ) 0) (co : Pf Γ (coordinateF τ) 0)
    (src : Pf Γ (Pin.carrier B s) 48) (p0 : Pf Γ (.mem p B) 0)
    (u : Pf Γ (stepF g τ t p) 0) (v : Pf Γ (cutF t η r) 0) :
    Pf Γ (stepF g η r p) (2^158) := by
  let P := cutF p η p
  have lev := levelExists (unpack u).left.pf st
  have rank := Order.Compose.mono k (ordinal reg) lev low (Five.inRank src p0)
  have fixed := Five.fixedLow k (ordinal reg) rank
  have a := orderedStep (g:=g) (t:=η) (s:=τ) (x:=t) (y:=p) (a:=r) (b:=p)
    (k.push P) (extra P reg) (pad (extra P (regularAt co)) (by decide))
    (extra P st) (extra P u) ((rawOfMember src p0).under P)
    ⟨pad (extra P v) (by decide),Order.Compose.small (dep_cut ..)⟩
    ⟨get List.mem_cons_self,Order.Compose.small (dep_cut ..)⟩
  exact pad (a.inlineProof fixed) (by decide)
end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

