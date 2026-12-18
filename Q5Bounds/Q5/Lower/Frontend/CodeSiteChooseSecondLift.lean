import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondCuts
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerTest
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSecondMatch
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetFixed

/-! # Run the lower trigger in the actual projected test and lift back to the later coordinate -/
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
open private Five.atHistory from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseUp
open private Five.gaps from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open GraphKit.Orders (dep_step)
variable {r l z : Fin n}

attribute [local irreducible] anchor matrix Pin.carrier cutF

private theorem Second.lift (Z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (lt : Pf Γ (.mem τ (f 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (later : Pf Γ (.mem (f 15) τ) 0)
    (hy : Pf Γ (.mem y (f 2)) 0) (main : Pf Γ (stepF g τ t u) 0)
    (cut : Pf Γ (cutF t (f 15) r) 0)
    (low : Pf Γ (stepF g (f 15) r y) (2^233)) :
    Pf Γ (stepF g τ t y) (2^234) := by
  let H := Order.history g τ
  let T := stepF g τ t t
  let Y := stepF g (f 15) y y
  let L := stepF g (f 15) r y
  have hist := historyCut (pad Z.chain.top.regular (by decide)) lt
    (pad Z.chain.top.history (by decide))
  have hi := stepSelf main
  have base := ap (readCarrier (tables scope).v.carrier y).1 hy
  let B := GraphKit.Orders.relationF (f 15) y y
  have j₀ := Joint.push Γ B
  have yy := Five.atHistory (Force.comp scope j₀)
    (pad (extra B Z.chain.middle.regular) (by decide))
    (pad (extra B Z.chain.middle.history) (by decide)) (x:=y) (y:=y) (get List.mem_cons_self)
  have j := Force.comp (Joint.push Γ H) (Force.comp (Joint.push _ T)
    (Force.comp (Joint.push _ Y) (Joint.push _ L)))
  have A := laws.map j
  have R := (Z.map j).chain.middle.frame.reg
  have out := Joint.stepUp (x:=t) (y:=y) (c:=r) (g:=g) A.ground
    (A.reverse (pad (ordOfReg R) (by decide))) R
    (extra L (extra Y (extra T (extra H (regularAt co))))) (carry j later)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    ⟨pad (extra L (extra Y (extra T (extra H cut)))) (by decide),Order.Compose.small (dep_cut ..)⟩
    (get List.mem_cons_self)
  have v := out.inlineProof (extra Y (extra T (extra H low)))
  have w := v.inlineProof (extra T (extra H (yy.inlineProof base)))
  exact pad ((w.inlineProof (extra H hi)).inlineProof hist) (by decide)

private theorem Second.projectedTrigger (Z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (co : Pf Γ (coordinateF τ) 0) (later : Pf Γ (.mem (f 15) τ) 0)
    (hp : Pf Γ (.mem p (f 8)) 0) (hy : Pf Γ (.mem y (f 2)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (base : Pf Γ (cutF y (f 13) a) 0)
    (main : Pf Γ (stepF g τ t u) 0) (sel : Pf Γ (stepF g τ t p) 0)
    (low : Pf Γ (stepF g τ t a) 0) (cut : Pf Γ (cutF t (f 15) r) 0) :
    Pf Γ (stepF g (f 15) r y) (2^233) := by
  have k := laws.ground
  have C := tables scope
  have c := (threeCuts k (graphFacts scope).1 C).2.1
  have o := projectStep k c.big later co C.v.carrier Z.valid main cut
  have lt := (Five.gaps (j:=graphMap f) (graphFacts scope).1).1
  have ls := Order.Compose.trans (ordOfReg Z.chain.middle.frame.reg) Z.chain.first lt
  have s := projectEarlier k c.big (pad ls (by decide)) later co C.u.carrier hp sel cut
  let W := HF.Formula.mem a (f 6)
  have v := projectEarlier (p:=a) (k.push W) (extra W c.big) (extra W c.lt)
    (extra W later) (extra W co) (extra W C.middle.carrier)
    (get List.mem_cons_self) (extra W low) (extra W cut)
  let O := stepF g (f 15) r u
  let S := stepF g (f 15) r p
  let A := stepF g (f 15) r a
  have j := Force.comp (Joint.push Γ O)
    (Force.comp (Joint.push _ S) (Joint.push _ A))
  have w := (Z.map j).toFirst.triggerStep (Force.comp scope j) (laws.map j)
    (t:=r) (p:=p) (y:=y) (r:=a) (get (.tail _ (.tail _ List.mem_cons_self)))
    (carry j hp) (carry j hy) (carry j edge) (get (.tail _ List.mem_cons_self))
    (extra A (extra S (extra O base))) (get List.mem_cons_self)
  have b := w.inlineProof (extra S (extra O (v.inlineProof (c.point hy base))))
  exact pad ((b.inlineProof (extra O s)).inlineProof o) (by decide)

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

/-- Project into the first mixed stage, apply its trigger, then lift back.
The earlier head and both selections must refer to this very same test. -/
private theorem Second.recover (Z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ)
    (lt : Pf Γ (.mem τ (f 16)) 0) (co : Pf Γ (coordinateF τ) 0)
    (later : Pf Γ (.mem (f 15) τ) 0)
    (hp : Pf Γ (.mem p (f 8)) 0) (hy : Pf Γ (.mem y (f 2)) 0)
    (edge : Pf Γ (entry (f 10) p y) 0) (main : Pf Γ (stepF g τ t u) 0)
    (sel : Pf Γ (stepF g τ t p) 0) :
    Pf Γ (stepF g τ t y) (2^235) := by
  have self : Force.extend id Γ Γ := fun p h => by rw [renameId]; exact h
  have c := (Pin.four (a:=graphMap f) laws.ground (graphFacts scope).1).2.2.2 self t
  apply pad (d:=2^234+2^222+2^221) _ (by decide)
  refine withCutAt (s:=f 15) c (Order.Compose.small (dep_step ..)) ?_
  intro m Δ j v r cut
  have coord := carry v co
  rw [renCoord] at coord
  rw [renameStep]
  refine withFixedHead (Force.comp scope v) (carry v hp) (carry v edge)
    coord (stepCarry v sel) (Order.Compose.small (dep_step ..)) ?_
  intro m' Δ' j' v' a base low
  have w := Force.comp v v'
  have cm := carry v' cut
  have x := carry w co
  rw [renCut] at cm
  rw [renCoord] at x
  have out := (Z.map w).projectedTrigger (Force.comp scope w) (laws.map w)
    x (carry w later) (carry w hp) (carry w hy) (carry w edge) base
    (stepCarry w main) (stepCarry w sel) low cm
  rw [renameStep]
  exact (Z.map w).lift (Force.comp scope w) (laws.map w) (carry w lt) x (carry w later)
    (carry w hy) (stepCarry w main) cm out

theorem lastTest (Ω : List (HF.Formula 1)) :
    LastTest Ω := by
  intro n Γ f scope laws g X U V h u q Z τ t lt co hit y y' l z win
  apply pad (d:=2^124+(2^120+86+(2^235+2^232))+2^223) _ (by decide)
  refine withMiddleCut scope win.source win.image win.linked (Order.Compose.small (depthTest ..)) ?_
  intro m Δ j v p a hp ha pa left right
  rw [renTest]
  let M := stepF (j g) (j τ) (j t) (j u)
  let S := stepF (j g) (j τ) (j t) p
  let W := stepF (j g) (j τ) (j t) a
  have main := Z.belowHead scope lt co hit win.later
  have c := carry v co
  rw [renCoord] at c
  have sel := belowCut (laws.map v).ground c (stepCarry v win.below) left
  have e := Force.comp (Joint.push Δ M) (Joint.push (M :: Δ) S)
  have k := Force.comp v e
  have step := (Z.map k).recover (Force.comp scope k) (laws.map k)
    (carry k lt) (extra S (extra M c)) (carry k win.later)
    (carry e hp) (carry e ha) (carry e pa)
    (t:=j t) (p:=p) (y:=a) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have w := Force.comp k (Joint.push _ W)
  have test := carry w hit
  rw [renTest] at test
  have out := (Z.map w).trigger (Force.comp scope w) (laws.map w)
    (carry w lt) (extra W (extra S (extra M c))) test (carry w win.source)
    (carry w win.image) (carry w win.linked) (stepCarry w win.below)
    (extra W (extra S (extra M right))) (get List.mem_cons_self)
  exact ((out.inlineProof step).inlineProof (extra M sel)).inlineProof (stepCarry v main)

theorem meetsSecond (Ω : List (HF.Formula 1)) :
    MeetsSecond Ω :=
  meetsSecondOfLastTest (lastTest Ω)
end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end

