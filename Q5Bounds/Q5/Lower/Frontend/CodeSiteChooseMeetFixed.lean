import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMeetCut

/-! The earlier cutoff of a common selector is fixed by the graph.
It is simultaneously the cutoff of the image and a set of rows
below which the current test still lies. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open GraphKit.Orders (regularF cutF inLevelF dep_in dep_cut)
variable {M V H B D η e w τ i p y a : Fin n}
open GraphKit.Orders (relationF stepF dep_relation dep_step dep_triple)
open Decide PinBuild
open GroundRules (Rule Ready)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {s t X Y U v k g : Fin n} {Q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open GraphKit.Orders (dep_fire dep_con coordinateF)
open Greatest.Permutation (Row openRow)
variable {δ r z τ' i' x' b' j k' l h : Fin n}
variable {R S y' p' u : Fin n}
open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry)
open private Five.arrows Five.Arrows Five.Arrows.gr Five.Arrows.down
  Five.Arrows.first Five.Arrows.second Five.eqs Five.carrierImages
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
open private Five.Arrows.fixed Five.fixes
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
open private Five.moveCut from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCut

private theorem stable (E : Pf Γ (Five.fixes e H) 512)
    (m : Pf Γ (.mem a H) (2^100+64)) : Pf Γ (entry e a a) (2^100+65) := by
  have z : Hit Γ (Five.fixes e H) 512 := ⟨E,of_decide_eq_true rfl⟩
  have b : Hit Γ ((HF.Formula.mem a H).imp (entry e a a)) 514 := z.atSlot a
  exact (b.ap m).pf

private theorem cutOfFixed (E : Registry Γ e) (stage : Pf Γ (entry e s η) 512)
    (ea : Pf Γ (entry e a a) (2^100+65)) (lz : Pf Γ (entry e l z) 0)
    (cut : Pf Γ (cutF l s a) 0) : Pf Γ (cutF z η a) (2^101) := by
  let A := entry e a a
  have j := Joint.push Γ A
  have p := Five.moveCut (e:=e) (t:=s) (u:=η) (p:=l) (y:=z) (a:=a) (c:=a)
    (E.map j) (extra A stage) (extra A lz) (get List.mem_cons_self) (extra A cut)
  exact pad (p.inlineProof ea) (by decide)

private theorem headAt {idx : Fin 8 → Fin n}
    (k : Ground Γ) (reg : Pf Γ (regularF (idx 1)) 512)
    (lev : Pf Γ (level (idx 1) (idx 7)) 512)
    (T : Pf Γ (Pin.carrier B (idx 2)) 48)
    (r : Five.Arrows Γ idx) (lv : Pf Γ (.mem l B) 0) (lz : Pf Γ (entry (idx 0) l z) 0)
    (cut : Pf Γ (cutF l (idx 1) a) 0) : Pf Γ (cutF z (idx 3) a) (2^101) := by
  have mem := inFirst k reg lev T lv cut
  have eq := stable (Five.Arrows.fixed r) mem
  exact cutOfFixed (Five.Arrows.gr r) (Five.Arrows.first r) eq lz cut

attribute [local irreducible] anchor matrix regularF level Pin.carrier cutF
theorem fixedHead (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (lv : Pf Γ (.mem l (f 8)) 0) (lz : Pf Γ (entry (f 10) l z) 0)
    (cut : Pf Γ (cutF l (f 11) a) 0) :
    Pf Γ (cutF z (f 13) a) (2^101) := by
  have r := Five.arrows (j:=graphMap f) (graphFacts ext).2
  have h := PinBuild.firstData (j:=graphMap f) (graphFacts ext).1
  exact headAt (idx:=graphMap f) (B:=f 8) (l:=l) (z:=z) (a:=a)
    ((groundAt Ω).map ext) h.1 h.2 (tables ext).u.carrier r lv lz cut

theorem withFixedHead (ext : Force.extend f (context (setupTheory Ω)) Γ)
    (lv : Pf Γ (.mem l (f 8)) 0) (lz : Pf Γ (entry (f 10) l z) 0)
    (co : Pf Γ (coordinateF τ) 0) (sel : Pf Γ (stepF g τ t l) 0)
    (sz : depth Q ≤ 430)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ a, Pf Δ (cutF (j z) (j (f 13)) a) 0 → Pf Δ (stepF (j g) (j τ) (j t) a) 0 →
      Pf Δ (rename j Q) d) : Pf Γ Q (d+2^222) := by
  have k := (groundAt Ω).map ext
  have extId : Force.extend id Γ Γ := fun p h => by rw [renameId]; exact h
  have c := (Pin.four (a:=graphMap f) k (graphFacts ext).1).1 extId l
  apply pad (d:=2^101+(2^120+86+d)+2^221) _ (by omega)
  refine withCutAt (s:=f 11) c sz ?_
  intro m Δ j v a cut
  have low := fixedHead (Force.comp ext v) (carry v lv) (carry v lz) cut
  have r := carry v co
  rw [renCoord] at r
  have t₀ := belowCut (k.map v) r (stepCarry v sel) cut
  let P := cutF (j z) (j (f 13)) a
  let A := stepF (j g) (j τ) (j t) a
  have j' := Force.comp (Joint.push Δ P) (Joint.push (P :: Δ) A)
  have u := use (Force.comp v j') a (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (u.inlineProof (extra P t₀)).inlineProof low

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
