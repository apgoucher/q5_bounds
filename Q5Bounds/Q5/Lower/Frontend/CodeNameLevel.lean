import Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
import Q5Bounds.Q5.Lower.Frontend.CodeComposeLevel

/-! # The first stage supplies a level computation at the final ordinal -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.NameLevel
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.DoughertyJech.Embeddings.Relations (certificateFormula)
open Q5Bounds.Frontend.SetProof.Order.Compose
open Force (Pf K get ap pad)
open private Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.pf Given.size
  Given.left Given.right Given.split space
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Prepared.Bearing.anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
variable {n d : Nat} {Γ : List (HF.Formula n)} {κ t : Fin n}

private theorem size (t : Fin n) : depth (ex (level t.succ 0)) ≤ 430 := by
  rw [depth_ex]
  have a := levelDepth t.succ 0
  omega

private def Extract (p : HF.Formula n) (t : Fin n) (d : Nat) :=
  ∀ {Δ : List (HF.Formula n)}, Given Δ p 0 → Pf Δ (ex (level t.succ 0)) d

private theorem openOne {p : HF.Formula (n+1)} (a : Extract p t.succ d) :
    Extract (ex p) t (d+48) := by
  intro Δ h
  have r := Given.size h
  rw [depth_ex] at r
  have i : Given (p :: Δ.map (rename Fin.succ)) p 0 :=
    Given.mk (get List.mem_cons_self) ((Nat.le_add_right _ 3).trans r)
  refine pad ((Given.pf h).exE (q:=ex (level t.succ 0)) (e:=d) ?_
    (space (Given.size h)) (Order.room (size t))) (by omega)
  rw [Line.rename_ex,renLevel]
  exact a i

private def body : HF.Formula 7 :=
  andF (ordinalFormula 4) <| andF (level 5 1) <|
    andF (level 4 0) <| andF (rename (three 1 0 3) certificateFormula) <|
    andF (entry 3 6 2) <| andF (.mem 5 2) (.all (.imp (.mem 0 7) (entry 4 0 0)))

private def block := ex (ex (ex (ex (ex body))))

private theorem inner : Extract body 5 60 := by
  intro Δ a
  have p := Given.pf (Given.left (Given.right a))
  refine Deriv.exI 1 ?_ (Order.fits (size _))
  rw [renLevel]
  exact p

open private Link.part from Q5Bounds.Q5.Lower.Frontend.CodeLinkData

private theorem stageSize : depth GraphKit.stage ≤ 710 := by
  have h : depth GraphKit.Orders.both ≤ 580 :=
    (Link.part Source.Forcing.Realize.Critical.stageDepth).1
  exact (Link.part h).1.trans (by decide)

private theorem blockSize : depth block ≤ 710 := by
  have h : depth (.all stageCase) ≤ 710 := (Link.part (Link.part stageSize).2).2
  change depth (.all (.imp (ordinalFormula 0) (.imp (.mem 1 0) block))) ≤ 710 at h
  rw [depth,depth,depth] at h
  omega

set_option maxHeartbeats 400000 in
private theorem takeLevel : Pf [block] (ex (level (Fin.succ (0 : Fin 2)) 0)) 300 := by
  have h : Extract block 0 300 := openOne (n:=2) (t:=0) (openOne (n:=3) (t:=1) (openOne (n:=4) (t:=2) (openOne (n:=5) (t:=3) (openOne (n:=6) (t:=4) inner))))
  exact h (Given.mk (get List.mem_cons_self) blockSize)

/-- The first ordinal above the stage in the argument can be any larger ordinal. -/
theorem ofStage (h : Pf Γ (rename (fun _ => κ) GraphKit.stage) d)
    (o : Pf Γ (ordinalFormula t) d) (i : Pf Γ (.mem κ t) d) :
    Hit Γ (ex (level t.succ 0)) (d+352) := by
  have r : depth GraphKit.stage ≤ 710 := stageSize
  have g := Given.mk h ((depth_rename ..).le.trans r)
  have j := Given.right (Given.split (Given.right (Given.split g)))
  have p := (Given.pf j).specialise t (by
    have s := Given.size j
    rw [depth_rename] at s
    exact (Nat.le_add_right _ 64).trans (space s))
  let f : Fin 2 → Fin n := Fin.cases t (fun _ => κ)
  have a : Pf Γ ((ordinalFormula t).imp ((HF.Formula.mem κ t).imp (rename f block))) (d+50) := p
  have c : Pf Γ (rename f block) (d+52) := pad (ap (ap a o) i) (by omega)
  have e := takeLevel.supply (Δ:=Γ) (f:=f) (e:=d+52) le_rfl (by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact c)
  rw [Line.rename_ex,renLevel] at e
  exact ⟨e,size t⟩

open Prepared.Bearing (anchor)

/-- Use the stage at κ, the five links and ordinality at b of the very same graph. -/
theorem ofAnchor {a : Fin 8 → Fin n} (h : Pf Γ (rename a anchor) 0) :
    Hit Γ (ex (level (a 6).succ 0)) 1024 := by
  have i := Given.mk h ((depth_rename a anchor).le.trans
    (Prepared.Bearing.anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have s := Given.left (Given.split u)
  have k := Given.left (Given.split s)
  rw [Premise.atIndex,Line.rename_comp] at k
  have st : Pf Γ (rename (fun _ => a 1) GraphKit.stage) 672 :=
    pad (Given.pf (Given.left (Given.split k))) (by decide)
  have t := Given.right (Given.split s)
  have v := Given.right (Given.split t)
  have w := Given.right (Given.split v)
  have y := Given.right (Given.split w)
  have b := Given.right (Given.split y)
  rw [Premise.atIndex,Line.rename_comp] at b
  have ord : Pf Γ (ordinalFormula (a 6)) 216 :=
    Given.pf (Given.left (Given.split (Given.left (Given.split b))))
  have c := Given.left (Given.split (Given.right (Given.split u)))
  have c₂ := Given.right (Given.split c)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  have tr {x y : Fin 8} {i j : Nat} (q : Pf Γ (.mem (a y) (a 6)) i)
      (l : Given Γ (rename a (.mem x y)) j) := trans ord q (Given.pf l)
  have v₅ : Pf Γ (.mem (a 5) (a 6)) 168 := Given.pf (Given.right (Given.split c₄))
  have v₄ := tr (y:=5) v₅ (Given.left (Given.split c₄))
  have v₃ := tr v₄ (Given.left (Given.split c₃))
  have v₂ := tr v₃ (Given.left (Given.split c₂))
  have v₁ := tr v₂ (Given.left (Given.split c))
  exact ofStage st (pad ord (by decide)) (pad v₁ (by decide))

theorem inGraph (Ω : List (HF.Formula 1)) :
    Hit (Prepared.Bearing.withGraph Ω) (ex (level (Fin.succ (6 : Fin 9)) 0)) 1024 :=
  ofAnchor (a:=Fin.castSucc) (get List.mem_cons_self)

end Q5Bounds.Frontend.SetProof.Decide.NameLevel
end
