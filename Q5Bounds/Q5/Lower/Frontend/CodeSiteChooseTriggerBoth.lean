import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerEntry
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerTest

/-! # Certifying the two coupled universal trigger laws -/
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
open Atoms.Equation (Unions)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in regularF dep_step dep_con)
open PinBuild
variable {s r j u h X q z Y W : Fin n}
open private Five.inRank Five.fixedLow Five.gaps from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
open private Five.currentPair from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMono

open Q5Bounds.Choice.SetForcing.Term (consistentF)
open GraphKit.Orders (limitStage)

open private atTrigger from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseTriggerEntry
open private Five.arrows Five.Arrows Five.Arrows.second
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
open private Prepared.Bearing.matrixDepth
  from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private Given Given.mk Given.split Given.left Given.right Given.pf
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private Order.recordFits from Q5Bounds.Q5.Lower.Frontend.CodeOrderCompose

private theorem payloadSize : depth Saved.triggerF ≤ 430 := by
  have h := Saved.lawsDepth
  simp only [Saved.laws,depth_and] at h
  omega

attribute [local irreducible] entry regularF stepF cutF Pin.carrier Pin.relation
private theorem quantify (σ : Fin 10 → Fin n)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {j : Fin n → Fin m}, Force.extend j Γ Δ →
      ∀ p t y b, Pf Δ (.mem p (j (σ 1))) 0 → Pf Δ (entry (j (σ 5)) t (j (σ 7))) 0 →
      Pf Δ (entry (j (σ 5)) t p) 0 → Pf Δ (entry (j (σ 6)) p y) 0 →
      Pf Δ (cutF y (j (σ 9)) b) 0 → Pf Δ (entry (j (σ 5)) t b) 0 →
      Pf Δ (entry (j (σ 5)) t y) (2^235)) :
    Pf Γ (rename σ Saved.triggerF) (2^235+30) := by
  suffices h : Goal Γ (rename σ Saved.triggerF) (2^235+30) from
    h ((depth_rename ..).le.trans payloadSize)
  simp only [Saved.triggerF,rename,renCut,Order.renameEntry]
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply use (j:=Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 3 2 1 0
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  · exact get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ List.mem_cons_self)
  · exact get List.mem_cons_self
  · intro p hp
    rw [←Line.rename_comp,←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem
        (List.mem_map_of_mem hp))))))))))

private theorem endArrow (scope : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (entry (f 10) (f 14) (f 16)) 512 := by
  have a := Given.mk (graphFacts scope).2
    ((depth_rename (graphMap f) Prepared.Bearing.matrix).le.trans
      (Prepared.Bearing.matrixDepth.trans (by decide)))
  have c := Given.right (Given.split (Given.right (Given.split a)))
  have r := Given.left (Given.split c)
  have h := Given.pf (Given.right (Given.split (Given.right (Given.split r))))
  rw [Order.renameEntry] at h
  exact pad h (by decide)

private theorem earlierArrow (scope : Force.extend f (context (setupTheory Ω)) Γ) :
    Pf Γ (entry (f 10) (f 12) (f 15)) 512 :=
  Five.Arrows.second (Five.arrows (j:=graphMap f) (graphFacts scope).2)

private theorem extraCut {Δ : List (HF.Formula n)} (i : Force.extend id Γ Δ)
    (v : Pf Γ (cutF y η b) 0) : Pf Δ (cutF y η b) 0 := by
  have h := carry i v
  rw [renCut] at h
  exact h

private theorem leftAnswer (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) :
    Pf Γ (rename (slots f u q ∘ middle) Saved.triggerF) (2^235+30) := by
  apply quantify
  intro m Δ j l p t y b hp tm tp edge cut tb
  have k := Force.comp scope l
  have a := z.map l
  have tab := tables k
  refine atTrigger (M:=j u) (t:=t) (p:=p) (y:=y) (b:=b) k
    a.chain.middle tab.u tab.v (earlierArrow k)
    hp edge tm tp tb ?_
  intro Ξ w hy main sel low
  have ee := carry w edge
  rw [Order.renameEntry] at ee
  have zz := a.toFirst.map w
  have k' := Force.comp k w
  exact First.triggerStep (f:=id ∘ j ∘ f) (r:=b) (p:=p) (y:=y) (t:=t) zz k'
    ((laws.map l).map w) main (carry w hp) hy ee sel
    (extraCut w cut) low

private theorem rightAnswer (z : Second Γ f g X U V h u q)
    (scope : Force.extend f (context (setupTheory Ω)) Γ)
    (laws : Joint.Ordinals.Inputs Γ) :
    Pf Γ (rename (slots f u q ∘ lastMix) Saved.triggerF) (2^235+30) := by
  apply quantify
  intro m Δ j l p t y b hp tm tp edge cut tb
  have k := Force.comp scope l
  have a := z.map l
  have tab := tables k
  refine atTrigger (M:=j q) (t:=t) (p:=p) (y:=y) (b:=b) k
    a.chain.top tab.a tab.b (endArrow k)
    hp edge tm tp tb ?_
  intro Ξ w hy main sel low
  have ee := carry w edge
  rw [Order.renameEntry] at ee
  have zz := a.map w
  have k' := Force.comp k w
  exact Second.triggerStep (f:=id ∘ j ∘ f) (r:=b) (p:=p) (y:=y) (t:=t) zz k'
    ((laws.map l).map w) main (carry w hp) hy ee sel
    (extraCut w cut) low

theorem answersSecond : AnswersSecond Ω := by
  intro n Γ f scope laws _ _ g X U V h u q z _
  have ha := leftAnswer z scope laws
  have hb := rightAnswer z scope laws
  have l : depth (answered f u q) ≤ 430 := by
    have a := fourDepth
    simp only [Four,depth_and,depth,depth_rename] at a
    simp only [answered,depth_and,depth_rename]
    omega
  exact pad ((done ha).leftRight (done hb) l) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
