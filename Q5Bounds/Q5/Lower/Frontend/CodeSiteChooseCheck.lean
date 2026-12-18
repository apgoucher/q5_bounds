import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseNames

/-! # A live check name in the retained forcing tables

The name carrier suffices to build the site. We use this before the
mixed conditions have been selected. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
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

open private Pin.wrap Pin.lastOrder Pin.stages
  from Q5Bounds.Q5.Lower.Frontend.ForcingBearingPack
open private Part both one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open private Search.orderDepth from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth
open Pin (P)
open Decide

private def atLast (f : Fin 19 → Fin n) (N : Fin n) : Site n := ⟨f 0,f 1,N⟩

private theorem retainedSite (i : Force.extend f (context (setupTheory Ω)) Γ)
    (ns : Pf Γ (names N (f 16)) 0) :
    Pf Γ (siteAt (atLast f N)) (P+60) := by
  let j : Fin 4 → Fin n := Fin.cases (f 16) (three (f 0) (f 1) N)
  have h := (graphFacts i).1
  have g := (groundAt Ω).map i
  obtain ⟨l,v⟩ := Pin.stages (a:=graphMap f) g.equality h
  have m : Part Γ (rename j Pin.lastOrder) P 48 := by
    simp only [Pin.lastOrder,Premise.atIndex,Line.rename_and,Line.rename_comp,SetArithmetic.two_map]
    have r := (tables i).lastSets (d:=N) (q:=N) (z:=N) (pad ns (by decide))
    simp only [terminal,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at r
    exact both (one (pad l (by decide))) (both (one (pad v (by decide))) (one r))
  have e : telescope 3 1 Pin.lastOrder = Link.orderF := rfl
  have s : depth (telescope 3 1 Pin.lastOrder) ≤ 2^254-64 := by
    rw [e]; exact Search.orderDepth.trans (by decide)
  have u := Pin.wrap (r:=3) (m:=1) m s
  have r : j ∘ shiftSlots 3 1 = three (f 0) (f 1) N := by funext x; rfl
  rw [e,r] at u
  exact u

private def atInput (f : Fin 19 → Fin n) (N : Fin n) (i : Fin 12) : Fin n :=
  match i.val with
  | 1 => f 0
  | 2 => f 1
  | 3 => N
  | _ => f 18

private theorem intoSite (N : Fin n) (i : Force.extend f (context Ω) Γ) :
    Force.extend (atInput f N) (atSite Ω) (siteAt (atLast f N) :: Γ) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | h
  · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
    exact List.mem_cons_self
  obtain ⟨a,r,rfl⟩ := List.mem_map.mp h
  rw [Line.rename_comp]
  exact .tail _ (original i _ (.tail _ r))

private theorem retainedNum (i : Force.extend f (context Ω) Γ) :
    Pf Γ (number (f 18)) 512 := by
  have a := get (d:=0) (original i _ List.mem_cons_self)
  have r : price (rename (fun _ => f 18) Line.acceptable) ≤ K := by
    rw [price,depth_rename]
    have := Line.acceptable_depth245
    unfold K; omega
  rw [Line.acceptable,Line.rename_and,Line.rename_number] at a r
  exact pad (a.left r) (by decide)

private theorem live (Ω : List (HF.Formula 1)) :
    Live (atSite (setupTheory Ω)) progressSite :=
  liveOfFamily (setupFamily Ω) (orderInputs Ω)
    (.tail _ (Order.Compose.source (k:=11) (inputPairing _)))
    (NumberCases.obtainZero (setupGround Ω).seed) (setupUnique Ω)

private theorem checked {Q : HF.Formula n} (small : depth Q ≤ 1000)
    (i : Force.extend f (context (setupTheory Ω)) Γ)
    (ns : Pf Γ (names N (f 16)) 0)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ z, Pf Δ (inputAt z (g (f 18))) 0 → Pf Δ (.mem z (g N)) 0 →
        Pf Δ (rename g Q) d) :
    Pf Γ Q (max J d + 54) := by
  let w := atLast f N
  let S := siteAt w
  let x := f 18
  let A := checkAt 0 x.succ
  let D := A :: (S :: Γ).map (rename Fin.succ)
  let B := HF.Formula.mem 0 N.succ
  have j := intoSite N i
  have k := added A (S :: Γ)
  have l : Force.extend Fin.succ Γ (B :: D) :=
    fun _ h => .tail _ (k _ (.tail _ h))
  have mt := extra S (retainedNum i)
  have a := totalOfFamily (setupFamily Ω) j x mt
  have num := carry k mt
  rw [Line.rename_number] at num
  have p : Pf D B J :=
    live Ω (Force.comp j k) x.succ 0 num (get List.mem_cons_self)
  have u := use l 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have t : Pf D (rename Fin.succ Q) (max J d+3) := by
    apply (p.cut u).enlarge _ (by omega)
    simp only [price,K,depth,B,depth_rename]; omega
  have z := checkDepth 0 x.succ
  have v := a.exE (q:=Q) t (by rw [price,depth_ex]; unfold K; omega)
    (by unfold price K; omega)
  apply ((retainedSite i ns).cut v).enlarge _ (by unfold P J; omega)
  have sz : depth (siteAt (atLast f N)) ≤ 760 :=
    (depth_rename _ _).le.trans Search.orderDepth
  simp only [price,K,depth]; omega

/-- Add the name domain and live check name after arbitrary local
witnesses have been chosen. The input slot is preserved throughout. -/
theorem withChecked {Q : HF.Formula n} (small : depth Q ≤ 1000)
    (law : closedAtInput domainLaw ∈ Ω)
    (i : Force.extend f (context (setupTheory Ω)) Γ)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ N z, Pf Δ (names N (g (f 16))) 0 → Pf Δ (inputAt z (g (f 18))) 0 →
        Pf Δ (.mem z N) 0 → Pf Δ (rename g Q) d) :
    Pf Γ Q (max J d + 102) := by
  let A := names 0 (f 16).succ
  let D := A :: Γ.map (rename Fin.succ)
  have k := added A Γ
  have ns : Pf D A 0 := get List.mem_cons_self
  have s : depth (rename Fin.succ Q) ≤ 1000 := (depth_rename ..).le.trans small
  have v : Pf D (rename Fin.succ Q) (max J d + 54) := by
    refine checked (N:=0) s (Force.comp i k) ns ?_
    intro m Δ g j z chk live
    have h := carry j ns
    dsimp only [A] at h
    rw [namesMap] at h
    rw [Line.rename_comp]
    exact use (Force.comp k j) (g 0) z h chk live
  have sz := namesSize 0 (f 16).succ
  exact pad ((retainedDomain law i).exE v
    (by rw [price,depth_ex]; unfold K; omega) (by unfold price K; omega))
    (by unfold J; omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
