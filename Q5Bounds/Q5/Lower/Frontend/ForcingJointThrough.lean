import Q5Bounds.Q5.Lower.Frontend.ForcingJointSetup

/-! # Discharging the two head heights and the final table premises in the expanded site -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF)
open Q5Bounds.Theory (ordinalFormula)
open Force (N carry)
open Line.Ground (beforeF progressiveF inductionF depth_induction)
open Foundation (close reopenAt)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Prepared Prepared.Bearing
open GraphKit.Orders (cutF stepF)
open Measure.Pinned (joint)
open private Pin.stages from Q5Bounds.Q5.Lower.Frontend.ForcingBearingPack
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
variable {α : Fin 19 → Fin n} {g : Fin n}

def finalSite (α : Fin 19 → Fin n) : Force.Site n := ⟨α 14,α 15,α 16⟩
def tableAt (α : Fin 19 → Fin n) := rename (α ∘ shiftSlots 14 5) terminal

theorem frameOf (α : Fin 19 → Fin n) (last : Pf Γ (atHeight (α 11)) 0)
    (tab : Pf Γ (tableAt α) 0) : Frame Γ (α 11) (α 14) (α 15) := by
  have a := Given.mk tab ((depth_rename _ terminal).le.trans (terminalDepth.trans (by decide)))
  unfold tableAt at a
  have v := Given.split a
  have x := Given.pf (Given.left v)
  have y := Given.pf (Given.left (Given.split (Given.right v)))
  rw [Line.rename_comp,SetArithmetic.two_map] at x y
  exact ⟨pad last (by decide),pad x (by decide),pad y (by decide)⟩

theorem last (Ω : List (HF.Formula 1)) : Pf (head Ω) (atHeight 11) 528 := by
  let P := rename HeadSite.graphSlots anchor
  have h : Pf (head Ω) P 384 := HeadSite.asAnchor (HeadSite.full _)
  have q := Pin.stages (a:=HeadSite.graphSlots) ((atSetup Ω).ground.equality.push P)
    (get List.mem_cons_self)
  exact q.1.inlineProof h

theorem pairsAt (Ω : List (HF.Formula 1)) : pairLaw 19 ∈ head Ω :=
  headClosed (setupTheory (insert Ω)) _ (inputPairing _)

private theorem liftSupport (h : Support Γ b x y z) (i : Force.extend f Γ Δ) :
    Support Δ (f b) (f x) (f y) (f z) := by
  have r := carry i h.rawZ
  rw [renRaw] at r
  exact ⟨carry i h.left,carry i h.right,carry i h.split,r,Rank.carryIn i h.rankZ⟩

private structure SiteFacts (Γ : List (HF.Formula n)) (α : Fin 19 → Fin n) : Prop where
  reg : Pf Γ (regularF (α 9)) 896
  big : Pf Γ (regularF (α 11)) 896
  lt : Pf Γ (.mem (α 9) (α 11)) 950
  high : Pf Γ (atHeight (α 11)) 528
  tables : Pf Γ (tableAt α) Force.T
  ground : Ground Γ
  pair : pairLaw n ∈ Γ
  rev : Reverse Γ (α 9)

private theorem here (Ω : List (HF.Formula 1)) : SiteFacts (head Ω) id :=
  ⟨(heights Ω).1,(heights Ω).2.1,(heights Ω).2.2,last Ω,
    (HeadSite.facts (setupTheory (insert Ω))).finalOrder,
    (atSetup Ω).ground,pairsAt Ω,reverseAtHead Ω⟩

private theorem mapNamed {r : Nat} (p : HF.Formula r) (u : Fin r → Fin 19)
    (h : Pf Γ (rename (α ∘ u) p) d) (i : Force.extend f Γ Δ) :
    Pf Δ (rename ((f ∘ α) ∘ u) p) d := by
  have j := carry i h
  rw [Line.rename_comp] at j
  exact j

private theorem siteHigh (h : SiteFacts Γ α) (i : Force.extend f Γ Δ) :
    Pf Δ (atHeight ((f ∘ α) 11)) 528 :=
  mapNamed (α:=α) Link.lastHeight (fun _ => 11) h.high i

private theorem siteTables (h : SiteFacts Γ α) (i : Force.extend f Γ Δ) :
    Pf Δ (tableAt (f ∘ α)) Force.T :=
  mapNamed (α:=α) terminal (shiftSlots 14 5) h.tables i

private theorem mapClosed (p : HF.Formula 0) (h : closed n p ∈ Γ) (i : Force.extend f Γ Δ) :
    closed m p ∈ Δ := by
  have v := i _ h
  rw [closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext (fun t => t.elim0)] at v
  exact v

private theorem mapReverse (h : Reverse Γ a) (i : Force.extend f Γ Δ) : Reverse Δ (f a) := by
  intro l Λ g j
  have u := h (Force.comp i j)
  simp only [Function.comp_apply] at u
  exact u

private theorem SiteFacts.map (h : SiteFacts Γ α) (i : Force.extend f Γ Δ) :
    SiteFacts Δ (f ∘ α) :=
  ⟨mapNamed (α:=α) GraphKit.Orders.regular (fun _ => 9) h.reg i,
   mapNamed (α:=α) GraphKit.Orders.regular (fun _ => 11) h.big i,
   carry i h.lt,siteHigh h i,siteTables h i,h.ground.map i,
   mapClosed (PureZFCore.sentence .pairing) h.pair i,mapReverse (a:=α 9) h.rev i⟩

set_option maxHeartbeats 700000 in
private theorem fromFacts (h : SiteFacts Γ α)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0) (lo : Pf Γ (stepF g (α 9) y c) 0)
    (cut : Pf Γ (cutF x (α 9) c) 24) (u : Support Γ (α 11) x y z) :
    Pf Γ (joint (finalSite α) x y) (2^245) := by

  let A := regularF (α 9)
  let B := regularF (α 11)
  let C := HF.Formula.mem (α 9) (α 11)
  let D := atHeight (α 11)
  let E := tableAt α
  let Ξ := E :: D :: C :: B :: A :: Γ
  have j : Force.extend id Γ Ξ := Force.comp (push _ A) (Force.comp (push _ B)
    (Force.comp (push _ C) (Force.comp (push _ D) (push _ E))))
  have f : Frame Ξ (α 11) (α 14) (α 15) :=
    frameOf α (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have p : pairLaw n ∈ Ξ := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h.pair))))
  have m : Reverse Ξ (α 9) := fun l => h.rev (Force.comp j l)
  have v : Pf Ξ A 24 := get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have w : Pf Ξ B 24 := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have t : Pf Ξ C 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have l : Pf Ξ (history g (α 11)) 0 := by
    have r := carry j hist
    rw [renameHistory] at r
    exact r
  have z₀ : Pf Ξ (joint (finalSite α) x y) (2^200+600) := Joint.atHead (finalSite α) f p (h.ground.map j) m v w t l
    (stepCarry j hi) (stepCarry j lo) ((Hit.mk cut (small (GraphKit.Orders.dep_cut ..))).shiftCut j).pf
    (liftSupport u j)

  have z₁ := z₀.inlineProof (extra D (extra C (extra B (extra A h.tables))))
  have z₂ := z₁.inlineProof (extra C (extra B (extra A h.high)))
  have z₃ := z₂.inlineProof (extra B (extra A h.lt))
  exact pad ((z₃.inlineProof (extra A h.big)).inlineProof h.reg) (by decide)

theorem jointAt (i : Force.extend α (head Ω) Γ)
    (hist : Pf Γ (history g (α 11)) 0)
    (hi : Pf Γ (stepF g (α 11) x x) 0) (lo : Pf Γ (stepF g (α 9) y c) 0)
    (cut : Pf Γ (cutF x (α 9) c) 24) (u : Support Γ (α 11) x y z) :
    Pf Γ (joint (finalSite α) x y) (2^245) :=
  fromFacts ((here Ω).map i) hist hi lo cut u

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
