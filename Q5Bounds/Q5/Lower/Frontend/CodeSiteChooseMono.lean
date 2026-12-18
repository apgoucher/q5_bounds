import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseFire
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseGraph
import Q5Bounds.Q5.Lower.Frontend.ForcingJointEarly
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedOrder

/-! # Monotonicity of both projections in the retained order tables -/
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

open GraphKit.Orders (cutF edgeF relationF)
open PinBuild
open private Joint.Ordinals.readEntry from Q5Bounds.Q5.Lower.Frontend.ForcingJointEarly
variable {s t y a w v u D E : Fin n} {σ : Fin 10 → Fin n}

private theorem currentSteps (Ω : List (HF.Formula 1)) : Order.Rules (setupTheory Ω) :=
  let p : Order.Steps (setupTheory Ω) :=
    Order.fromOrdinary (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (setupOrder Ω)
  p.rules (orderInputs Ω).equality

private theorem currentPair (i : Force.extend f (context (setupTheory Ω)) Γ) :
    pairLaw n ∈ Γ := by
  have p : closedAtInput (PureZFCore.sentence .pairing) ∈ setupTheory Ω := inputPairing _
  have r := original i _ (.tail _ p)
  rw [closedAtInput, Line.rename_comp, show (fun _ : Fin 1 => f 18) ∘ Fin.elim0 =
    Fin.elim0 from funext fun i => i.elim0] at r
  exact r

theorem readOrder (i : Force.extend f (context (setupTheory Ω)) Γ)
    (h : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (entry w x y) 0) : Pf Γ (relationF s x y) (2^230+195) := by
  have k : Order.Inputs (setupTheory Ω) Γ (f 18) := fun _ h => original i _ (.tail _ h)
  let P := Order.describes edgeF w s
  have a := Joint.Ordinals.readEntry (R:=w) (s:=s) (d:=x) (c:=y) (currentSteps Ω)
    (k.push P) (get List.mem_cons_self) (extra P p)
  exact a.inlineProof h

theorem writeOrder (i : Force.extend f (context (setupTheory Ω)) Γ)
    (h : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (relationF s x y) d) (q : Pf Γ (relationF s y y) d) :
    Pf Γ (entry w x y) (48+(max d 512+256)) := by
  let P := Order.describes edgeF w s
  have a := Joint.Ordinals.writeAt (D:=w) (s:=s) (get (u:=P) List.mem_cons_self)
    (.tail P (currentPair i)) (extra P p) (extra P q)
  exact a.inlineProof h

theorem tableOrder (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ E D t s) (j : Pf Γ (Pin.relation u t) 48)
    (h : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (entry w x y) 0) (l : Pf Γ (cutF x t a) 0)
    (q : Pf Γ (.mem y D) 0) (r : Pf Γ (cutF y t b) 0) :
    Pf Γ (entry u a b) (2^232) := by
  have qq := ap (readCarrier k.left b).1 (k.point q r)
  let P := relationF s x y
  let Q := HF.Formula.mem t s
  have order := cutOrder ((k.ground.push P).push Q)
    (extra Q (extra P k.reg)) (extra Q (extra P k.big))
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (((rawOfMember k.right q).under P).under Q)
    (extra Q (extra P l)) (extra Q (extra P r))
  have ab := (order.inlineProof (extra P k.lt)).inlineProof (readOrder i h p)
  exact pad (writeOrder (d:=2^231) i j (pad ab (by decide)) (pad qq (by decide))) (by decide)

private theorem atMap (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48)
    {g : Fin n → Fin m} (e : Force.extend g Γ Δ) (x a y b : Fin m)
    (_ : Pf Δ (.mem x (g (σ 3))) 0)
    (p : Pf Δ (entry (g (σ 5)) x y) 0)
    (ac : Pf Δ (cutF x (g (σ 9)) a) 0)
    (q : Pf Δ (.mem y (g (σ 3))) 0)
    (bc : Pf Δ (cutF y (g (σ 9)) b) 0) :
    Pf Δ (entry (g (σ 4)) a b) (2^232) := by
  have j := carry e l
  have w := carry e h
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at j w
  exact tableOrder (Force.comp i e) (k.map e) j w p ac q bc

private theorem monoDepth : depth Saved.monoF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and,depth_and,depth_and,depth_and] at h
  omega

theorem monotone (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48) :
    Pf Γ (rename σ Saved.monoF) (2^232+26) := by
  suffices v : Goal Γ (rename σ Saved.monoF) (2^232+26) from
    v ((depth_rename ..).le.trans monoDepth)
  simp only [Saved.monoF,rename,renCut,Order.renameEntry]
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply atMap (σ:=σ) i k l h (g:=Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 3 2 1 0
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  · exact get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ List.mem_cons_self)
  · exact get List.mem_cons_self
  · intro p q
    rw [←Line.rename_comp,←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem q))))))))

theorem twoProjections {g : Fin 21 → Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ) :
    Pf Γ (rename (g ∘ middle) Saved.monoF) (2^232+26) ∧
    Pf Γ (rename (g ∘ lastMix) Saved.monoF) (2^232+26) := by
  have a := tables i
  obtain ⟨_,u,v⟩ := threeCuts ((groundAt Ω).map i) (graphFacts i).1 a
  exact ⟨monotone (σ:=g ∘ middle) i u a.middle.order a.v.order,
    monotone (σ:=g ∘ lastMix) i v a.v.order a.b.order⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
