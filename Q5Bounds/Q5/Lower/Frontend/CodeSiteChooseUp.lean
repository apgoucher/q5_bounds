import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChoose
import Q5Bounds.Q5.Lower.Frontend.ForcingJointSub
import Q5Bounds.Q5.Lower.Frontend.ForcingCrossHistory

/-! Recover a step at the given history from a table relation. -/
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

open GraphKit.Orders (cutF regularF stepF relationF dep_step dep_cut dep_relation)
open PinBuild
open Order.Compose.Joint
variable {s t y a w v u D E z H g : Fin n} {σ : Fin 10 → Fin n}

private theorem atHistory (i : Force.extend f (context (setupTheory Ω)) Γ)
    (reg : Pf Γ (regularF s) 24) (hg : Pf Γ (Order.history g s) 573)
    (p : Pf Γ (relationF s x y) 0) : Pf Γ (stepF g s x y) (2^225+52) := by
  let W := Order.witness s x y
  have j := added W Γ
  let σ : Fin 6 → Fin (n+1) := Fin.cases s.succ (Fin.cases g.succ (Fin.cases 0
    (Fin.cases x.succ (Fin.cases y.succ (fun _ => (f 18).succ)))))
  have k : Order.Inputs (setupTheory Ω) Γ (f 18) := fun _ q => original i _ (.tail _ q)
  have l : Order.Steps (setupTheory Ω) :=
    Order.fromOrdinary (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (setupOrder Ω)
  have t := carry ((k.next W).fill σ rfl) l.changeHistory
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at t
  have u := carry j reg
  have v := carry j hg
  rw [renReg] at u
  rw [renameHistory] at v
  have h : Hit Γ (ex W) 0 := ⟨p,Order.Compose.small (dep_relation ..)⟩
  have b := ap (ap (ap (ap t u) v) h.opened.left.pf) h.opened.right.pf
  refine h.elim (p:=stepF g s x y) (e:=2^225+4) ?_ (Order.Compose.small (dep_step ..))
  rw [renameStep]
  exact done b

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
