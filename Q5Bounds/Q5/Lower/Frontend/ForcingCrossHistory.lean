import Q5Bounds.Q5.Lower.Frontend.ForcingCrossStep

/-! # Compare relations after choosing the history supplied by final validity -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion

theorem atHistory (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF s) 24) (hg : Pf Γ (history g s) 573)
    (p : Pf Γ (relationF s x y) 0) : Pf Γ (stepF g s x y) (2^225+52) := by
  let W := Order.witness s x y
  have j := added W Γ
  let σ : Fin 6 → Fin (n+1) := Fin.cases s.succ (Fin.cases g.succ (Fin.cases 0
    (Fin.cases x.succ (Fin.cases y.succ (fun _ => (α 18).succ)))))
  have t := carry ((inputAt (Force.comp i j)).fill σ rfl) (earlySteps Ω).changeHistory
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at t
  have u := carry j reg
  have v := carry j hg
  rw [renReg] at u
  rw [renameHistory] at v
  have h : Hit Γ (ex W) 0 := ⟨p,small (dep_relation ..)⟩
  have b := ap (ap (ap (ap t u) v) h.opened.left.pf) h.opened.right.pf
  refine h.elim (p:=stepF g s x y) (e:=2^225+4) ?_ (small (dep_step ..))
  rw [renameStep]
  exact done b

theorem asRelation (hg : Pf Γ (history g s) 573)
    (p : Pf Γ (stepF g s x y) (2^200)) : Pf Γ (relationF s x y) (2^200+36) :=
  Order.introduce (g:=g) (d:=2^200+24) (hg.andI p (by
    have a := histDepth g s
    have b := dep_step g s x y
    simp only [price,depth_and,K]
    omega))

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
