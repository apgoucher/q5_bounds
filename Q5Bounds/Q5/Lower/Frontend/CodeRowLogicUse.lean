import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicFromPattern

/-! # Discharging a logical test from its parsed formula

The address of the conclusion is retained as the root register. All
descendants of the parse tree live in the same extended assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

open GraphKit (depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def Tagged (ps : List (HF.Formula 5)) (q : HF.Formula 10) (j : Nat) (u : Pattern) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n},
    Force.extend f seeded Γ → Paid Γ ps → Tester MatrixEval.RejectPath.Inst.bad Γ f → Pf Γ (numeralF (f 5) j) 0 → ∀ X Y Z W,
    Read Γ X Y Z W u (f 10) → Pf Γ (rename (f ∘ Children.up 7) q) (2^235)

theorem Tagged.finish {ps : List (HF.Formula 5)} {q : HF.Formula 10} {u : Pattern}
    (sm : depth q ≤ 2000) (small : valid u = true ∧ compound u = true ∧ cost u ≤ 128)
    (body : Tagged ps q j u) : PatternCase ps q u j := by
  intro n Γ f e paid test tag B m s v x y z w b r nx ny nz nw eq right size
  rw [patternOutput] at right size
  obtain ⟨rx,ry,rz,rw⟩ := patternRegisters s v x y z w b
  have slots : Args Γ (patternStage s).slots.bind (Fin.cases b (bindFour v x y z w))
      (MatrixEval.Limited.wks (patternStage s).reg) x y z w :=
    ⟨rx,ry,rz,rw,nx.enlarge (by decide) le_rfl,ny.enlarge (by decide) le_rfl,
      nz.enlarge (by decide) le_rfl,nw.enlarge (by decide) le_rfl⟩
  let T := rename (f ∘ Children.up 7) q
  let R := T.imp .bot
  let N := number (f 10)
  let Δ := N :: R :: Γ
  have ext := Force.comp (Force.addContext Γ R) (Force.addContext (R::Γ) N)
  have hf := Force.comp e ext
  have bad : Pf Δ .bot (2^235+1+2^226*cost u) := by
    refine decode u small.1 (d:=2^235+1) (a:=f 10) (r:=r)
      (lookupBase.map hf) (slots.map ext) (get List.mem_cons_self)
      (pad (extra N (extra R eq)) (by decide)) (extra N (extra R right)) size ?_
    intro m Θ g i c nc ec read same
    have hc := same small.2.1
    subst c
    have hi := Force.comp e (Force.comp ext i)
    have num := carry (Force.comp ext i) tag
    rw [Line.rename_num] at num
    have h := body (f:=g ∘ f) hi (paid.map (Force.comp ext i)) (test.map (Force.comp ext i)) num _ _ _ _ read
    have no := carry i (get (Γ:=Δ) (d:=0) (p:=R) (.tail _ List.mem_cons_self))
    unfold R T at no
    rw [rename,rename,Line.rename_comp] at no
    exact ap no h
  have k := bad.inlineProof (extra R (MP.numMap e rootNum))
  apply k.impI.classical.enlarge _ (by have := small.2.2; omega)
  simp only [price,depth,Strong.K,T,R,depth_rename]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
