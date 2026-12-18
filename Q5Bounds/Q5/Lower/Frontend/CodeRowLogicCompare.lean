import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicStage
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderTags
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportReverse
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagNumerals

/-! # Eliminating an empty selector and excluding a wrong literal

Both proofs open the actual bounded graphs in the search. An
inequality with right side zero is impossible. An equality with
a wrong tag contradicts the current row's numeral.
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

open MatrixEval.Limited (compareAt wks graph top prev)
open Calc (test openBound openLiteral)

theorem emptyCase (A : Base Γ) (t : Pf Γ (s.view f (.lt (.lit 0) (.lit 0))) 0)
    (ht : depth (s.view f (.lt (.lit 0) (.lit 0))) ≤ 2^245) :
    Pf Γ .bot (2^231) := by
  change Pf Γ (test s.slots f (compareAt s.reg (.lit 0) (.lit 0) true)) 0 at t
  change depth (test s.slots f (compareAt s.reg (.lit 0) (.lit 0) true)) ≤ _ at ht
  rw [compareAt] at t ht
  refine pad (openBound (d:=2^227+240) t ht le_rfl ?_) (by decide)
  intro n₁ Δ g w x _ _ q _ sq
  refine openBound q sq le_rfl ?_
  intro n₂ Θ r h z _ right lt _ _
  have F := A.map (Force.comp w h)
  rw [show r ∘ Fin.cases x (g ∘ f) = Fin.cases (r x) (r ∘ g ∘ f) from
    funext (Fin.cases rfl fun _ => rfl)] at right lt
  have zero := openLiteral F 0 (by decide) right
  rw [numeralF] at zero
  have no : Pf Θ ((HF.Formula.mem (r x) z).imp .bot) (2^225+2) :=
    (zero.allE (r x)).enlarge (of_decide_eq_true rfl) le_rfl
  change Pf Θ (test _ _ (RawEndpoint.lt prev MatrixEval.Limited.top)) 0 at lt
  rw [test,prev,MatrixEval.Limited.top,less,ltAtMap] at lt
  let L := ltAt (r x) z
  have a := ltTo (x:=r x) (y:=z) (F.facts.map (Force.addContext Θ L))
    (AddSeed.get List.mem_cons_self)
  have b : Pf Θ (.mem (r x) z) (2^220) := (a.enlarge (by decide) le_rfl).inlineProof lt
  exact pad (ap no b) (by decide)

theorem wrongCase (A : Base Γ) (C : MP.Context Γ U)
    (reg : Flag.Register s f 7 k) (hi : i < 27) (hj : j < 27) (ne : i ≠ j)
    (tag : Pf Γ (numeralF k j) 0)
    (t : Pf Γ (s.view f (.eq (.var 7) (.lit i))) 0)
    (ht : depth (s.view f (.eq (.var 7) (.lit i))) ≤ 2^245) :
    Pf Γ .bot (2^231) := by
  obtain ⟨a,ha,hk⟩ := reg
  refine pad (Calc.readTest (s:=s) (f:=f) (a:=.lit i) (d:=2^226) A 7 a ha hk t ht le_rfl ?_)
    (by decide)
  intro m Δ g e x y eq right _
  have num := openLiteral (A.map e) i (by omega) right
  have tag' := carry e tag
  rw [Line.rename_num] at tag'
  let V := numeralF y i
  have bad := MP.Tag.conflict ((C.map e).map (Force.addContext Δ V)) ne (by omega) (by omega)
    (extra V eq) (get List.mem_cons_self) (pad (extra V tag') (by decide))
  exact pad (bad.inlineProof num) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
