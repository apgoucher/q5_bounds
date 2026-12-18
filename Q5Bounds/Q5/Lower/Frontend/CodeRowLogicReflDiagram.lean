import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflCommon

/-! # Reading a common value from satisfaction of equality

Use the term diagram in the direction from a true atomic entry to
its witnesses. Inversion of the two parses then gives one common
value for the exact terms of the equality hypothesis.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open private Line.diagram_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.both from Q5Bounds.Q5.Lower.Frontend.CodeLineInvariant
open private Quantified.takeGuard from Q5Bounds.Q5.Lower.Frontend.CodeLogicRowDiagram
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms

private theorem forwardAt {p q : HF.Formula m} {ρ : Fin m → Fin n}
    (f : Pf Γ (rename ρ (Line.both p q)) d) (b : depth (Line.both p q) ≤ 900) :
    Pf Γ ((rename ρ p).imp (rename ρ q)) (d+24) := by
  have i := (depth_rename ρ _).le.trans b
  rw [Line.both,Line.rename_and] at f i
  exact f.left (fit (i.trans (by decide)))

theorem readDiagram {s : Fin 6 → Fin n} (B : Children.Frame Γ s)
    (live : Pf Γ (.mem σ (s 2)) 8192) (na : Pf Γ (number a) 512) :
    Pf Γ ((entry (s 3) a σ).imp (Quantified.atomicAt s a σ)) 8500 := by
  have h := Quantified.diagram B
  have b := Line.diagram_depth
  unfold Line.diagramF at h b
  obtain ⟨u,r⟩ := Quantified.takeGuard h σ live b
  obtain ⟨v,t⟩ := Quantified.takeGuard (e:=512) u a (by rw [Line.rename_number]; exact na) r
  have z := forwardAt v t
  rw [Line.rename_comp,SetArithmetic.three_map] at z
  exact pad z (by decide)

theorem ofEquality (e : Force.extend f seeded Γ)
    (num : Pf Γ (number a) 512) (tag : Pf Γ (numeralF t 3) 0)
    (out : Pf Γ (pairF t r a) 0) (inner : Pf Γ (pairF x y r) 0)
    (trueEq : Pf Γ (sat (f (site 2)) (f (site 3)) a (f 9)) 0) :
    Pf Γ (common (f (site 4)) x y (f 9)) (2^233+32) := by
  have A := lookupBase.map e
  have G := decoderGround.map e
  have S : Shape Γ (f (site 2)) a x y := ⟨Gate.baseContext A G,t,r,tag,out,inner⟩
  have live : Pf Γ (.mem (f 9) (f (site 2))) 8192 := carry e liveAssignment
  have truth := Gate.atom (D:=f (site 3)) A G live num (Or.inr rfl) tag out
  have value := ap (truth.left (fit (by
    simp only [depth_and,depth,satDepth,DecoderLookup.entryDepth]
    decide))) trueEq
  have B := (atRow (rowOf lookupLaws)).map (ι:=f) (Δ:=Γ) (fun _ h => e _ (.tail _ h))
  have data := ap (readDiagram (σ:=f 9) B live num) value
  have m := S.opened (T:=f (site 4)) (σ:=f 9)
    (by rw [depth_rename]; decide +kernel) ((commonDepth ..).trans (by decide))
  exact pad (ap m data) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
