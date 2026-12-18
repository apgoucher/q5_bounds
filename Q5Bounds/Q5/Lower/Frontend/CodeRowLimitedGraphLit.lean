import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedGraph
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedLabel

/-! # Literal operands of bounded expression comparisons

A closed literal is evaluated independently of the slot assignment.
Its graph test is exactly equality with the given numeral, and its
ceiling is the graph of the successor numeral. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (bound wks top prev graph numeral)
open Item1SchemaChallenge (sig)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Trail.Loaded.litGuard from Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedLabel
variable {B : SortContext sig} {n m d j : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n}

theorem literalTest (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B)
    (x : Fin n) (j : Nat) :
    test s.bind (Fin.cases x f) (graph (wks ρ) top (.lit j)) = Trail.Loaded.isLit x j := by
  rw [test,MatrixEval.Limited.graph,MatrixEval.Limited.top,SetArithmetic.formula,
    numGraph,varGraph]
  change rename (Fin.cases x f) (ex (andF (numeralF 0 j) (.eq 0 (0 : Fin (m+1)).succ))) = _
  rw [Line.rename_ex,Line.rename_and,Line.rename_num]
  rfl

theorem Value.literal (A : Base Γ) (hj : j ≤ 31) (nx : Pf Γ (number x) 512)
    (lit : Pf Γ (numeralF x j) 24) : Value Γ s f ρ (.lit j) x 70024 := by
  have c : ceiling s f (bound ρ (.lit j)) = numeralF 0 (j+1) := by
    rw [ceiling,bound,valueAt,← numeral.eq_2,numGraph]
  refine ⟨nx,?_,?_,?_⟩
  · rw [c]
    exact (literalSizeAll ..).trans (by omega)
  · let P := numeralF x j
    have t := Trail.Loaded.litGuard (x:=x) (A.map (Force.addContext Γ P)) hj
      (get List.mem_cons_self) (extra P nx)
    rw [c,ltGraph,Line.rename_num]
    exact t.inlineProof lit
  · rw [literalTest]
    have e := A.facts.data.basis.env.refl x
    refine Fits.pad (Trail.Fits.some (d:=48) x ?_) (by decide)
    rw [Line.rename_and,Line.rename_num]
    exact (Trail.done (lit.enlarge (by decide) le_rfl)).and
      (Trail.done (e.enlarge (by decide) le_rfl))

theorem literalRead (A : Base Γ) (hj : j ≤ 31)
    (lit : Pf Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top (.lit j))) d) :
    Pf Γ (numeralF x j) (max d 9000 + 48) := by
  rw [literalTest] at lit
  have sm : depth (Trail.Loaded.isLit x j) ≤ 2000 := by
    have h := literalSizeAll (0 : Fin (n+1)) j
    rw [Trail.Loaded.isLit,depth_ex,depth_and,depth]
    omega
  refine Probe.read (T:=numeralF x j) (e:=9000) lit sm
    ((literalSizeAll ..).trans (by omega)) ?_
  intro Δ i b a
  rw [Line.rename_num]
  have E := (A.map i).facts.data.basis.env
  have c : AddAdvance.Agree Δ (fun _ : Fin 1 => 0) (fun _ => x.succ) 29 :=
    fun _ => ⟨pad a (by decide), E.symm a⟩
  have h := literalSizeAll (0 : Fin 1) j
  have u := AddAdvance.congrFull E (numeralF 0 j) (by omega) _ _ c (by decide)
  rw [Line.rename_num,Line.rename_num] at u
  exact pad (ap u b) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
