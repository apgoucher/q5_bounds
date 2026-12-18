import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleOpen
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedRead

/-! # Reading a bounded comparison with a register on the left

Open the two operand graphs in evaluation order. The result of the
left graph agrees with the register, and the final equality identifies
it with the output of the right graph. Hence that graph is available
in the same context as the equation to the original register.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (bound wks top prev graph exLt Form)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m c d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z G : Fin n} {a b : E}

private theorem endpoints (A : Base Γ)
    (t : Strong.Pf Γ (test s.bind.bind (Fin.cases z (Fin.cases x f))
      (.equal prev MatrixEval.Limited.top)) 0) : Strong.Pf Γ (.eq x z) 100 := by
  rw [test,MatrixEval.Limited.prev,MatrixEval.Limited.top,
    SetArithmetic.formula,varGraph,varGraph] at t
  exact Trail.Native.equalAt (x:=x) (y:=z) A.eq t

theorem readTest {s : Trail.Stage B m} (A : Base Γ) (j : Nat) (i : Variable B N)
    (h : s.reg j = .bvar i) (v : f (s.slots.bound i) = G)
    (t : Strong.Pf Γ (s.view f (.eq (.var j) a)) 0)
    (small : depth (s.view f (.eq (.var j) a)) ≤ c) (hc : c ≤ 2^245)
    (body : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x z,
      Strong.Pf Δ (.eq z (g G)) 0 →
      Strong.Pf Δ (test s.slots.bind.bind (Fin.cases z (Fin.cases x (g ∘ f)))
        (graph (wks (wks s.reg)) MatrixEval.Limited.top a)) 0 →
      depth (test s.slots.bind.bind (Fin.cases z (Fin.cases x (g ∘ f)))
        (graph (wks (wks s.reg)) MatrixEval.Limited.top a)) ≤ c →
      Strong.Pf Δ .bot d) : Strong.Pf Γ .bot (d+2^230) := by
  change Strong.Pf Γ (test s.slots f (MatrixEval.Limited.compareAt s.reg (.var j) a false)) 0 at t
  change depth (test s.slots f (MatrixEval.Limited.compareAt s.reg (.var j) a false)) ≤ c at small
  rw [MatrixEval.Limited.compareAt] at t small
  refine Strong.pad (openBound (d:=d+2^226+240) t small hc ?_) (by omega)
  intro n₁ Δ g e x _ left tail _ sm
  have ax := openRegister (s:=s.slots) (f:=g ∘ f) (ρ:=s.reg) (x:=x)
    (A.map e) j i h (congrArg g v) left
  refine openBound (d:=d+2^226) tail sm hc ?_
  intro n₂ Θ k l z _ right eq size _
  have r := Force.comp e l
  have E := (A.map r).eq
  have xz := endpoints (s:=s.slots) (x:=k x) (z:=z) (f:=k ∘ g ∘ f) (A.map r)
    (by
      rw [show k ∘ Fin.cases x (g ∘ f) = Fin.cases (k x) (k ∘ g ∘ f) from
        funext (Fin.cases rfl fun _ => rfl)] at eq
      exact eq)
  have u : Strong.Pf Θ (.eq (k x) (k (g G))) (2^225) := Strong.carry l ax
  have res := Order.AtRank.trans (by decide) E (Order.AtRank.symm (by decide) E xz) u
  let P := HF.Formula.eq z (k (g G))
  have ll := Force.addContext Θ P
  rw [show k ∘ Fin.cases x (g ∘ f) = Fin.cases (k x) (k ∘ g ∘ f) from
    funext (Fin.cases rfl fun _ => rfl)] at right size
  have r' := Force.comp r ll
  have result := body (g:=k ∘ g) r' (k x) z (Strong.get List.mem_cons_self)
    (Strong.extra P right) size
  exact Strong.pad (result.inlineProof res) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
