import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSearch

/-! # Global search from the marked root and the row callback -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

theorem tableMap (f : Fin n → Fin m) (L Z X l D M : Fin n) :
    f ∘ table L Z X l D M = table (f L) (f Z) (f X) (f l) (f D) (f M) := by
  funext b
  refine Fin.cases rfl (fun b => ?_) b
  refine Fin.cases rfl (fun b => ?_) b
  refine Fin.cases rfl (fun b => ?_) b
  exact congrFun (SetArithmetic.three_map f L Z X) b

/-- Only the marked-row deduction needs to be open under weakening. The
other witnesses live in the initial context. -/
def Follow (Γ : List (HF.Formula n)) (p : P) (L Z X l D M : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i, Small Δ (g L) i 0 →
    Pf Δ (mark (g L) (g Z) (g X) (g l) (g D) (g M) i) 0 →
    Fits Δ (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i) d

theorem every (t : Follow Γ p L Z X l D M d) :
    Fits Γ (path.view (table L Z X l D M) (.all 5 (.imp (flag 5) (MatrixEval.RejectPath.step p)))) (d+10) := by
  apply Stage.check (onPath L Z X l D M)
  rw [tableMap]
  apply Stage.arrow
  let a := Probe.ltAt 0 L.succ
  let b := mark L.succ Z.succ X.succ l.succ D.succ M.succ 0
  have g := Force.comp (Strong.bind Γ (number 0)) (Force.comp
    (Force.addContext _ a) (Force.addContext _ b))
  exact t g 0 ⟨get (.tail _ (.tail _ List.mem_cons_self)), get (.tail _ List.mem_cons_self)⟩
    (get List.mem_cons_self)

theorem run (nz : Pf Γ (number Z) d) (nl : Pf Γ (number L) d)
    (sl : Small Γ L l d) (sd : Small Γ L D d) (sm : Small Γ L M d)
    (sr : Small Γ L r d) (sb : Small Γ L b₀ d)
    (pair : Pf Γ (origin pairTest L Z X l D M r b₀) d)
    (hit : Pf Γ (origin (flag 5) L Z X l D M r b₀) d)
    (t : Follow Γ p L Z X l D M e)
    (bound : depth (Line.searchF (report p)) ≤ 2^245) :
    Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (max d e + 420) := by
  let w := P.both (.all 5 (.imp (flag 5) (MatrixEval.RejectPath.step p))) initialTest
  have a := Stage.both (every t) (matchRoot sr sb pair hit)
  have g := start L Z X
  have h := Stage.pick (j:=4) (p:=w) ((g.push l 2).push D 3) sm a
  have k := Stage.pick (j:=3) (p:=.ex 4 w) (g.push l 2) sd h
  have v := Stage.pick (j:=2) (p:=.ex 3 (.ex 4 w)) g sl k
  have y := search nz nl v
  exact pad (y (by rw [depth_rename]; exact bound)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
