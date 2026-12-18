import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairTo
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedNest
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailProof

/-! # An operand of the bounded graph compiler

Keep the proof of the strict bound with the output graph. It is then
available both for the binder that names the output and for computing
the bound of its parent. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_ex depth_rename)
open MatrixEval (Arg E shift)
open MatrixEval.Limited (bound wks top prev graph exLt cap)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open Search.Reflection (valueAt)
open MP.Witness.Reach (Base)
open Trail (Fits)
open private Search.Reflection.reindex from Q5Bounds.Q5.Lower.Frontend.CodeSearchTermRename
open private LaverWA0.SetArithmetic.Slots.up from Q5Bounds.Theory.Arithmetic
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
local notation "S" => ArithmeticPath.canonical
variable {B : SortContext sig} {n m d e : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z : Fin n} {a b : E}

def test (s : Slots B [] m) (f : Fin m → Fin n) (p : MatrixEval.Limited.Form B) :=
  rename f (SetArithmetic.formula S s p)

def ceiling (s : Slots B [] m) (f : Fin m → Fin n) (t : Arg B) :=
  valueAt (Search.Reflection.reindex s f).up 0 t

theorem ignore (s : Slots B [] m) (f : Fin m → Fin n) (x : Fin n) (a : Arg B) :
    ceiling s.bind (Fin.cases x f) (shift a) = ceiling s f a :=
  Cap.shifted _ _ (fun _ => rfl) _ a

private theorem numShift (i : Nat) :
    MatrixEval.Limited.numeral (B:=N::B) i = shift (MatrixEval.Limited.numeral (B:=B) i) := by
  induction i with
  | zero => rfl
  | succ i h =>
    rw [MatrixEval.Limited.numeral,h,MatrixEval.Limited.numeral.eq_2]
    rfl

theorem slide (ρ : Nat → Arg B) (a : E) :
    bound (wks ρ) a = shift (bound ρ a) := by
  induction a with
  | var => rfl
  | lit i =>
    rw [bound,bound,numShift (B:=B)]
    rfl
  | bin o a b l r =>
    rw [bound,bound,l,r]
    rfl

structure Value (Γ : List (HF.Formula n)) (s : Slots B [] m) (f : Fin m → Fin n)
    (ρ : Nat → Arg B) (a : E) (x : Fin n) (d : Nat) : Prop where
  num : Pf Γ (number x) 512
  size : depth (ceiling s f (bound ρ a)) ≤ 1800
  guard : Pf Γ (ltGraph x (ceiling s f (bound ρ a))) d
  body : Fits Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top a)) d

theorem introBound {t : Arg B} {p : MatrixEval.Limited.Form (N::B)}
    (nx : Pf Γ (number x) 512)
    (l : Pf Γ (ltGraph x (ceiling s f t)) d)
    (h : Fits Γ (test s.bind (Fin.cases x f) p) e) :
    Fits Γ (test s f (exLt t p)) (max 512 (max d e+24)+36) := by
  let q := SetArithmetic.formula S s.bind (RawEndpoint.lt top (shift t))
  change Fits Γ (rename f (ex (andF (number 0) (andF q (SetArithmetic.formula S s.bind p))))) _
  rw [Line.rename_ex]
  apply Fits.some (d:=max 512 (max d e+24)+24) x
  have w : atSlot x ∘ Fin.cases 0 (Fin.succ ∘ f) = Fin.cases x f :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [Line.rename_comp,w,Line.rename_and,Line.rename_number,Line.rename_and]
  have u : rename (Fin.cases x f) q = ltGraph x (ceiling s f t) := by
    unfold q
    rw [MatrixEval.Limited.top,Cap.formulaLt,ltGraphMap,Cap.mapped]
    exact congrArg (ltGraph x) (ignore s f x t)
  rw [u]
  exact (Trail.done (nx.enlarge (by decide) le_rfl)).and
    ((Trail.done (l.enlarge (by decide) le_rfl)).and h)

theorem Value.into {p : MatrixEval.Limited.Form (N::B)} (v : Value Γ s f ρ a x d)
    (h : Fits Γ (test s.bind (Fin.cases x f) p) e) :
    Fits Γ (test s f (exLt (bound ρ a) ((graph (wks ρ) top a).conj p)))
      (max 512 (max d (max d e + 24)+24)+36) :=
  introBound v.num v.guard (v.body.and h)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Calc
end
