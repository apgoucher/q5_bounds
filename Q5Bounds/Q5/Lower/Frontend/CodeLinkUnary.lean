import Q5Bounds.Q5.Lower.Frontend.CodeLinkDecode

/-! # One pure set-language setup sequent with the original input -/
noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Line (read)
open Line.Ground (old)
open VonNeumannArithmetic (ex)
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private actual from Q5Bounds.Q5.Lower.Frontend.CodeLinkDecode

private theorem block {F : Ctx} (n : Nat) {a b : Form (ScopeTransfer.slots n ++ F)}
    {i : Nat} (c : Convert a b i) : Convert (guardedEx F n a) (guardedEx F n b) (i+n) := by
  induction n generalizing i with
  | zero => exact c
  | succ n ih =>
    have h := ih c.binder
    rw [show i+1+n = i+(n+1) by omega] at h
    exact h

private def extendFields {F : Ctx} {n : Nat} (v : Fin n → Raw F) : Fin (n+1) → Raw (.raw :: F) :=
  Fin.cases top (old ∘ v)

private theorem readEx {F : Ctx} {n : Nat} (p : HF.Formula (n+1)) (v : Fin n → Raw F) :
    read (ex p) v = quantified (read p (extendFields v)) :=
  congrArg (fun w : Form F => w.imp .falsum) (Line.Ground.readAll (.imp p .bot) v)

def input : Fin 1 → Raw base := fun _ => name (.there (.there .here))

private theorem actual_eq : extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (extendFields (input))))))))))) = actual := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · unfold actual args
    rw [Fin.snoc_last]
    rfl
  · unfold actual args
    rw [Fin.snoc_castSucc]
    repeat' first | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i
    all_goals rfl

private theorem shape (p : HF.Formula 12) :
    read (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex p))))))))))) input =
      guardedEx base 11 (read p actual) := by
  simp only [readEx,actual_eq]
  rfl

def goal := read requestF input

theorem decode : Convert goal witnesses 21 := by
  unfold goal requestF
  rw [shape]
  exact block (F:=base) 11 fieldsAgree

end Q5Bounds.Frontend.CodeInduction.ForcedFinish.Link
end
