import Q5Bounds.Q5.Lower.Frontend.CodeRowRejectPremises

/-! # The local test inside the compiled rejection report

The ten slots come from the input, the two search binders and the
seven positions introduced by the path and line binders. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y i j u v a b c k l z p q r s t w o L Z X D M h : Fin n}

open private LaverWA0.SetArithmetic.noSlots from Q5Bounds.Theory.Arithmetic

def pack (v k h i M D l L Z X : Fin n) : Fin 10 → Fin n :=
  Fin.cases v (Fin.cases k (Fin.cases h (Fin.cases i (Fin.cases M
    (Fin.cases D (Fin.cases l (three L Z X)))))))

theorem packMap (f : Fin n → Fin m) (v k h i M D l L Z X : Fin n) :
    f ∘ pack v k h i M D l L Z X =
    pack (f v) (f k) (f h) (f i) (f M) (f D) (f l) (f L) (f Z) (f X) := by
  funext p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  refine Fin.cases rfl (fun p => ?_) p
  exact congrFun (SetArithmetic.three_map f L Z X) p

def indices := assign (assign (assign (assign (assign
    (assign (assign MatrixEval.registers 2) 3) 4) 5) 6) 7) 8

def payload (p : P) : HF.Formula 10 :=
  compiled LaverWA0.SetArithmetic.noSlots.bind.bind.bind.bind.bind.bind.bind.bind.bind.bind
    (shift (shift (shift (shift (shift (shift (shift top))))))) indices p

def bad (p : P) (L Z X l D M i h k v : Fin n) :=
  rename (pack v k h i M D l L Z X) (payload p)

theorem badMap (f : Fin n → Fin m) (p : P) (L Z X l D M i h k v : Fin n) :
    rename f (bad p L Z X l D M i h k v) =
      bad p (f L) (f Z) (f X) (f l) (f D) (f M) (f i) (f h) (f k) (f v) := by
  rw [bad,Line.rename_comp,packMap,bad]

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
