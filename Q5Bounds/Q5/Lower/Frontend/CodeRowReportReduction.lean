import Q5Bounds.Q5.Lower.Frontend.CodeRowReportActual

/-! # Reduction of the registered tag report to a marked-path search

The scanner needs the input and its root, a path to the specified
node, the three fields of that node and a local failure certificate.
The local certificate is uniform in the limit and in the path table.
In particular the scanner chooses those numbers after opening the
root and the path.
-/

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

open DecoderArithmetic
open AddSeed (Pf get ap extra pad K)
open Values (carry room fit)
open Source.Forcing.Arithmetic.Test (numeralF)
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open MP.Witness.Reach (Base)

structure LineData (Γ : List (HF.Formula n)) (X r r' i h k v : Fin n) : Prop where
  input : Pf Γ (number X) 0
  root : Pf Γ (number r) 0
  inputPair : Pf Γ (pairAt Line.requestRoot X r) 0
  matchRoot : Pf Γ (.eq r' r) 0
  node : Pf Γ (number i) 0
  path : Pf Γ (pairAt reach r' i) 0
  head : Pf Γ (number h) 0
  label : Pf Γ (number k) 0
  payload : Pf Γ (number v) 0
  fields : Pf Γ (Recognize.shape i h k v) 0

theorem actualLine : LineData (premises MP.laws) 0 1 2 3 4 5 6 := by
  have c (p) (hp : p ∈ facts) : Pf (premises MP.laws) p 0 := get (List.mem_append_left _ hp)
  constructor
  · exact c _ (List.mem_cons_self)
  · exact c _ (List.Mem.tail _ (List.mem_cons_self))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))
  · exact c _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))

def Failure (p : P) (Γ : List (HF.Formula n)) (X i h k v : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ L Z l D M,
      Strong.Pf Δ (bad p L Z (g X) l D M (g i) (g h) (g k) (g v)) d

def Scan (p : P) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {X r r' i h k v : Fin n},
    Base Γ → LineData Γ X r r' i h k v →
    Failure p Γ X i h k v (2^222) →
    depth (Line.searchF (report p)) ≤ 2^245 →
    Strong.Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2^245)

theorem fromScan (a : Scan badTag) : TagReport MP.laws := by
  refine a actualBase actualLine (fun j => localHit j) ?_
  exact (localTag.inReport.chain outer).search.mono.trans searchSmall

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
