import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagReadValue
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleCompare
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagValueTest
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailFollow

/-! # Recovering the product from the flag equality

The comparator can return two auxiliary numbers different from the
register in the syntax. Substitute their equality into the native test
before reading the graph. The graph reader then has only the three
input registers and the actual output to account for.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open GraphKit (depth)
open MP.Witness.Reach (Base)
open Strong (Pf pad carry extra get)
open Probe.Calc (test readTest)
open Read (Reg)
open Item1SchemaChallenge (sig)
open YesMetaZFC.Logic FirstOrder
open SetArithmetic (rename Slots three)
open MatrixEval (Arg E)
open MatrixEval.Limited (wks graph)
open private Trail.changeAt from Q5Bounds.Q5.Lower.Frontend.CodeRowTrailFollow
open private Line.rename_ex Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)}
    {B : SortContext sig} {s : Trail.Stage B m} {f : Fin m → Fin n} {k : Nat}
    {a D M q z : Fin n}

private theorem moved (g : Fin n → Fin m) (a M q D : Fin n) :
    rename g ((value a M q D).imp .bot) =
      (value (g a) (g M) (g q) (g D)).imp .bot := by
  rw [rename,value,Line.rename_ex,Line.rename_and,resultMap]
  rfl

private theorem rejectOutput (A : Base Γ) (eq : Pf Γ (.eq z D) 0)
    (no : Pf Γ ((value a M q D).imp .bot) 0) :
    Pf Γ ((value a M q z).imp .bot) (0+2^55) := by
  let T := (value (1 : Fin 4) 2 3 0).imp .bot
  have sm : depth T ≤ 2^50 := by
    have h := valueSize (1 : Fin 4) 2 3 0
    rw [show T = (value 1 2 3 0).imp .bot from rfl,depth,depth]; omega
  have h := Trail.changeAt (d:=0) (f:=three a M q) A.eq sm eq
  unfold T at h
  rw [moved,moved] at h
  exact h no

open MatrixEval.Table (plus times one) in
private def rhs (k : Nat) : E :=
  plus (times (.var 11) (plus (times (.var 4) (plus (index k) one)) one)) one

theorem readProduct (A : Base Γ) (r : Trail.Prepared s)
    (u : Register s f k a) (v : Register s f 3 D)
    (p : Register s f 4 M) (w : Register s f 11 q)
    (h : Pf Γ (s.view f (equality k)) 48) : Pf Γ (value a M q D) (2^232) := by
  have sm : depth (s.view f (equality k)) ≤ 2^245 :=
    (equalitySize r f k).trans (by decide)
  let P := (value a M q D).imp .bot
  let T := s.view f (equality k)
  have i := Force.addContext Γ P
  have j := Force.addContext (P :: Γ) T
  have inc := Force.comp i j
  have no : Pf (T :: P :: Γ) P 0 := get (.tail _ List.mem_cons_self)
  have bad : Pf (T :: P :: Γ) .bot (2^231+2^229+(0+2^55)+2^230) := by
    obtain ⟨b,hb,hd⟩ := v
    refine readTest (s:=s) (f:=f) (a:=rhs k) (A.map inc) 3 b hb hd
      (get List.mem_cons_self) sm le_rfl ?_
    intro l Δ g e x z eq t st
    have neg := carry e no
    rw [show P = (value a M q D).imp .bot from rfl,moved] at neg
    have A' := A.map (Force.comp inc e)
    have clash := rejectOutput A' eq neg
    let U := (value (g a) (g M) (g q) z).imp .bot
    have ra : Reg s.slots f s.reg k a := u
    have rm : Reg s.slots f s.reg 4 M := p
    have rq : Reg s.slots f s.reg 11 q := w
    have q' := readValueGraph (A'.map (Force.addContext Δ U)) s.slots.bind (Fin.cases x (g ∘ f))
      (wks s.reg) (ra.push g x) (rm.push g x) (rq.push g x)
      (extra U t) st (get List.mem_cons_self)
    exact q'.inlineProof clash
  apply (bad.inlineProof (extra P h)).impI.classical.enlarge _ (by decide)
  have sz := valueSize a M q D
  simp only [P,price,depth,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
