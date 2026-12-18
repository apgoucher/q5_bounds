import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonCheck

/-! # The positive matrix table at its final output row

Registers 1 and 0 provide the matrix and witness. The semantic row is
indexed by the matrix, the singleton stack of the witness, and truth.
The address and divisor describe the actual row of this same table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

open Row.MP.Witness.Reach.Pure (Mod Div)
open Row.Rejection.Probe.Logic.Special
open Row.Rejection.Probe.Calc (avoids)

structure Answer (Γ : List (HF.Formula n)) (X x r w L l c M : Fin n) : Prop where
  nw : AddSeed.Pf Γ (number w) 512
  nL : AddSeed.Pf Γ (number L) 512
  nl : AddSeed.Pf Γ (number l) 512
  nc : AddSeed.Pf Γ (number c) 512
  nM : AddSeed.Pf Γ (number M) 512
  sx : Small Γ L x (2^230)
  sr : Small Γ L r (2^230)
  sX : Small Γ L X (2^230)
  sl : Small Γ L l (2^230)
  sc : Small Γ L c (2^230)
  sm : Small Γ L M (2^230)
  live : AddSeed.Pf Γ (.mem c L) 0
  terms : Fits Γ (scan.view (cells X x r w L l c M) testTerms) (2^243)
  forms : Fits Γ (scan.view (cells X x r w L l c M) testFormulas) (2^243)
  hit : ∃ Z b y v i h a u s j B, AddSeed.Pf Γ (number Z) 512 ∧
    AddSeed.Pf Γ (numeralF Z 0) 24 ∧ AddSeed.Pf Γ (number b) 512 ∧
    AddSeed.Pf Γ (numeralF b 1) 24 ∧ AddSeed.Pf Γ (number y) 512 ∧
    AddSeed.Pf Γ (pairF w Z y) 48 ∧ AddSeed.Pf Γ (successor v c) 0 ∧
    Alignment.Address Γ 1 i x y b h a u ∧ Mod Γ M i s j B ∧
    AddSeed.Pf Γ (.mem i l) 0 ∧ Pf Γ (Div B v) (2^243)

theorem Answer.selected (q : Answer Γ X x r w L l c M) (A : Base Γ)
    (nx : AddSeed.Pf Γ (number x) 512) :
    Fits Γ (scan.view (cells X x r w L l c M) success) (2^243+2^224) := by
  obtain ⟨zero,o,y,v,i,h,a,u,s,j,B,nz,oz,no,oo,ny,pr,sv,addr,md,il,dv⟩ := q.hit
  have hit := Counter.write (j:=1) (α:=.var 1) (β:=pair (.var 0) (.lit 0)) (γ:=.lit 1)
    A (scanLimit X x r w L l c M)
    ⟨.there (.there .here),rfl,rfl⟩ ⟨.there .here,rfl,rfl⟩ ⟨.here,rfl,rfl⟩
    q.nl q.nM q.nc q.nL q.live sv (by decide)
    (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nx)
    (.node ny pr (.reg ⟨.there (.there (.there (.there (.there (.there (.there .here)))))),
      rfl,rfl⟩ q.nw) (.lit nz (by decide) oz))
    (.lit no (by decide) oo)
    (show 1 ≠ (11:Nat) by decide) ⟨show 0 ≠ (11:Nat) by decide,trivial⟩ trivial
    addr md il dv
  exact hit.pad (by decide)

theorem Answer.proof (q : Answer Γ X x r w L l c M) (A : Base Γ)
    (nX : AddSeed.Pf Γ (number X) 512) (nx : AddSeed.Pf Γ (number x) 512)
    (nr : AddSeed.Pf Γ (number r) 512) (code : AddSeed.Pf Γ (pairF x r X) 48) :
    Pf Γ (positive X) (2^244) := by
  have endRow := Stage.both (u:=scan) (f:=cells X x r w L l c M)
    (p:=testFormulas) (q:=success) q.forms (q.selected A nx)
  have both := Stage.both (u:=scan) (f:=cells X x r w L l c M)
    (p:=testTerms) (q:=.both testFormulas success) q.terms endRow
  have ok := accept (X:=X) (x:=x) (r:=r) (w:=w) q.sl q.sc q.sm both
  exact pad (found A nX nx nr code q.nw q.nL q.sx q.sr q.sX ok) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
