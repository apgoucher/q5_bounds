import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialReader
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryCompressed

/-! # Reading a unary comparison bit in a bounded scan

The index test supplies the length bound and the quotient supplies
divisibility. Both are needed to recover the semantic row.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf pad get extra carry fit ap)
open SetArithmetic (Slots rename three)
open GraphKit (depth depth_ex depth_rename depth_and)
open MatrixEval (Arg E P)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Mod Div)
open Calc (test openRegister openLiteral)
open Flag.Read (Reg)
open Logic.Special.Counter (Coordinate readBit Known knownLocation location payload divisor)
open Logic.Special.Alignment (Address)
open Row.Unary.Alignment (scannedRow scannedRowSize)
open Row.Unary.Alignment.Finite (Compressed)
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {head form : Bool}

variable {st : Trail.Stage B m}

theorem readEntry (A : Base Γ) (table : Compressed Γ head U T D a l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ (if form then 1 else 0) i z x y h r w)
    (md : Mod Γ M i t u b)
    (rl : Reg st.slots f st.reg 2 l) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) 0)
    (sm : depth (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf Γ (scannedRow head form U T D a z x y) (2^232) := by
  let j := if form then 1 else 0
  have hj : j ≤ 1 := by unfold j;split <;> decide
  let L := st.view f (.lt (location j α β γ) (.var 2))
  let R := st.view f (.ex 11 (Logic.Special.Counter.payload (divisor (location j α β γ))))
  change Pf Γ (andF L R) 0 at src
  change depth (andF L R) ≤ 2^245 at sm
  have cost : price (andF L R) ≤ Strong.K := by unfold price Strong.K;omega
  rw [depth_and] at sm
  have lit := readBit (j:=j) A sc addr hj md rc rm dz aa bb (src.right cost) (by
    change depth R ≤ 2^245;omega)
  let P := HF.Formula.mem i l
  let inc := Force.addContext Γ P
  have read := (table.map inc).read (form:=form) (addr.map inc) (md.map inc) (AddSeed.get List.mem_cons_self)
    (extra P lit)
  have low : Pf Γ L 24 := src.left cost
  let e := Force.addContext Γ L
  have idx : Pf (L::Γ) P (2^230+600) :=
    Known.low (st:=st) (f:=f) (j:=2) (A.map e) (knownLocation (addr.map e) hj
      (fun {_ _ _} i => dz.here (Force.comp e i)) (fun {_ _ _} i => aa.here (Force.comp e i))
      (fun {_ _ _} i => bb.here (Force.comp e i))) rl (get List.mem_cons_self)
      (by change depth L ≤ 2^245;omega)
  have u := idx.inlineProof low
  have sz := scannedRowSize head form U T D a z x y
  apply (u.cut read).enlarge _ (by decide)
  change max (max Strong.K (price (P.imp (scannedRow head form U T D a z x y)))) Strong.K ≤ _
  simp only [price,P,depth,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
