import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDispatch
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialCoordinates
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputLow
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputDivision
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOpenRow

/-! # From an actual substitution table hit to the semantic row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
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
open Unread (Output)
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open MP.Witness.Reach.Pure (divSizeSmall divRename)
open Alignment (Address Compressed)
variable {st : Trail.Stage B m}

theorem readBit (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ j i z x y h r w) (small : j ≤ 1)
    (md : Mod Γ M i t u b) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (.ex 11 (payload (divisor (location j α β γ))))) 24)
    (sm : depth (st.view f (.ex 11 (payload (divisor (location j α β γ))))) ≤ 2^245) :
    Pf Γ (Div b v) (2^232-2^228+200) := by
  refine pad (openAccount (d:=2^231-2^228+2^231)
    src sm ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro n' Δ g e y' ny t' st'
  rw [divRename]
  let st₁ := st.push 11
  let f₁ : Fin (m+1) → Fin n' := Fin.cases y' (g ∘ f)
  have rm' : Reg st₁.slots f₁ st₁.reg 4 (g M) :=
    ((show Flag.Register st f 4 M from rm).map g).push y' (by decide)
  have rc' : Reg st₁.slots f₁ st₁.reg 3 (g c) :=
    ((show Flag.Register st f 3 c from rc).map g).push y' (by decide)
  have q : Reg st₁.slots f₁ st₁.reg 11 y' := ⟨.here,rfl,rfl⟩
  exact Known.divide (d:=2^231-2^228) (st:=st₁) (f:=f₁) (A.map e) (md.map e)
    ny (Values.succMap e sc) rc' q (knownModulus rm' (md.map e)
      (knownLocation (addr.map e) small (dz.under e y') (aa.under e y') (bb.under e y'))) t' st'

variable {erase : Bool} {p₀ p₁ : Fin n}

theorem readEntry (A : Base Γ) (table : Alignment.Directory Γ erase insert U T D a p₀ p₁ l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ (if form then 1 else 0) i z x y h r w)
    (md : Mod Γ M i t u b)
    (rl : Reg st.slots f st.reg 2 l) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) 0)
    (sm : depth (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf Γ (Alignment.entry erase insert form U T D a p₀ p₁ z x y) (2^232) := by
  let j := if form then 1 else 0
  have hj : j ≤ 1 := by unfold j;split <;> decide
  let L := st.view f (.lt (location j α β γ) (.var 2))
  let R := st.view f (.ex 11 (payload (divisor (location j α β γ))))
  change Pf Γ (andF L R) 0 at src
  change depth (andF L R) ≤ 2^245 at sm
  have cost : price (andF L R) ≤ Strong.K := by unfold price Strong.K;omega
  rw [depth_and] at sm
  have lit := readBit (j:=j) A sc addr hj md rc rm dz aa bb (src.right cost) (by
    change depth R ≤ 2^245;omega)
  let P := HF.Formula.mem i l
  let inc := Force.addContext Γ P
  have read := (table.map inc).read (addr.map inc) (md.map inc) (AddSeed.get List.mem_cons_self)
    (extra P lit)
  have low : Pf Γ L 24 := src.left cost
  let e := Force.addContext Γ L
  have idx : Pf (L::Γ) P (2^230+600) :=
    Known.low (st:=st) (f:=f) (j:=2) (A.map e) (knownLocation (addr.map e) hj
      (fun {_ _ _} i => dz.here (Force.comp e i)) (fun {_ _ _} i => aa.here (Force.comp e i))
      (fun {_ _ _} i => bb.here (Force.comp e i))) rl (get List.mem_cons_self)
      (by change depth L ≤ 2^245;omega)
  have u := idx.inlineProof low
  have sz := Alignment.entrySize erase insert form U T D a p₀ p₁ z x y
  apply (u.cut read).enlarge _ (by decide)
  change max (max Strong.K (price (P.imp (Alignment.entry erase insert form U T D a p₀ p₁ z x y)))) Strong.K ≤ _
  simp only [price,P,depth,Strong.K]
  omega

theorem read (A : Base Γ) (table : Compressed Γ insert U T D a l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ (if form then 1 else 0) i z x y h r w)
    (md : Mod Γ M i t u b)
    (rl : Reg st.slots f st.reg 2 l) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) 0)
    (sm : depth (st.view f (MatrixEval.Table.row (if form then 1 else 0) α β γ)) ≤ 2^245) :
    Pf Γ (Alignment.row insert form U T D a z x y) (2^232) :=
  readEntry A (Alignment.Directory.plain table a a) sc addr md rl rc rm dz aa bb src sm

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
