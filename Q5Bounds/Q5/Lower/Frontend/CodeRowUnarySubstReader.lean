import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstCompressed
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialReader
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableLiteral

/-! # Reading any of the five substitution fields

A successful bounded lookup gives both an address below the table
length and divisibility of the coded product. The label is compared
by numeral identity, so this read covers labels 2, 3 and 4 as well.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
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
open Logic.Special.Counter (Known Coordinate location divisor payload openAccount knownModulus literalIdentity)
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open MP.Witness.Reach.Pure (divSizeSmall divRename)
open Logic.Special.Alignment (Address)
open Row.Unary.Subst.Finite (field fieldBound Compressed)
variable {W : Fin n}
variable {st : Trail.Stage B m}

private theorem labelAt (r : Pf Γ (numeralF x j) 24) (small : j ≤ 4) :
    Known Γ s f ρ (.lit j) x (2^226) := by
  intro n' Δ g e A C m' u v τ z _ H _
  let P := numeralF z j
  let Q := numeralF (g x) j
  let a := Force.comp (Force.addContext Δ P) (Force.addContext (P::Δ) Q)
  have lhs := openLiteral (s:=u) (f:=v) (ρ:=τ) (x:=z) A j (by omega) H
  have rhs := carry e r
  rw [Line.rename_num] at rhs
  have mid := literalIdentity (x:=z) (y:=g x) (j:=j) (A.map a) (by omega)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  have v := mid.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  exact pad ((v.inlineProof (extra P rhs)).inlineProof lhs) (by omega)

theorem knownLocation (q : Address Γ j i z a b h r w) (small : j ≤ 4)
    (dz : Known Γ s f ρ α z (2^229)) (aa : Known Γ s f ρ β a (2^229))
    (bb : Known Γ s f ρ γ b (2^229)) :
    Known Γ s f ρ (location j α β γ) i (2^230) := by
  exact Known.pad (e:=2^230) (Known.pair (labelAt q.label small)
    (Known.pair dz (Known.pair aa bb q.inner) q.middle) q.outer) (by decide)

theorem readBit (A : Base Γ) (sc : AddSeed.Pf Γ (successor v c) 0)
    (addr : Address Γ j i z x y h r w) (small : j ≤ 4)
    (md : Mod Γ M i t u b) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (.ex 11 (Logic.Special.Counter.payload (divisor (location j α β γ))))) 24)
    (sm : depth (st.view f (.ex 11 (Logic.Special.Counter.payload (divisor (location j α β γ))))) ≤ 2^245) :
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

theorem readEntry (A : Base Γ) (table : Compressed Γ U T D a W l M v)
    (sc : AddSeed.Pf Γ (successor v c) 0)
    (hj : j ≤ 4) (addr : Address Γ j i z x y h r w)
    (md : Mod Γ M i t u b)
    (rl : Reg st.slots f st.reg 2 l) (rc : Reg st.slots f st.reg 3 c)
    (rm : Reg st.slots f st.reg 4 M)
    (dz : Coordinate Γ st f α z) (aa : Coordinate Γ st f β x) (bb : Coordinate Γ st f γ y)
    (src : Pf Γ (st.view f (MatrixEval.Table.row j α β γ)) 0)
    (sm : depth (st.view f (MatrixEval.Table.row j α β γ)) ≤ 2^245) :
    Pf Γ (field j U T D a W z x y) (2^232) := by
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
  have read := (table.map inc).read hj (addr.map inc) (md.map inc) (AddSeed.get List.mem_cons_self)
    (extra P lit)
  have low : Pf Γ L 24 := src.left cost
  let e := Force.addContext Γ L
  have idx : Pf (L::Γ) P (2^230+600) :=
    Known.low (st:=st) (f:=f) (j:=2) (A.map e) (knownLocation (addr.map e) hj
      (fun {_ _ _} i => dz.here (Force.comp e i)) (fun {_ _ _} i => aa.here (Force.comp e i))
      (fun {_ _ _} i => bb.here (Force.comp e i))) rl (get List.mem_cons_self)
      (by change depth L ≤ 2^245;omega)
  have u := idx.inlineProof low
  have sz := fieldBound j U T D a W z x y
  apply (u.cut read).enlarge _ (by decide)
  change max (max Strong.K (price (P.imp (field j U T D a W z x y)))) Strong.K ≤ _
  simp only [price,P,depth,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter.Sub
end
