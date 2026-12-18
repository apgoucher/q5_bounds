import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomLawSlot
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeGuard
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEntry
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleCompare

/-! # Reading the offsets in the variable test

A finite chain of successor equations for d supplies a graph for d+k
with the original endpoint. This applies to the small literal offsets
0, 1, and 3 irrespective of the value of d in the model.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open DecoderArithmetic.Values (num succMap)
open MatrixEval.RejectPath
variable {x₁ y₁ x₂ y₂ d₁ d₂ d₃ : Fin n}

namespace Offset
open private DecoderArithmetic.Unpair.plusDepth
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open private Line.rename_plus from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

inductive Steps (Γ : List (HF.Formula n)) (x : Fin n) : Fin n → Nat → Prop where
  | zero : AddSeed.Pf Γ (number x) 512 → Steps Γ x x 0
  | next {y z : Fin n} {j : Nat} : Steps Γ x y j → AddSeed.Pf Γ (successor y z) 0 → Steps Γ x z (j+1)

theorem Steps.map (a : Steps Γ x y j) (i : Force.extend g Γ Θ) :
    Steps Θ (g x) (g y) j := by
  induction a with
  | zero h => exact .zero (num i h)
  | next _ s ih => exact .next ih (succMap i s)

theorem Steps.sum (a : Steps Γ x y j) (A : Base Γ) (hj : j ≤ 3)
    (lab : AddSeed.Pf Γ (numeralF z j) 24) :
    AddSeed.Pf Γ (plus x z y) (2000*j+4098) := by
  induction j generalizing n with
  | zero => cases a with | zero nx => exact DecoderArithmetic.Unpair.sumZero A.facts.data.basis.env (AddSeed.pad nx (by decide)) (by rw [numeralF] at lab;exact lab)
  | succ j ih =>
    let w := y
    obtain ⟨yc,b,sw⟩ : ∃ yc, Steps Γ x yc j ∧ AddSeed.Pf Γ (successor yc y) 0 := by
      cases a with | next b s => exact ⟨_,b,s⟩
    let P := andF (numeralF 0 j) (successor 0 z.succ)
    let Δ := P :: Γ.map (rename Fin.succ)
    let e := DecoderArithmetic.Values.bind Γ P
    have a : AddSeed.Pf Δ P 0 := AddSeed.get List.mem_cons_self
    have c := Probe.literalSizeAll z (j+1)
    rw [numeralF,depth_ex] at c
    have small : price P ≤ AddSeed.K := DecoderArithmetic.Values.fit (by unfold P;omega)
    have prev := ih (b.map e) (A.map e) (by omega) (a.left small)
    let Q := plus x.succ 0 yc.succ
    let b' := Force.addContext Δ Q
    have nxt := DecoderArithmetic.Unpair.advanceSum (x:=x.succ) (i:=0) (z:=yc.succ) (j:=z.succ) (v:=w.succ)
      ((A.map e).map b').facts.data (AddSeed.get List.mem_cons_self)
      (AddSeed.extra _ (a.right small)) (AddSeed.pad (AddSeed.extra _ (succMap e sw)) (by decide))
    have u := nxt.inlineProof prev
    rw [numeralF] at lab
    have v := lab.exE (p:=P) (q:=plus x z w) (e:=2000*j+4098+1320) (by rw [Line.rename_plus]; exact u)
      (DecoderArithmetic.Values.room (by rw [depth_ex];unfold P;omega))
      (by rw [price,DecoderArithmetic.Unpair.plusDepth];decide)
    exact AddSeed.pad v (by omega)

theorem withTree {j a : Nat} (A : Base Γ) (h : Tree Γ st.slots ρ st.reg α x a)
    (e : Steps Γ x y j) (ny : AddSeed.Pf Γ (number y) 512) (hj : j ≤ 3)
    (sm : depth Q ≤ 2^245)
    (go : ∀ {o} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}, Force.extend g Γ Θ →
      Tree Θ st.slots (g ∘ ρ) st.reg (MatrixEval.Table.plus α (.lit j)) (g y) (a+1) →
      Pf Θ (rename g Q) d) : Pf Γ Q (d+20000) := by
  refine pad (chooseLabel (d:=2000*j+4098+d) A (by omega : j ≤ 31) sm ?_) (by omega)
  intro o Θ g i z nz lab
  have r := (e.map i).sum (A.map i) hj (AddSeed.pad lab (by decide))
  let P := plus (g x) z (g y)
  let w := Force.addContext Θ P
  let t := Force.comp i w
  have l : Tree (P::Θ) st.slots (g ∘ ρ) st.reg (.lit j) z a :=
    .lit (AddSeed.pad (AddSeed.extra P nz) (by decide)) (by omega)
      (AddSeed.pad (AddSeed.extra P lab) (by decide))
  have v := go t (Tree.add (num t ny) (AddSeed.get List.mem_cons_self) (h.map t) l)
  exact v.inlineProof (r.enlarge (by decide) le_rfl)

end Offset
namespace Offset

open private Probe.Logic.Special.Counter.knownTree Probe.Logic.Special.Counter.amount
  from Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard
open MatrixEval.Limited (wks)
open SetArithmetic (two)

theorem readEqual (A : Base Γ)
    (left : Tree Γ st.slots ρ st.reg (.var j) x 3)
    (right : Tree Γ st.slots ρ st.reg β y 4)
    (h : Pf Γ (st.view ρ (.eq (.var j) β)) 0)
    (s : depth (st.view ρ (.eq (.var j) β)) ≤ 2^245) :
    Pf Γ (.eq x y) (2^233) := by
  let N := (HF.Formula.eq x y).imp .bot
  let i := Force.addContext Γ N
  cases left with | reg reg _ =>
  obtain ⟨a,ra,xa⟩ := reg
  have bad : Pf (N::Γ) .bot (2^231+2^230) := by
    refine Probe.Calc.readTest (s:=st) (f:=ρ) (A.map i) j a ra xa (extra _ h) s le_rfl ?_
    intro m' Δ g e t z zu gr sz
    let u := Force.comp i e
    let F : Fin (m+1) → Fin m' := Fin.cases t (g ∘ ρ)
    have eq := Probe.Logic.Special.Counter.knownTree right u (A.map u)
      st.slots.bind F (wks st.reg) z
      (fun r => r.push g t) gr sz
    have E := (A.map u).eq
    have res := Order.AtRank.trans (by decide) E (Order.AtRank.symm (by decide) E zu) eq
    have no : Pf Δ ((HF.Formula.eq (g x) (g y)).imp .bot) 0 := carry e (get List.mem_cons_self)
    exact pad (ap no res) (by unfold Probe.Logic.Special.Counter.amount;decide)
  exact bad.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

theorem moveNext (A : Base Γ) (step : Pf Γ (successor x y) 0)
    (eq : Pf Γ (.eq z y) (2^233)) : Pf Γ (successor x z) (2^233+280) := by
  have a : Order.AtRank.Agree Strong.K Γ (two x y) (two x z) (2^233+10) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)
    · exact ⟨pad (Order.AtRank.refl (by decide) A.eq _) (by decide),pad
        (Order.AtRank.refl (by decide) A.eq _) (by decide)⟩
    exact ⟨pad (Order.AtRank.symm (by decide) A.eq eq) (by decide),pad eq (by decide)⟩
  have t := Order.AtRank.congr A.eq (successor 0 1)
    (of_decide_eq_true rfl) _ _ a (by decide)
  exact pad (ap t step) (by decide)

def near (k : Bool) : E := MatrixEval.Table.plus
  (MatrixEval.Table.plus (.var 16) (.lit (if k then 1 else 0))) (.lit 1)

def farEnd : E := MatrixEval.Table.plus (.var 16) (.lit 3)
end Offset

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
