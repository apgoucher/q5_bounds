import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutputMul

/-! # Reading the multiplication witness of a substitution table -/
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

open private Trail.changeAt from Q5Bounds.Q5.Lower.Frontend.CodeRowTrailFollow
open MP.Witness.Reach.Pure (divRename divSizeSmall)
open MatrixEval.Table (one times)
variable {st : Trail.Stage B m}

private theorem predecessor (A : Base Γ) (eq : Pf Γ (.eq z c) 0)
    (step : Pf Γ (successor w z) 0) (sc : AddSeed.Pf Γ (successor v c) 0) :
    Pf Γ (.eq w v) (2^60) := by
  have j := Trail.changeAt (U:=successor (1 : Fin 2) 0) (f:=fun _ : Fin 1 => v)
    (d:=0) A.eq (of_decide_eq_true rfl) eq
  have u : Pf Γ (successor v z) (0+2^55) := j (sc.enlarge (by decide) le_rfl)
  let P := successor v z
  have q := Flag.samePred (y:=v) (A.map (Force.addContext Γ P))
    (extra P (pad step (by decide))) (get List.mem_cons_self)
  exact pad (q.inlineProof u) (by decide)

private theorem finish (A : Base Γ) (md : Mod Γ M i t u b) (ny : AddSeed.Pf Γ (number y) 0)
    (pr : Pf Γ (prodF y x w) 0) (step : Pf Γ (successor w z) 0)
    (eq : Pf Γ (.eq z c) 0) (sc : AddSeed.Pf Γ (successor v c) 0)
    (xb : Pf Γ (.eq x b) d) : Pf Γ (Div b v) (d+2^222) := by
  have h := predecessor A eq step sc
  have prod := shiftProduct A pr (Order.AtRank.refl (by decide) A.eq y) xb h
  let T := prodF y b v
  let e := Force.addContext Γ T
  have div := Alignment.toDiv (A.map e) (md.map e)
    (AddSeed.pad (Values.num e ny) (by decide)) (AddSeed.get List.mem_cons_self)
  exact pad (div.inlineProof prod) (by omega)

def payload (α : E) := P.eq (.var 3) (MatrixEval.Table.plus (times (.var 11) α) one)

theorem Known.divide (A : Base Γ) (md : Mod Γ M i t u b) (ny : AddSeed.Pf Γ (number y) 0)
    (sc : AddSeed.Pf Γ (successor v c) 0) (rc : Reg st.slots f st.reg 3 c)
    (ry : Reg st.slots f st.reg 11 y)
    (a : Known Γ st.slots f st.reg α b d)
    (h : Pf Γ (st.view f (payload α)) 0) (sm : depth (st.view f (payload α)) ≤ 2^245) :
    Pf Γ (Div b v) (d+2^231) := by
  let N := (Div b v).imp .bot
  let e := Force.addContext Γ N
  have bad : Pf (N::Γ) .bot (d+2^222+1+2^229+2^230) := by
    obtain ⟨j,rj,zj⟩ := rc
    refine Calc.readTest (s:=st) (a:=MatrixEval.Table.plus (times (.var 11) α) one)
      (f:=f) (A.map e) 3 j rj zj (extra N h) sm le_rfl ?_
    intro k Θ g j x' z eq src small
    let ext := Force.comp e j
    let f' : Fin (m + 1) → Fin k := Fin.cases x' (g ∘ f)
    refine Flag.Read.factor (s:=st.slots.bind) (f:=f') (ρ:=wks st.reg)
      (b:=α) (z:=z) (A.map ext) (ry.push g x') src small ?_
    intro m Δ l p C n' s' v' τ y' w keep pr step mul size
    let i := Force.comp ext p
    have a' := a i (A.map i) s' v' τ y' (fun r => keep (r.push g x')) mul size
    have div := finish (A.map i) (md.map i) (Values.num i ny) pr step
      (carry p eq) (Values.succMap p (Values.succMap ext sc)) a'
    have neg := carry (Force.comp j p) (get (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N at neg
    rw [rename,divRename] at neg
    exact Strong.pad (ap neg div) (by omega)
  apply bad.impI.classical.enlarge _ (by omega)
  have := divSizeSmall b v
  simp only [N,price,depth,Strong.K]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
