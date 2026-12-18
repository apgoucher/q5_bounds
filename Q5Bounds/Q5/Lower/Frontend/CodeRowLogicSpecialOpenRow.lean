import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialOutput
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagCompare

/-! # Opening the bounded quotient register of a table test -/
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
open private Line.rename_prod Line.rename_ex Line.rename_and Line.rename_num Line.rename_pair Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d e j k : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a r i h w v U T D M q l L c b u t : Fin n} {p : HF.Formula n}
  {α β γ : E} {insert form : Bool}

open MatrixEval.Limited (assign)
open MatrixEval (shift)
variable {st : Trail.Stage B m}
private theorem shape (st : Trail.Stage B m) (f : Fin m → Fin n) (a : P) :
    st.view f (.ex 11 a) = ex (andF (number 0)
      (andF (st.below (Fin.succ ∘ f) 0)
      ((st.push 11).view (Fin.cases 0 (Fin.succ ∘ f)) a))) := by
  let g := SetArithmetic.formula ArithmeticPath.canonical st.slots.bind
    (RawEndpoint.lt top (shift st.lim))
  let t := compiled st.slots.bind (shift st.lim) (assign st.reg 11) a
  change rename f (ex (andF (number 0) (andF g t))) = _
  rw [Line.rename_ex,Line.rename_and,Line.rename_number,Line.rename_and]
  rfl

theorem openAccount {a : P}
    (src : Pf Γ (st.view f (.ex 11 a)) 24)
    (sm : depth (st.view f (.ex 11 a)) ≤ 2^245)
    (sq : depth p ≤ 4000)
    (body : ∀ {k : Nat} {Δ : List (HF.Formula k)} {g : Fin n → Fin k}, Force.extend g Γ Δ →
      ∀ y, AddSeed.Pf Δ (number y) 0 →
        Pf Δ ((st.push 11).view (Fin.cases y (g ∘ f)) a) 0 →
        depth ((st.push 11).view (Fin.cases y (g ∘ f)) a) ≤ 2^245 → Pf Δ (rename g p) d) :
    Pf Γ p (d+200) := by
  rw [shape] at src sm
  let N := number (0 : Fin (n+1))
  let L := st.below (Fin.succ ∘ f) 0
  let V := (st.push 11).view (Fin.cases (0 : Fin (n+1)) (Fin.succ ∘ f)) a
  let R := andF N (andF L V)
  let Θ := R :: Γ.map (rename Fin.succ)
  let e := Force.comp (Strong.bind Γ R) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N::Θ) V))
  have h : Pf Θ R 0 := get List.mem_cons_self
  change depth (ex R) ≤ 2^245 at sm
  have s := sm
  rw [depth_ex] at s
  have rc : price R ≤ Strong.K := by unfold price Strong.K;omega
  have k : depth (andF L V) ≤ 2^245 := by
    change depth (andF N (andF L V)) + _ ≤ _ at s
    rw [depth_and] at s
    omega
  have z : depth V ≤ 2^245 := by rw [depth_and] at k; omega
  have out := body e 0 (AddSeed.get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) z
  have b := (out.inlineProof (extra N ((h.right rc).right
    (show price (andF L V) ≤ Strong.K by unfold price Strong.K;omega)))).inlineProof (h.left rc)
  exact pad (src.exE (p:=R) (q:=p) b (by unfold price Strong.K;omega) (Strong.room sq)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
