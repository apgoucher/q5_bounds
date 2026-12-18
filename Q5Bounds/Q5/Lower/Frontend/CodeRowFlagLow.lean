import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagCompare
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportAssembleOpen
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedRead
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportReverse
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportSyntax

/-! # Inverting the address test in a bounded flag

Open the two bounded operands. The right operand is the length
register. Replacing it by the register in the final inequality
leaves the graph of the actual left operand and its length bound
available together in the extended context.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open SetArithmetic (rename Slots)
open GraphKit (depth depth_rename)
open MatrixEval.Limited (wks graph)
open Item1SchemaChallenge (sig)
open MP.Witness.Reach (Base)
open Probe.Calc (test openBound openRegister)
open Strong (Pf pad)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {x y z l : Fin n} {t : Trail.Stage B m} {ρ : Fin m → Fin n} {k : Nat}

private theorem registerBound (A : Base Γ) (h : Pf Γ (Probe.ltAt x y) 0)
    (q : Pf Γ (.eq y l) (2^225)) : Pf Γ (.mem x l) (2^226) := by
  let R := Probe.ltAt x y
  have v := Probe.ltTo (x:=x) (y:=y) (A.map (Force.addContext Γ R)).facts
    (AddSeed.get List.mem_cons_self)
  have b := v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl
  have lt := b.inlineProof h
  have r := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq x
  exact pad (Strong.ap (Order.AtRank.mem (by decide) A.eq r q) lt) (by decide)

theorem openLow (A : Base Γ) (a : Trail.Prepared t) (reg : Register t ρ 2 l)
    (h : Pf Γ (t.view ρ (low k)) 48)
    (use : ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
      Force.extend g Γ Δ → ∀ x, AddSeed.Pf Δ (number x) 0 →
      AddSeed.Pf Δ (.mem x (g l)) 0 →
      Pf Δ (test t.slots.bind (Fin.cases x (g ∘ ρ))
        (graph (wks t.reg) MatrixEval.Limited.top (index k))) 0 →
      depth (test t.slots.bind (Fin.cases x (g ∘ ρ))
        (graph (wks t.reg) MatrixEval.Limited.top (index k))) ≤ 2^245 →
      Pf Δ .bot d) : Pf Γ .bot (d+2^228) := by
  have sm : depth (t.view ρ (low k)) ≤ 2^245 := by
    apply (a.bound ρ (low k)).trans
    rw [show Line.ScreenDepth.cost (low k) = Line.ScreenDepth.cost (low 0) by rfl]
    decide +kernel
  let T := t.view ρ (low k)
  have j := Force.addContext Γ T
  have b : Pf (T :: Γ) .bot (d+2^227+480) := by
    have v : Pf (T :: Γ) T 0 := Strong.get List.mem_cons_self
    change Pf _ (test t.slots ρ (MatrixEval.Limited.compareAt t.reg (index k) (.var 2) true)) 0 at v
    change depth (test t.slots ρ (MatrixEval.Limited.compareAt t.reg (index k) (.var 2) true)) ≤ _ at sm
    rw [MatrixEval.Limited.compareAt] at v sm
    refine openBound (d:=d+2^227+240) v sm le_rfl ?_
    intro m₁ Δ f j₁ x nx left tail size small
    refine openBound (d:=d+2^227) tail small le_rfl ?_
    intro m₂ Θ g j₂ y _ right cmp _ _
    have r := Force.comp j (Force.comp j₁ j₂)
    have A' := A.map r
    obtain ⟨i,hi,hl⟩ := reg
    have eq := openRegister (s:=t.slots.bind) (ρ:=wks t.reg)
      (f:=g ∘ Fin.cases x (f ∘ ρ)) (x:=y) (y:=g (f l))
      A' 2 (.there i) (by rw [wks,hi]; rfl) (by rw [← hl]; rfl) right
    rw [test,if_pos rfl,MatrixEval.Limited.prev,MatrixEval.Limited.top,Probe.less,Probe.ltAtMap] at cmp
    have bound := registerBound (x:=g x) A' cmp eq
    let U := HF.Formula.mem (g x) (g (f l))
    have route := Force.comp r (Force.addContext Θ U)
    have proof := Strong.carry j₂ left
    rw [test,Line.rename_comp,show g ∘ Fin.cases x (f ∘ ρ) =
      Fin.cases (g x) ((g ∘ f) ∘ ρ) from funext (Fin.cases rfl fun _ => rfl)] at proof
    rw [test,depth_rename] at size
    have result := use (g:=g ∘ f) route (g x) (AddSeed.extra U (DecoderArithmetic.Values.num j₂ nx))
      (AddSeed.get List.mem_cons_self) (Strong.extra U proof)
      (by rw [test,depth_rename]; exact size)
    exact pad (result.inlineProof bound) (by omega)
  exact pad (b.inlineProof h) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
