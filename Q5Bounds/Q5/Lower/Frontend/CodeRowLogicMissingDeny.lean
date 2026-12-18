import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingIndex
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialReader
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingChecks

/-! # A failed semantic comparison refutes the arithmetic lookup

The label, depth and two operands are read before opening the putative
quotient. The proof of the semantic comparison obtained by decoding that
quotient is incompatible with the original denial, transported through
the same extensions.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename)
open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)
open SetArithmetic (rename)
open Strong (Pf pad)
open DecoderArithmetic.Values (num)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open GraphKit (depth_and depth_ex)
open Strong (get fit room extra)
open private Line.rename_pair Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Alignment (Compressed code)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n d : Nat} {Γ : List (HF.Formula n)} {q : HF.Formula n}
  {U T D r l c b s : Fin n} {insert : Bool}

variable {x y z : Fin n}

variable {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}

open Recognize (site)
open Alignment (row rowMap)
open DecoderArithmetic.Values (carry succMap)
open Trail (Fits Small)
open MatrixEval.RejectPath
variable {k : Nat} {f : Fin 17 → Fin n} {i a v M : Fin n}

open Row.Rejection.Flag (Register)
open Alignment (Directory entry)
open Strong (ap)
variable {erase form : Bool} {p₀ p₁ o : Fin n}

theorem refuteLookup {σ : Fin 24 → Fin n}
    (A : Base Γ) (dir : Directory Γ erase insert U T D x p₀ p₁ l M v)
    (succ : AddSeed.Pf Γ (successor v c) 0)
    (nm : AddSeed.Pf Γ (number M) 0)
    (no : AddSeed.Pf Γ (number o) 0)
    (lit : AddSeed.Pf Γ (numeralF o (if form then 1 else 0)) 0)
    (sp : Span Γ r z i y a b)
    (rl : Register stage σ 2 l) (rc : Register stage σ 3 c)
    (rm : Register stage σ 4 M) (rx : Register stage σ 13 a) (ry : Register stage σ 21 b)
    (deny : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ →
      Pf Δ (entry erase insert form (g U) (g T) (g D) (g x) (g p₀) (g p₁)
        (g z) (g a) (g b)) (2^232) → Pf Δ .bot (2^232+200)) :
    Fits Γ (stage.view σ (absent (if form then 1 else 0))) priceLimit := by
  let V := MatrixEval.Table.row (if form then 1 else 0) (.lit 0) (.var 13) (.var 21)
  let P := stage.view σ V
  change Fits Γ (P.imp .bot) priceLimit
  intro size
  have sm : depth P ≤ 2^245 := by rw [depth] at size; omega
  have h := Force.addContext Γ P
  have step : Pf (P::Γ) .bot (2^232+200+15200) := by
    refine locate (d:=2^232+200) (A.map h)
      (AddSeed.extra P (AddSeed.pad nm (by decide))) (AddSeed.extra P (AddSeed.pad no (by decide)))
      (AddSeed.extra P (AddSeed.pad lit (by decide))) (AddSeed.extra P sp.nz)
      (AddSeed.extra P sp.nx) (AddSeed.extra P sp.ny) ?_
    intro m Δ g e j p w s u F addr md
    have v := Force.comp h e
    have src : Pf Δ (stage.view (g ∘ σ) V) 0 := by
      have l := Strong.carry e (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
      unfold P Trail.Stage.view at l
      rw [Line.rename_comp] at l
      exact l
    have bound : depth (stage.view (g ∘ σ) V) ≤ 2^245 := by
      unfold P Trail.Stage.view at sm
      rw [depth_rename] at sm
      rw [Trail.Stage.view,depth_rename]
      exact sm
    have hit := readEntry (st:=stage) (form:=form) (f:=g ∘ σ) (A.map v) (dir.map v)
      (succMap v succ) addr md (rl.map g) (rc.map g) (rm.map g)
      (Coordinate.lit (j:=0) ((sp.map v).zero.enlarge (by decide) le_rfl) (by decide))
      (Coordinate.reg (j:=13) (rx.map g) (by decide)) (Coordinate.reg (j:=21) (ry.map g) (by decide))
      src bound
    exact deny v hit
  apply step.impI.enlarge _ (by decide)
  exact max_le le_rfl (by unfold price Strong.K;omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
