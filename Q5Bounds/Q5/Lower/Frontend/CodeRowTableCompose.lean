import Q5Bounds.Q5.Lower.Frontend.CodeRowTableExact

/-! # Composing two exact codes in a single comparison write -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open HistoryAgreement.Graph (Ground)
open Alignment (Directory)
open Row.Unary.Alignment.Finite (Compressed)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i : Fin n}

open Recognize (site)
open Strong (ap get carry extra)
variable {ρ : Fin 17 → Fin n} {form : Bool} {w r : Fin n}

variable {μ : Mode n}

def codePrice := 2^232+200000
def writePrice := 2^232+2^224+2^221

/-- The generator can be used twice. Both codes refer to registers of the
same scan, and the second computation retains the first decomposition. -/
theorem Live.byCodes (run : Live Γ t f ρ μ z) (flag : Bool)
    (l : Generate Γ t f α 3 d) (r : Generate Γ t f β 3 e)
    (hd : d ≤ 100000) (he : e ≤ 100000) (ha : avoids 11 α) (hb : avoids 11 β)
    (semantic : ∀ {w : Nat} {Θ : List (HF.Formula w)} {g : Fin n → Fin w},
      Force.extend g Γ Θ → ∀ a b, Exact Θ t (g ∘ f) α a 3 → Exact Θ t (g ∘ f) β b 3 →
        Pf Θ ((μ.lift g).cell (g ∘ ρ) flag (g z) a b) codePrice) :
    Fits Γ (t.view f (Stage.Clause.hit (if flag then 1 else 0) α β)) writePrice := by
  intro sz
  let cost := max codePrice (2^231)+2^224+2^220+12000
  refine pad (Generate.atValue (d:=cost+e+20) l run.base sz ?_) (by
    unfold cost codePrice writePrice; omega)
  intro w Θ g i a va
  have second : Generate Θ t (g ∘ f) β 3 e := by
    intro _ _ _ _ j
    exact r (Force.comp i j)
  refine Generate.atValue (d:=cost) second (run.base.map i) (by rw [depth_rename]; exact sz) ?_
  intro w' Ξ h j b vb
  have k := Force.comp i j
  have eq := semantic k (h a) b (va.map j) vb
  have wr := (run.map k).hit (form:=flag) (va.map j).tree vb.tree ha hb eq
  rw [Line.rename_comp,Stage.view,Line.rename_comp]
  exact wr (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

theorem Generate.neg (v : Tree Γ t.slots f t.reg (.var j) x 3) :
    Generate Γ t f (pair (.lit 4) (.var j)) 3 10300 :=
  Generate.node (Generate.lit (by decide)) (Generate.reg v)

theorem Generate.app (v : Tree Γ t.slots f t.reg (.var j) x 3) :
    Generate Γ t f (Stage.Clause.app (.var j)) 3 11600 :=
  Generate.node (Generate.lit (by decide)) (Generate.node (Generate.reg v) (Generate.lit (by decide)))

theorem Generate.rel (v : Tree Γ t.slots f t.reg (.var j) x 3)
    (w : Tree Γ t.slots f t.reg (.var k) y 3) :
    Generate Γ t f (Stage.Clause.rel (.var j) (.var k)) 3 14900 :=
  Generate.node (Generate.lit (by decide)) (Generate.node (Generate.reg v)
    (Generate.node (Generate.reg w) (Generate.lit (by decide))))

theorem Generate.eq (v : Tree Γ t.slots f t.reg (.var j) x 3)
    (w : Tree Γ t.slots f t.reg (.var k) y 3) :
    Generate Γ t f (Stage.Clause.eq (.var j) (.var k)) 3 12100 :=
  Generate.node (Generate.lit (by decide)) (Generate.node (Generate.reg v) (Generate.reg w))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
