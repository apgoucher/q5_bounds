import Q5Bounds.Q5.Lower.Frontend.CodeHeadLocal

/-! # The eight-parameter history relation for the forced rank -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (active eqAt memAt carryActive carryEq)
open Foundation (carryMem)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {C D p q r t B s y x h a v b U J H z : Fin n} {Q : HF.Formula n}

open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Choice (seqFormula dcFormula solution)
open private Q5Bounds.Choice.total from Q5Bounds.Choice.Dependent

namespace Dependent
variable {R X κ u i : Fin n} {l l' k : Nat} {σ : Fin k → Fin n}
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr

open Search.Reflection.Operation.Forward.Joint.Lookup.Listing.BoundedName (Table Test)
open Source.Forcing.Realize (allForceDC)

namespace Transition
/-- A value is active, below the starting point, meets the dense
requirement for this index and is below every earlier value. -/
def next {n} (i s y U B T t : Fin n) : HF.Formula n :=
  andF (.mem y U) (andF (entry B y t) (andF (entry T i y)
    (.all (.imp (.mem 0 i.succ) (.all (.imp (entry s.succ.succ 1 0)
      (entry B.succ.succ y.succ.succ 0)))))))

def good {n} (d s U B T t : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 d.succ) (.all (.imp (entry s.succ.succ 1 0)
    (next 1 s.succ.succ 0 U.succ.succ B.succ.succ T.succ.succ t.succ.succ))))

/-- Slots are d, s, y, pair, length, X, U, B, T, t. A history failing
the prefix test uses the default t. No history is excluded from DC. -/
def allowed : HF.Formula 10 :=
  let g := good (0:Fin 10) 1 6 7 8 9
  andF (seqFormula 1 0 5) (andF (.mem 2 5)
    (andF (g.imp (next 0 1 2 6 7 8 9)) ((g.imp .bot).imp (.eq 2 9))))

def accepts : HF.Formula 9 :=
  ex (andF (.mem 0 4) (andF (VonNeumannArithmetic.ordered 1 2 3) allowed))

/-- Ground binders are pair, label, condition, history and output.
The parameters are carrier, order, length, X, U, B, T and t. -/
def slots : Fin 9 → Fin 14 :=
  Fin.cases 1 (Fin.cases 0 (Fin.cases 4 (Fin.cases 8 (Fin.cases 9
    (Fin.cases 10 (three 11 12 13))))))

def filter : HF.Formula 9 :=
  ex (ex (ex (ex (ex (andF (VonNeumannArithmetic.ordered 4 3 5)
    (andF (doubleton 2 2 3) (andF (.mem 2 6) (F 2 6 7 slots accepts))))))))

theorem acceptSize : depth accepts = 61 := by decide +kernel

private theorem filterBound (a : HF.Formula 14) (h : depth a ≤ 86+4*61) :
    depth (ex (ex (ex (ex (ex (andF (VonNeumannArithmetic.ordered 4 3 5)
      (andF (doubleton 2 2 3) (andF (.mem 2 6) a)))))))) ≤ 354 := by
  have b : depth (VonNeumannArithmetic.ordered (4:Fin 14) 3 5) ≤ 19 := by decide +kernel
  have c : depth (doubleton (2:Fin 14) 2 3) ≤ 30 := by decide +kernel
  rw [depth_ex,depth_ex,depth_ex,depth_ex,depth_ex,depth_and,depth_and,depth_and,
    show depth (HF.Formula.mem (2:Fin 14) 6) = 0 by rfl]
  omega

theorem filterSize : depth filter ≤ 354 := by
  have a := Source.Forcing.Realize.Critical.forceDepth accepts 2 6 7 slots
  rw [acceptSize] at a
  exact filterBound _ a

def test : Test 8 := ⟨filter, by decide, filterSize.trans (by decide)⟩

def params (w : Site n) (κ X U B T t : Fin n) : Fin 8 → Fin n :=
  Fin.cases w.carrier (Fin.cases w.order (Fin.cases κ
    (Fin.cases X (Fin.cases U (three B T t)))))

/-- Use the DC assertion from the actual head order. The step and
continuation both see the transition table selected by the same filter. -/
theorem withHistory (ready : GroundRules.Ready Γ [test.rule])
    (X U B T t bound : Fin n) (A : Foundation.Data Γ w) (O : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (dc : Pf Γ (rename (three w.carrier w.order κ) allForceDC) d)
    (first : Pf Γ (memAt w p t X) e)
    (steps : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R, Table Δ test (f ∘ params w κ X U B T t) (f bound) R →
      Steps Δ (w.map f) (f p) (f κ) (f X) R l)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q R y, Pf Δ (Force.valid (w.map f) q) 0 → Pf Δ (edge (w.map f) q (f p)) 0 →
        Table Δ test (f ∘ params w κ X U B T t) (f bound) R →
        Pf Δ (Run (w.map f) q (f κ) (f X) R y) 0 → Pf Δ .bot l') :
    Pf Γ .bot (max (max d e) (max (max l (2^245)) l') + 4382) :=
  pad (withSequence (P:=test) ready List.mem_cons_self (params w κ X U B T t)
    bound X A O vp (atHead (κ:=κ) dc vp) (start A O vp first κ) steps go) (by omega)

end Transition

end Dependent

end Q5Bounds.Frontend.SetProof.HeadForcing
end
