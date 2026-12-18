import Q5Bounds.Q5.Lower.Frontend.CodeRowUnarySubstReader
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBound
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBoolean
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReader

/-! # Reading and writing the same comparison table -/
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

/-- The decoder fixes a particular comparison when it chooses the
product. Both tests for a compound formula refer to that comparison. -/
inductive Mode (n : Nat)
  | subst (N V : Fin n)
  | one (head : Bool) (N : Fin n)
  | inst (erase insert : Bool) (x p c : Fin n)

namespace Mode
variable {μ : Mode n}

def lift (g : Fin n → Fin u) : Mode n → Mode u
  | .subst N V => .subst (g N) (g V)
  | .one head N => .one head (g N)
  | .inst e k x p c => .inst e k (g x) (g p) (g c)

@[simp] theorem liftId (μ : Mode n) : lift id μ = μ := by cases μ <;> rfl

def cell (μ : Mode n) (ρ : Fin 17 → Fin n) (form : Bool) (z a b : Fin n) :=
  match μ with
  | .subst N V => Row.Unary.Subst.compare form
      (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N V z a b
  | .one head N => Row.Unary.Alignment.scannedRow head form
      (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N z a b
  | .inst e k x p c => Alignment.entry e k form
      (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) x p c z a b

theorem cellMap (g : Fin n → Fin u) :
    rename g (μ.cell ρ form z a b) = (μ.lift g).cell (g ∘ ρ) form (g z) (g a) (g b) := by
  cases μ with
  | subst => exact Row.Unary.Subst.compareMap g
  | one => exact Row.Unary.Alignment.scannedRowMap g
  | inst => exact Alignment.entryMap g

theorem cellBound (μ : Mode n) (ρ : Fin 17 → Fin n) (form : Bool) (z a b : Fin n) :
    depth (μ.cell ρ form z a b) ≤ 201 := by
  cases μ with
  | subst => exact (Row.Unary.Subst.compareSize ..).trans (by decide)
  | one => exact Row.Unary.Alignment.scannedRowSize ..
  | inst => exact Alignment.entrySize ..

def Holds (μ : Mode n) (Γ : List (HF.Formula n)) (ρ : Fin 17 → Fin n) (l M v : Fin n) : Prop :=
  match μ with
  | .subst N V => Row.Unary.Subst.Finite.Compressed Γ (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N V l M v
  | .one head N => Compressed Γ head (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) N l M v
  | .inst e k x p c => Directory Γ e k (ρ (site 2)) (ρ (site 4)) (ρ (site 3)) x p c l M v

theorem Holds.map (data : μ.Holds Γ ρ l M v) (e : Force.extend g Γ Δ) :
    (μ.lift g).Holds Δ (g ∘ ρ) (g l) (g M) (g v) := by
  cases μ with
  | subst => exact Row.Unary.Subst.Finite.Compressed.map data e
  | one => exact Compressed.map data e
  | inst => exact Directory.map data e

theorem Holds.write (data : μ.Holds Γ ρ l M v) (scope : Force.extend ρ seeded Γ)
    (src : Pf Γ (μ.cell ρ form z a b) d) (h : Fin n) :
    Issue Γ (if form then 1 else 0) z a b h l M v (max d (2^225)+3600) := by
  intro m Δ g e idx r w s u B addr md il
  have t := carry e src
  rw [cellMap] at t
  have C := (contextAt scope).map e
  cases μ with
  | subst =>
    have kept := Row.Unary.Subst.Finite.Compressed.map data e
    cases form <;> exact kept.write (by decide) addr C md il t
  | one => exact pad ((Compressed.map data e).write (form:=form) addr C md il t) (by omega)
  | inst => exact (Directory.map data e).write (form:=form) addr C md il t

end Mode

variable {μ : Mode n}

structure Live (Γ : List (HF.Formula n)) (t : Stage B m) (f : Fin m → Fin n)
    (ρ : Fin 17 → Fin n) (μ : Mode n) (z : Fin n) : Prop where
  scope : Force.extend ρ seeded Γ
  paid : Paid Γ additional
  pos : Tree Γ t.slots f t.reg (.var 15) z 3
  table : ∃ L R l M c v, Output Γ t f L R l M c v ∧
    Tree Γ t.slots f t.reg (.var 14) R 3 ∧ μ.Holds Γ ρ l M v

theorem Live.map (run : Live Γ t f ρ μ z) (e : Force.extend g Γ Δ) :
    Live Δ t (g ∘ f) (g ∘ ρ) (μ.lift g) (g z) := by
  obtain ⟨L,R,l,M,c,v,out,rad,data⟩ := run.table
  exact ⟨Force.comp run.scope e, run.paid.map e, run.pos.map e,
    g L,g R,g l,g M,g c,g v,out.map e,rad.map e,data.map e⟩

theorem Live.keep {Δ : List (HF.Formula n)} (run : Live Γ t f ρ μ z) (e : Force.extend id Γ Δ) :
    Live Δ t f ρ μ z := by
  have r := run.map e
  rw [Mode.liftId] at r
  exact r

theorem Live.base (run : Live Γ t f ρ μ z) : Base Γ := lookupBase.map run.scope

theorem Live.ground (run : Live Γ t f ρ μ z) : Ground Γ (ρ (site 2)) :=
  decoderGround.map run.scope

theorem Live.frame (run : Live Γ t f ρ μ z) : Children.Frame Γ (ρ ∘ site) :=
  (atRow (rowOf lookupLaws)).map (fun _ h => run.scope _ (.tail _ h))

theorem Live.hit (run : Live Γ t f ρ μ z) (va : Tree Γ t.slots f t.reg α a 3)
    (vb : Tree Γ t.slots f t.reg β b 3) (ha : avoids 11 α) (hb : avoids 11 β)
    (ok : Pf Γ (μ.cell ρ form z a b) d) :
    Fits Γ (t.view f (Stage.Clause.hit (if form then 1 else 0) α β))
      (max d (2^231)+2^224+2^220+12000) := by
  intro sz
  obtain ⟨L,R,l,M,c,v,out,rad,data⟩ := run.table
  refine pad (chooseLabel (j:=if form then 1 else 0)
    (d:=max (max d (2^225)+3600) (2^231)+2^224+2^220) out.A (by split <;> decide)
    sz ?_) (by split <;> omega)
  intro u Δ g e h nh label
  have p := carry e ok
  rw [Mode.cellMap] at p
  have fwd := (out.map e).hit (j:=if form then 1 else 0) (by split <;> decide)
    (AddSeed.pad nh (by decide)) (AddSeed.pad label (by decide))
    (run.pos.map e) (va.map e) (vb.map e) ha hb (rad.map e)
    ((data.map e).write (Force.comp run.scope e) p h)
  rw [Stage.view,Line.rename_comp]
  exact fwd (by rw [Stage.view,depth_rename] at sz ⊢; exact sz)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
