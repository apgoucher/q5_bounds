import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryReader
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryTables
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingIndex

/-! # Excluding the denied row of a unary table

Build the literal one from the very zero used for depth. If register
lookup succeeded, the quotient and the index check would give the
denied semantic formula comparison, after the same renaming.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Logic.Special.Counter (Span Length withLength)
open MP.Witness.Reach (Base)
open Strong (Pf pad)
open Source.Forcing.Arithmetic.Test (numeralF)
open DecoderArithmetic.Values (num carry succMap)
open SetArithmetic (rename)
open Logic (Paid)
open Recognize (site)
open Row.Unary.Alignment (scanned scannedMap Countertables)
open Row.Unary.Alignment.Finite (Compressed)
open Trail (Fits Small)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {f : Fin 17 → Fin n} {head : Bool}
  {c d v x y N R l C M w s a r : Fin n}

open Logic.Special.Counter (locate Coordinate)
open Row.Rejection.Flag (Register)
open GraphKit (depth depth_rename)
open Strong (get ap)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem withOne {e : Nat} (A : Base Γ) (nz : AddSeed.Pf Γ (number v) 512)
    (zero : AddSeed.Pf Γ (numeralF v 0) 24)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ o, AddSeed.Pf Δ (number o) 0 →
      AddSeed.Pf Δ (numeralF o 1) 0 → Pf Δ .bot e) :
    Pf Γ .bot (e+2000) := by
  let P := number v
  have j := Force.addContext Γ P
  have b : Pf (P::Γ) .bot (e+1060) := by
    refine Trail.nextNumber (x:=v) (d:=e+60) (Q:=.bot) (A.map j)
      (AddSeed.get List.mem_cons_self) (of_decide_eq_true rfl) ?_
    intro m Δ g k o no succ
    have h := Force.comp j k
    have t := carry h zero
    rw [Line.rename_num,numeralF] at t
    have unit : AddSeed.Pf Δ (numeralF o 1) 60 := by
      rw [numeralF,numeralF]
      exact Deriv.exI (g v) (t.andI (AddSeed.pad succ (show 0 ≤ 24 by decide)) (of_decide_eq_true rfl))
        (of_decide_eq_true rfl)
    have u := Force.addContext Δ (numeralF o 1)
    have out := use (Force.comp h u) o (num u no) (AddSeed.get List.mem_cons_self)
    exact pad (out.inlineProof (unit.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl))
      (by omega)
  exact pad (b.inlineProof (nz.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)) (by omega)

theorem Record.absent {σ : Fin 21 → Fin n}
    (u : Record Γ head f c d v x y N R l C M w)
    (rl : Register check σ 2 l) (rc : Register check σ 3 C)
    (rm : Register check σ 4 M) (rx : Register check σ 13 x) (ry : Register check σ 21 y) :
    Fits Γ (check.view σ (Logic.Special.Counter.absent 1)) (2^233) := by
  let A := lookupBase.map u.scope
  let V := MatrixEval.Table.row 1 (.lit 0) (.var 13) (.var 21)
  let P := check.view σ V
  change Fits Γ (P.imp .bot) _
  intro size
  have sm : depth P ≤ 2^245 := by rw [depth] at size;omega
  obtain ⟨p,q,wid⟩ := u.range
  have h := Force.addContext Γ P
  have step : Pf (P::Γ) .bot (2^232+200+15200+2000) := by
    refine withOne (e:=2^232+200+15200) (A.map h) (wid.map h).span.nz
      (wid.map h).span.zero ?_
    intro m Δ g j o no lit
    have i := Force.comp h j
    have sp := (wid.map i).span
    refine locate (d:=2^232+200) (A.map i)
      (AddSeed.pad (num i u.factor) (by decide)) (AddSeed.pad no (by decide))
      (AddSeed.pad lit (by decide)) sp.nz sp.nx sp.ny ?_
    intro n' Θ t k index d' y' s u' B addr md
    let F := t ∘ g
    have e := Force.comp j k
    have K := Force.comp h e
    have src : Pf Θ (check.view (F ∘ σ) V) 0 := by
      have st := Strong.carry e (get (Γ:=P::Γ) (p:=P) (d:=0) List.mem_cons_self)
      unfold P Trail.Stage.view at st
      rw [Line.rename_comp] at st
      exact st
    have small : depth (check.view (F ∘ σ) V) ≤ 2^245 := by
      unfold P Trail.Stage.view at sm
      rw [depth_rename] at sm
      rw [Trail.Stage.view,depth_rename]
      exact sm
    have hit := readEntry (st:=check) (form:=true) (f:=F ∘ σ) (A.map K) (u.data.map K)
      (succMap K u.succ) addr md (rl.map F) (rc.map F) (rm.map F)
      (Coordinate.lit (j:=0) ((wid.map K).span.zero.enlarge (by decide) le_rfl) (by decide))
      (Coordinate.reg (rx.map F) (by decide)) (Coordinate.reg (ry.map F) (by decide))
      src small
    exact pad (ap (u.map K).denied hit) (by decide)
  apply step.impI.enlarge _ (by decide)
  exact max_le le_rfl (by unfold price Strong.K;omega)

theorem Record.fails (u : Record Γ head f c d v x y N R l C M w)
    (L Z l₀ D M₀ a r : Fin n) :
    let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
    Fits Γ (check.view σ One.Counter.fails) bound := by
  let σ := table (One.slots L Z (f 12) l₀ D M₀ (f 11) (f 6) (f 5) (f 4) c d v x y a r) R l C M
  have v := u.absent (σ:=σ)
    ⟨(.there (.there .here)),rfl,rfl⟩ ⟨(.there .here),rfl,rfl⟩ ⟨.here,rfl,rfl⟩ ⟨(.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩ ⟨(.there (.there (.there (.there (.there (.there .here)))))),rfl,rfl⟩
  let alt := MatrixEval.P.both (.eq (.var 7) (.lit 31))
    (.neg (MatrixEval.Table.row 4 (.var 10) (.var 12) (.lit 0)))
  exact (Fits.left (check.view σ alt) v).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
