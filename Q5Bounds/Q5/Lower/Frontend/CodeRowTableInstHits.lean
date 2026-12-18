import Q5Bounds.Q5.Lower.Frontend.CodeRowTableInstCode

/-! # Writing the free-variable and replacement comparisons

Neither semantic argument uses its outer guard. The address writer
still checks the inner condition that the row lies in range.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open Alignment (Directory)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderArithmetic.Values (num carry)
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}
variable {U T D N l M c v h i r w : Fin n} {erase insert : Bool}

open Alignment (row rowMap entryTerm stepFree stepInsert)

private theorem termIssue (table : Directory Γ erase insert U T D x r w l M v)
    (C : MP.Context Γ U) (src : Pf Γ (row insert false U T D x z a b) 128)
    (h : Fin n) : Issue Γ 0 z a b h l M v (2^226) := by
  intro m Δ g e idx p s t y j addr md il
  have out := Strong.carry e src
  rw [rowMap] at out
  exact pad ((table.map e).write (form:=false) addr (C.map e) md il (entryTerm out)) (by decide)

private theorem ignoreGuard {P Q : HF.Formula n}
    (p : Fits Γ Q (2^232)) : Fits Γ (.imp P Q) (2^232+2) := by
  apply Fits.imp
  intro s
  exact Strong.extra P (p s)

theorem fixedUsing (C : MP.Context Γ U)
    (table : Directory Γ erase insert U T D x r w l M v)
    (out : Output Γ t f L R l M c v) (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (rad : Tree Γ t.slots f t.reg (.var 14) R 3)
    (arg : Tree Γ t.slots f t.reg (.var 16) i 3) (ni : Pf Γ (number i) 0) :
    Fits Γ (t.view f Stage.Clause.fixed) remainingPrice := by
  let u := Stage.Clause.free (.var 16)
  change Fits Γ (.imp (t.view f (.lt (.var 16) (.var 9))) (t.view f (Stage.Clause.hit 0 u u))) _
  refine Fits.pad (ignoreGuard ?_) (by unfold remainingPrice; decide)
  intro size
  refine pad (variableCode (k:=1) (d:=max (2^226) (2^231)+2^224+2^220)
    out.A (by decide) arg size ?_) (by decide)
  intro m Δ g e h a nh zero na tag tree
  have data := table.map e
  have h₀ := stepFree (insert:=insert) (U:=g U) (T:=g T) (D:=g D)
    (x:=g x) (z:=g z) (MP.numMap e ni) (na.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl) tag
  have issue : Issue Δ 0 (g z) a a h (g l) (g M) (g v) (2^226) :=
    termIssue data (C.map e) (pad h₀ (by decide)) h
  have safe : avoids 11 u := ⟨trivial,show 16 ≠ (11:Nat) by decide⟩
  have test := (out.map e).hit (j:=0) (by decide) (AddSeed.pad nh (by decide))
    (AddSeed.pad zero (by decide)) (pos.map e) tree tree safe safe (rad.map e) issue
  rw [Stage.view,Line.rename_comp]
  exact test (by rw [Stage.view,depth_rename] at size ⊢; exact size)

theorem insertUsing (C : MP.Context Γ U)
    (table : Directory Γ erase true U T D x r w l M v)
    (out : Output Γ t f L R l M c v) (pos : Tree Γ t.slots f t.reg (.var 15) z 3)
    (rad : Tree Γ t.slots f t.reg (.var 14) R 3)
    (arg : Tree Γ t.slots f t.reg (.var 12) x 3) :
    Fits Γ (t.view f Stage.Clause.insert) (2^232+2) := by
  let u := Stage.Clause.bnd (.var 15)
  change Fits Γ (.imp (t.view f (.neg (.eq (.var 12) (.lit 0))))
    (t.view f (Stage.Clause.hit 0 u (.var 12)))) _
  apply ignoreGuard
  intro size
  refine pad (variableCode (k:=0) (d:=max (2^226) (2^231)+2^224+2^220)
    out.A (by decide) pos size ?_) (by decide)
  intro m Δ g e h a nh zero na tag tree
  have data := table.map e
  have h₀ := stepInsert (U:=g U) (T:=g T) (D:=g D) (x:=g x) (na.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl) tag
  have issue : Issue Δ 0 (g z) a (g x) h (g l) (g M) (g v) (2^226) :=
    termIssue data (C.map e) (pad h₀ (by decide)) h
  have safe : avoids 11 u := ⟨trivial,show 15 ≠ (11:Nat) by decide⟩
  have test := (out.map e).hit (j:=0) (by decide) (AddSeed.pad nh (by decide))
    (AddSeed.pad zero (by decide)) (pos.map e) tree (arg.map e)
    safe (show 12 ≠ (11:Nat) by decide) (rad.map e) issue
  rw [Stage.view,Line.rename_comp]
  exact test (by rw [Stage.view,depth_rename] at size ⊢; exact size)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
