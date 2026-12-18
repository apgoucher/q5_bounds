import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericTailRead
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericRest
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryIntro

/-! # Checking the singleton table against every numerical scan law

The deductions below are open in the slot W and all its future renamings.
A guard contributes a hypothesis, so each row only needs to point to the
pair and numeral graphs actually used in its verification.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Strong (Pf K pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open private Line.rename_pair Line.rename_num Line.rename_plus Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W w z a y i r t U x b p h l u v : Fin n}
  {P Q : HF.Formula n}

/-- Structural verification of the formula P with the listed hypotheses.
The 32 units per level cover conjunction introduction as well as binders. -/
structure Valid (W : Fin n) (P : HF.Formula n) (L : List (HF.Formula n) := []) : Prop where
  run : ∀ {m} {Δ : List (HF.Formula m)} (g : Fin n → Fin m), Seed Δ (g W) →
    (∀ H ∈ L, Pf Δ (rename g H) 0) → Fits Δ (rename g P) (2^230+32*depth P)

variable {L : List (HF.Formula n)}

theorem Valid.and (a : Valid W P) (b : Valid W Q) : Valid W (andF P Q) := by
  constructor
  intro m Δ g B h
  rw [Line.rename_and,depth_and]
  exact ((a.run g B h).and (b.run g B h)).pad (by omega)

theorem Valid.imp (b : Valid W Q (P :: L)) : Valid W (.imp P Q) L := by
  constructor
  intro m Δ g B h
  rw [rename,depth]
  have e := Force.addContext Δ (rename g P)
  have v := b.run (Δ:=rename g P :: Δ) g (B.map e) (by
    intro H mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact get List.mem_cons_self
    exact extra _ (h _ mem))
  exact v.imp.pad (by omega)

theorem Valid.skip (b : Valid W Q) : Valid W (.imp P Q) := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B _
  exact b.run g B (by simp)

theorem Valid.all {q : HF.Formula (n+1)} (b : Valid W.succ q) :
    Valid W (.all q) := by
  constructor
  intro m Δ g B _
  rw [rename,depth]
  have e : Force.extend Fin.succ Δ (Δ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  let f : Fin (n+1) → Fin (m+1) := Fin.cases 0 (Fin.succ ∘ g)
  have v := b.run (Δ:=Δ.map (rename Fin.succ)) f (B.map e) (by simp)
  exact v.all.pad (by omega)

theorem Valid.block {q : HF.Formula (n+k)} (v : Valid (shiftSlots n k W) q) :
    Valid W (universals n k q) := by
  induction k with
  | zero => exact v
  | succ k ih => exact ih (Valid.all v)

private theorem blocked {l : Nat} (Q : HF.Formula l) (a : Pf Γ .bot (2^229)) : Fits Γ P (2^230+32*depth Q) := by
  intro s
  apply (extra (P.imp .bot) a).impI.classical.enlarge _ (by omega)
  simp only [price,depth,Strong.K]
  omega

theorem Valid.formula (W p x b : Fin n) (Q : HF.Formula n) :
    Valid W (.imp (entryF 1 W p x b) Q) := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B H
  have a := H _ List.mem_cons_self
  rw [entryMap] at a
  exact blocked Q (B.noFormula a)

theorem Valid.function (h u : Fin n)
    (label : numeralF h 2 ∈ L) (node : pairF h u p ∈ L) :
    Valid W (.imp (entryF 0 W p x b) Q) L := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B H
  have j := H _ (.tail _ label)
  have v := H _ (.tail _ node)
  have e := H _ List.mem_cons_self
  rw [Line.rename_num] at j
  rw [Line.rename_pair] at v
  rw [entryMap] at e
  exact blocked Q (B.noFunction j v e)

theorem Valid.head (u : Fin n) (stack : pairF l u x ∈ L) :
    Valid W (.imp (entryF 0 W p x b) (.eq b l)) L := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B H
  have v := H _ (.tail _ stack)
  have e := H _ List.mem_cons_self
  rw [Line.rename_pair] at v
  rw [entryMap] at e
  exact (done (B.head v e)).pad (by omega)

theorem Valid.tail (l v u h : Fin n)
    (lit : numeralF l 1 ∈ L) (add : plus v l u ∈ L) (node : pairF h u p ∈ L) :
    Valid W (.imp (entryF 0 W p x b) Q) L := by
  refine Valid.imp ?_
  constructor
  intro m Δ g B H
  have a := H _ (.tail _ lit)
  have s := H _ (.tail _ add)
  have v := H _ (.tail _ node)
  have e := H _ List.mem_cons_self
  rw [Line.rename_num] at a
  rw [Line.rename_plus] at s
  rw [Line.rename_pair] at v
  rw [entryMap] at e
  exact blocked Q (B.noTail a s v e)

theorem Valid.guards (gs : List (Rest.Guard n)) (ok : Valid W P) : Valid W (Rest.guard gs P) := by
  induction gs with
  | nil => exact ok
  | cons a gs ih => exact Valid.skip ih

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Initial
end
