import Q5Bounds.Q5.Lower.Frontend.CodeMixedBase
import Q5Bounds.Q5.Lower.Frontend.CodeOrderInduction

/-! # Opening both comparisons in a single history. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF inLevelF regularF stepF dep_in dep_fire dep_con dep_step)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra added)
open Order.Compose (Hit Ground Goal done small renCoord renCons renRow renHas)
open Q5Bounds.Choice.SetForcing.Term (rowF hasF consistentF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S L M τ i j g x y z v w u a b p q c r t s : Fin n}
    {P Q R : HF.Formula n}
open Order.Compose.Joint (cover makeFire retain)
open Order.Compose.Joint.Ordinals (coverAt)
open Table (used renUsed)

open GraphKit.Orders (relationF dep_relation)
open Q5Bounds.Frontend.SetProof.Order (history renameRecord renameStep renameHistory renameRelation)
open Order.Compose (renReg)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem carryLaw (i : Force.extend f Γ Δ) (a : Order.closed n Order.Change.law ∈ Γ) :
    Order.closed m Order.Change.law ∈ Δ := by
  have h := i _ a
  rw [Order.closed,Line.rename_comp,show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0
    from funext (fun t => t.elim0)] at h
  exact h

private theorem transfer (a : Order.closed n Order.Change.law ∈ Γ)
    (reg : Pf Γ (regularF b) 24) (hist : Pf Γ (history g b) 24)
    (other : Hit Γ (Order.record j b t r) 0) :
    Pf Γ (stepF g b t r) (2^225+4) := by
  let Ω := [closedAtInput Order.Change.law]
  have h : Order.Inputs Ω Γ b := by
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    rw [closedAtInput,Line.rename_comp,
      show (fun _ : Fin 1 => b) ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0
        from funext (fun t => t.elim0)]
    exact a
  let σ : Fin 6 → Fin n := Fin.cases b (Fin.cases g (Fin.cases j
    (Fin.cases t (Fin.cases r (fun _ => b)))))
  have ij : closedAtInput Order.Change.law ∈ Ω := List.mem_cons_self
  have u := carry (h.fill σ rfl) (Order.Change.changeHistory (Order.Change.ofOrdinary ij))
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at u
  exact ap (ap (ap (ap u reg) hist) other.left.pf) other.right.pf

def Run (Γ : List (HF.Formula n)) (b q t r : Fin n) (P : HF.Formula n) :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ g, Pf Δ (history g (f b)) 0 → Pf Δ (stepF g (f b) (f q) (f q)) 0 →
    Pf Δ (stepF g (f b) (f t) (f r)) 0 → Pf Δ (rename f P) (2^233)

private theorem under (law : Order.closed n Order.Change.law ∈ Γ) (reg : Pf Γ (regularF b) 24)
    (high : Hit Γ (Order.record g b q q) 0) (low : Hit Γ (Order.record j b t r) 0)
    (s : depth P ≤ 430) (body : Run Γ b q t r P) : Pf Γ P (2^233+9) := by
  let A := history g b
  let B := stepF g b q q
  let C := stepF g b t r
  let Ξ := C :: B :: A :: Γ
  have i : Force.extend id Γ Ξ :=
    comp (plusHyp Γ A) (comp (plusHyp _ B) (plusHyp _ C))
  have tr := transfer law reg high.left.pf low
  have p : Pf Ξ A 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have k : Pf Ξ B 0 := get (.tail _ List.mem_cons_self)
  have l : Pf Ξ C 0 := get List.mem_cons_self
  have z := body i g p k l
  rw [renameId] at z
  have h := cite (extra B (extra A tr)) ((dep_step ..).trans (by decide)) (s.trans (by decide)) z
  have m := cite (extra A high.right.pf) (high.right.size.trans (by decide)) (s.trans (by decide)) h
  exact cite high.left.pf (high.left.size.trans (by decide)) (s.trans (by decide)) m

theorem atComparisons (law : Order.closed n Order.Change.law ∈ Γ) (reg : Pf Γ (regularF b) 24)
    (high : Pf Γ (relationF b q q) 5318) (low : Pf Γ (relationF b t r) 5318)
    (s : depth P ≤ 430) (body : Run Γ b q t r P) : Pf Γ P (2^233+105) := by
  let A := Order.witness b q q
  let B := Order.witness b.succ t.succ r.succ
  have h : Hit Γ (ex A) 5318 := ⟨high,Order.Compose.small (dep_relation ..)⟩
  have i := added A Γ
  have j := added B (A :: Γ.map (rename Fin.succ))
  have l := carry i low
  rw [renameRelation] at l
  have u : Hit (A :: Γ.map (rename Fin.succ)) (ex B) 5318 :=
    ⟨l,Order.Compose.small (dep_relation ..)⟩
  have k := comp i j
  have rg := carry k reg
  rw [renReg] at rg
  have y := h.opened.map j
  rw [show A = Order.record 0 b.succ q.succ q.succ from rfl,renameRecord] at y
  refine h.elim (e:=2^233+57) ?_ s
  refine u.elim (e:=2^233+9) ?_
  intro cap
  refine under (j:=0) (t:=t.succ.succ) (r:=r.succ.succ) (carryLaw k law) rg y u.opened cap ?_
  intro m Δ f v g o a b
  rw [Line.rename_comp,Line.rename_comp]
  exact body (comp i (comp j v)) g o a b

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
