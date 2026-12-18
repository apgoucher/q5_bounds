import Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
import Q5Bounds.Q5.Lower.Frontend.CodeOrderDecode

/-! # Composing comparisons from histories of a single regular stage -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF dep_relation)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {x y z u v w : Fin n} {p q : HF.Formula n}

open Q5Bounds.Choice.SetForcing.StageTest (historyTemplate)
open GraphKit.Orders (regularF stepF)
open private Order.step from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderSyntax

variable {s i g f k : Fin n}

def history (g s : Fin n) := historyTemplate stepF g s

def record (g s x y : Fin n) := andF (history g s) (stepF g s x y)

def witness (s x y : Fin n) : HF.Formula (n+1) := record 0 s.succ x.succ y.succ

theorem renameStep (σ : Fin n → Fin m) (g s x y : Fin n) :
    rename σ (stepF g s x y) = stepF (σ g) (σ s) (σ x) (σ y) := Order.step σ g s x y

theorem renameHistory (σ : Fin n → Fin m) (g s : Fin n) :
    rename σ (history g s) = history (σ g) (σ s) := by
  simp only [history,historyTemplate,Line.rename_and,rename,renameStep]
  rfl

theorem renameRecord (σ : Fin n → Fin m) (g s x y : Fin n) :
    rename σ (record g s x y) = record (σ g) (σ s) (σ x) (σ y) := by
  rw [record,Line.rename_and,renameStep,renameHistory]
  rfl

private theorem recordFits (g s x y : Fin n) : price (record g s x y) ≤ K := by
  have r : depth (ex (witness s x y)) ≤ 380 := dep_relation s x y
  rw [depth_ex] at r
  have e : rename (atSlot g) (witness s x y) = record g s x y :=
    renameRecord (atSlot g) 0 s.succ x.succ y.succ
  apply fits
  rw [← e,depth_rename]
  omega

theorem introduce (a : Pf Γ (record g s x y) d) : Pf Γ (relationF s x y) (d+12) := by
  change Pf Γ (ex (witness s x y)) _
  refine Deriv.exI g ?_ (fits ((dep_relation s x y).trans (by decide)))
  rw [witness,renameRecord]
  exact a

/-- Both open deductions have independent set variables in slots 0 to 4.
Slot 5 carries the input from the background. -/
structure Steps (Ω : List (HF.Formula 1)) : Prop where
  changeHistory : Pf (base 5 Ω) ((regularF 0).imp ((history 1 0).imp
    ((history 2 0).imp ((stepF 2 0 3 4).imp (stepF 1 0 3 4))))) (2^225)
  compose : Pf (base 5 Ω) ((regularF 0).imp ((history 1 0).imp ((stepF 1 0 2 3).imp
    ((stepF 1 0 3 3).imp ((stepF 1 0 3 4).imp (stepF 1 0 2 4)))))) (2^225)

private structure Here (Ω : List (HF.Formula 1)) (Γ : List (HF.Formula n)) (i s : Fin n) :
    Prop where
  inputs : Inputs Ω Γ i
  regular : Pf Γ (regularF s) 4483

private theorem Here.next (a : Here Ω Γ i s) (p : HF.Formula (n+1)) :
    Here Ω (p :: Γ.map (rename Fin.succ)) i.succ s.succ := by
  have u := Force.carry (added p Γ) a.regular
  rw [regularF,Line.rename_comp] at u
  exact ⟨a.inputs.next p,u⟩

private theorem changeAt (l : Steps Ω) (a : Here Ω Γ i s)
    (b : Pf Γ (history g s) 24) (c : Pf Γ (record f s x y) 0) :
    Pf Γ (stepF g s x y) (2^225+4) := by
  let σ : Fin 6 → Fin n := Fin.cases s (Fin.cases g (Fin.cases f
    (Fin.cases x (Fin.cases y (fun _ => i)))))
  have t := Force.carry (a.inputs.fill σ rfl) l.changeHistory
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at t
  have q := recordFits f s x y
  exact ap (ap (ap (ap t a.regular) b) (c.left q)) (c.right q)

private theorem combineAt (l : Steps Ω) (a : Here Ω Γ i s)
    (u : Pf Γ (record g s x y) 0) (v : Pf Γ (record f s y y) 0)
    (w : Pf Γ (record k s y z) 0) : Pf Γ (relationF s x z) (2^225+42) := by
  let σ : Fin 6 → Fin n := Fin.cases s (Fin.cases g (Fin.cases x
    (Fin.cases y (Fin.cases z (fun _ => i)))))
  have t := Force.carry (a.inputs.fill σ rfl) l.compose
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at t
  have h := u.left (recordFits g s x y)
  have q := u.right (recordFits g s x y)
  have b := ap (ap (ap t a.regular) h) q
  have j := ap (ap b (changeAt l a h v)) (changeAt l a h w)
  exact introduce (h.andI j (recordFits g s x z))

private theorem eliminate (h : Pf Γ (relationF s x y) 0)
    (t : Pf (witness s x y :: Γ.map (rename Fin.succ))
      (relationF s.succ u.succ v.succ) d) : Pf Γ (relationF s u v) (d+48) := by
  change Pf Γ (ex (witness s x y)) 0 at h
  refine pad (h.exE (q:=relationF s u v) (e:=d) ?_
    (room ((dep_relation s x y).trans (by decide)))
    (room ((dep_relation s u v).trans (by decide)))) (by omega)
  rw [renameRelation]
  exact t

private theorem recordNext (a : Pf Γ (record g s x y) 0) (P : HF.Formula (n+1)) :
    Pf (P :: Γ.map (rename Fin.succ)) (record g.succ s.succ x.succ y.succ) 0 := by
  have t := Force.carry (added P Γ) a
  rw [renameRecord] at t
  exact t

private theorem relationNext (a : Pf Γ (relationF s x y) 0) (P : HF.Formula (n+1)) :
    Pf (P :: Γ.map (rename Fin.succ)) (relationF s.succ x.succ y.succ) 0 := by
  have t := Force.carry (added P Γ) a
  rw [renameRelation] at t
  exact t

private theorem third (l : Steps Ω) (a : Here Ω Γ i s)
    (u : Pf Γ (record g s x y) 0) (v : Pf Γ (record f s y y) 0)
    (w : Pf Γ (relationF s y z) 0) : Pf Γ (relationF s x z) (2^225+90) := by
  let P := witness s y z
  have h : Pf (P :: Γ.map (rename Fin.succ)) (record 0 s.succ y.succ z.succ) 0 :=
    get List.mem_cons_self
  exact eliminate w (combineAt l (a.next P) (recordNext u P) (recordNext v P) h)

private theorem second (l : Steps Ω) (a : Here Ω Γ i s)
    (u : Pf Γ (record g s x y) 0) (v : Pf Γ (relationF s y y) 0)
    (w : Pf Γ (relationF s y z) 0) : Pf Γ (relationF s x z) (2^225+138) := by
  let P := witness s y y
  have h : Pf (P :: Γ.map (rename Fin.succ)) (record 0 s.succ y.succ y.succ) 0 :=
    get List.mem_cons_self
  exact eliminate v (third l (a.next P) (recordNext u P) h (relationNext w P))

theorem Steps.chain (l : Steps Ω) (a : Inputs Ω Γ i) (b : Pf Γ (regularF s) 4483)
    (u : Pf Γ (relationF s x y) 0) (v : Pf Γ (relationF s y y) 0)
    (w : Pf Γ (relationF s y z) 0) : Pf Γ (relationF s x z) (2^225+186) := by
  let P := witness s x y
  have h : Pf (P :: Γ.map (rename Fin.succ)) (record 0 s.succ x.succ y.succ) 0 :=
    get List.mem_cons_self
  have r : Here Ω Γ i s := ⟨a,b⟩
  exact eliminate u (second l (r.next P) h (relationNext v P) (relationNext w P))

private theorem discharge {a b c d e : HF.Formula n}
    (p : Pf (d :: c :: b :: a :: Γ) e (2^225+186))
    (ra : depth a ≤ 710) (rb : depth b ≤ 380) (rc : depth c ≤ 380)
    (rd : depth d ≤ 380) (re : depth e ≤ 380) :
    Pf Γ (a.imp (b.imp (c.imp (d.imp e)))) (2^225+194) := by
  apply p.impI.impI.impI.impI.enlarge _ le_rfl
  simp only [K,price,depth]
  omega

theorem Steps.composeBound (h : Steps Ω) (a : Equality Ω) :
    Pf (base 4 Ω) ((atHeight 0).imp ((relationF 0 1 2).imp
      ((relationF 0 2 2).imp ((relationF 0 2 3).imp (relationF 0 1 3))))) (2^225+194) := by
  let D := relationF (0 : Fin 5) 2 3
  let C := relationF (0 : Fin 5) 2 2
  let B := relationF (0 : Fin 5) 1 2
  let A := atHeight (0 : Fin 5)
  let Δ := D :: C :: B :: A :: base 4 Ω
  have e : EqEnv Δ := ((((a.atBase 4).push A).push B).push C).push D
  have i : Inputs Ω (base 4 Ω) 4 := fun _ m => List.mem_map_of_mem m
  have j : Inputs Ω Δ 4 := (((i.push A).push B).push C).push D
  have r : Pf Δ (regularF 0) 4483 :=
    ap (e.lastRegular 0) (get (d:=0) (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have t := h.chain (x:=1) (y:=2) (z:=3) j r
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have bound : depth A ≤ 710 := by
    unfold A atHeight
    rw [depth_rename]
    exact lastDepth
  exact discharge t bound (dep_relation ..) (dep_relation ..) (dep_relation ..) (dep_relation ..)

theorem Steps.composition (h : Steps Ω) (a : Equality Ω) : Composition Ω :=
  pad (h.composeBound a) (by decide)

theorem Steps.rules (h : Steps Ω) (a : Equality Ω) : Rules Ω :=
  Order.rules a (h.composition a)

end Q5Bounds.Frontend.SetProof.Order
end
