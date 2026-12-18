import Q5Bounds.Q5.Lower.Frontend.CodeTableInductionAnswer

/-! # An arithmetic finiteness certificate for a semantic evaluation

Both the set and its numerical bound are internal witnesses. The bound
is required only on numerical members, so the eliminator takes the
number guard for the address that is being requested. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename three)
open GraphKit (depth depth_rename)
open MatrixEval (P E)
open MatrixEval.Coding (pair)
open MatrixEval.Table (testTerms testFormulas one row)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small initial start done)
open Row.Rejection.Probe.Calc (Tree)
open Strong (Pf pad carry ap get)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {X x r y w L l c M Z a i h b T D U v s j B : Fin n}

namespace Root
open Row.Rejection.Probe
open Row.Rejection.Probe.Logic.Special.Alignment (Address)
open Row.MP (sat satMap)
open HistoryAgreement (background)

variable {G : HF.Formula 1} {σ : Fin 6 → Fin n}
  {ν z p u o τ S H W : Fin n}

open GraphKit (depth_ex depth_and)
open Strong (fit room extra bind)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

def contains (W l : Fin n) : HF.Formula n :=
  .all (.imp (number 0) (.imp (.mem 0 W.succ) (.mem 0 l.succ)))

def finite (W : Fin n) : HF.Formula n :=
  ex (andF (number 0) (contains W.succ 0))

def accepts (good : HF.Formula 1) (W : Fin n) :=
  rename (fun _ => W) good

def can (good : HF.Formula 1) (i : Fin n) : HF.Formula n :=
  ex (andF (.mem i.succ 0) (andF (finite 0) (accepts good 0)))

variable {good : HF.Formula 1}

theorem renameContains (g : Fin n → Fin m) (W l : Fin n) :
    rename g (contains W l) = contains (g W) (g l) := by
  rw [contains,rename,rename,Line.rename_number]
  rfl

theorem renameAccepts (g : Fin n → Fin m) (W : Fin n) :
    rename g (accepts good W) = accepts good (g W) := by
  rw [accepts,Line.rename_comp]
  rfl

theorem renameCan (g : Fin n → Fin m) (i : Fin n) :
    rename g (can good i) = can good (g i) := by
  rw [can,Line.rename_ex,Line.rename_and,Line.rename_and,finite,Line.rename_ex,
    Line.rename_and,Line.rename_number,renameContains,renameAccepts]
  rfl

theorem canSize (s : depth good ≤ 1000) (i : Fin n) :
    depth (can good i) ≤ 1100 := by
  simp only [can,accepts,finite,contains,depth_ex,depth_and,depth,AddAdvance.numDepth,depth_rename]
  omega

structure Bounded (Γ : List (HF.Formula n)) (good : HF.Formula 1) (W l : Fin n) : Prop where
  nl : AddSeed.Pf Γ (number l) 0
  span : Pf Γ (contains W l) 0
  valid : Pf Γ (accepts good W) 0

theorem Bounded.map (u : Bounded Γ good W l) (e : Force.extend g Γ Δ) :
    Bounded Δ good (g W) (g l) := by
  have a := carry e u.span
  have b := carry e u.valid
  rw [renameContains] at a
  rw [renameAccepts] at b
  exact ⟨DecoderArithmetic.Values.num e u.nl,a,b⟩

theorem Bounded.low {h : Nat} (u : Bounded Γ good W l)
    (ni : AddSeed.Pf Γ (number i) 512) (hit : Pf Γ (.mem i W) h) :
    Pf Γ (.mem i l) (max h 512+2) := by
  have p := (u.span.allE i).enlarge
    (max_le le_rfl (fit (of_decide_eq_true rfl))) le_rfl
  rw [rename,Line.rename_number] at p
  exact pad (ap (ap p (ni.enlarge (by decide) le_rfl)) hit) (by omega)

private theorem splitLimit {Γ : List (HF.Formula n)} (W : Fin n)
    (p : Pf Γ (finite W) 48)
    (use : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      AddSeed.Pf Δ (number 0) 0 → Pf Δ (contains W.succ 0) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+150) := by
  let N := number (0 : Fin (n+1))
  let H := contains W.succ 0
  let P := andF N H
  let Θ := P :: Γ.map (rename Fin.succ)
  have j := Force.comp (bind Γ P) (Force.comp (Force.addContext Θ N)
    (Force.addContext (N::Θ) H))
  have h : Pf Θ P 0 := get List.mem_cons_self
  have u := use j (AddSeed.get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have s : depth P ≤ 100 := of_decide_eq_true rfl
  have c := fit (s.trans (by decide))
  have t := (u.inlineProof (extra N (h.right c))).inlineProof (h.left c)
  exact pad (p.exE (q:=.bot) (p:=P) t (room (by rw [depth_ex];omega))
    (of_decide_eq_true rfl)) (by omega)

/-- Open the two existential witnesses, cut in the numerical guard,
    and specialise the resulting bound to this exact address. -/
theorem withCan {k : Nat} (s : depth good ≤ 1000) (ni : AddSeed.Pf Γ (number i) 0)
    (p : Pf Γ (can good i) k)
    (use : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ W l, Bounded Δ good W l →
      Pf Δ (.mem (g i) W) 0 → AddSeed.Pf Δ (.mem (g i) l) 0 → Pf Δ .bot d) :
    Pf Γ .bot (max k d + 1000) := by
  let H := HF.Formula.mem i.succ 0
  let R := accepts good (0 : Fin (n+1))
  let B := andF (finite 0) R
  let P := andF H B
  let Θ := P :: Γ.map (rename Fin.succ)
  have cost : depth (ex P) ≤ 1100 := canSize s i
  have sm : depth P ≤ 1100 := by rw [depth_ex] at cost;omega
  have sb : depth B ≤ 1100 := by unfold P at sm;rw [depth_and] at sm;omega
  have h : Pf Θ P 0 := get List.mem_cons_self
  have c := fit (sm.trans (by decide))
  have cb := fit (sb.trans (by decide))
  have core : Pf Θ .bot (d+850) := by
    have both : Pf Θ B 24 := h.right c
    refine pad (splitLimit (d:=d+700) 0 (both.left cb) ?_) (by omega)
    intro Δ e nl span
    let Y := HF.Formula.mem i.succ.succ 1
    let A := accepts good (1 : Fin (n+2))
    let Q := HF.Formula.mem i.succ.succ 0
    have add := Force.comp (Force.addContext Δ Y) (Force.addContext (Y::Δ) A)
    have all := Force.comp (Force.comp (bind Γ P) e) add
    have t : Bounded (A::Y::Δ) good 1 0 :=
      ⟨AddSeed.extra A (AddSeed.extra Y nl),extra A (extra Y span),get List.mem_cons_self⟩
    have x : Pf (A::Y::Δ) Y 0 := get (.tail _ List.mem_cons_self)
    have u := DecoderArithmetic.Values.num all ni
    have low := t.low (i:=i.succ.succ) (AddSeed.pad u (by decide)) x
    have j := Force.addContext (A::Y::Δ) Q
    have out := use (Force.comp all j) 1 0 (t.map j) (extra Q x) (AddSeed.get List.mem_cons_self)
    have ok := carry e (both.right cb)
    rw [renameAccepts] at ok
    have hit : Pf Δ Y 24 := carry e (h.left c)
    exact pad (((out.inlineProof low).inlineProof (extra Y ok)).inlineProof hit) (by omega)
  exact pad (p.exE (q:=.bot) (p:=P) core (room (cost.trans (by decide)))
    (of_decide_eq_true rfl)) (by omega)
end Root

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
