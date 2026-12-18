import Q5Bounds.Q5.Lower.Frontend.CodeExtractOpen
import Q5Bounds.Q5.Lower.Frontend.CodeForceAtoms
import Q5Bounds.Q5.Lower.Frontend.CodeSetForceDown

/-! # Ground decisions for a name forced to be a number

A decision consists of a ground number, its live check name, and a stronger
condition forcing equality. No matrix or proof code enters this formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open private Line.rename_comp Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

variable {n d e : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x : Fin n}
    {goal : HF.Formula n}

def checkAt (y a : Fin n) := rename (three y a a) GraphKit.Checks.formula

def selection (w : Site n) (p x t y a : Fin n) :=
  andF (valid w t) <| andF (edge w t p) <| andF (number a) <|
    andF (checkAt y a) <| andF (named w y) (tr w t (two x y) (.eq 0 1))

private def skip (i : Fin n) : Fin (n+3) := i.succ.succ.succ

def decision (w : Site n) (p x : Fin n) :=
  ex (ex (ex (selection (w.map skip) (skip p) (skip x) 0 1 2)))

private theorem selectionDepth (w : Site n) (p x t y a : Fin n) :
    depth (selection w p x t y a) ≤ 1100 := by
  have g : depth (number a) ≤ 1000 := by
    have l := depth_rename (fun _ : Fin 1 => a) (number 0)
    rw [Line.rename_number] at l
    exact l.le.trans (by decide +kernel)
  have c : depth (checkAt y a) ≤ 430 := (depth_rename _ _).le.trans GraphKit.Checks.small
  have link : depth (edge w t p) = 24 := rfl
  have eq : depth (tr w t (two x y) (.eq 0 1)) ≤ 86 :=
    Line.Ground.depth_bound (.eq 0 1 : HF.Formula 2) t w.carrier w.order w.names (two x y)
  simp only [selection,depth_and,valid,named,depth]
  omega

theorem decisionDepth (w : Site n) (p x : Fin n) :
    depth (decision w p x) ≤ 1110 := by
  have := selectionDepth (w.map skip) (skip p) (skip x) 0 1 2
  simp only [decision,depth_ex]
  omega

private theorem addSlot (Γ : List (HF.Formula n)) (a : HF.Formula (n+1)) :
    extend Fin.succ Γ (a :: Γ.map (rename Fin.succ)) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

private theorem openThree {a : HF.Formula (n+3)}
    (room : price goal + 64 ≤ K) (cheap : price (ex (ex (ex a))) + 64 ≤ K)
    (h : Pf Γ (ex (ex (ex a))) e)
    (k : ∀ {Δ : List (HF.Formula (n+3))},
      extend skip Γ Δ → Pf Δ a 0 → Pf Δ (rename skip goal) d) :
    Pf Γ goal (max d e + 144) := by
  let Δ := ex (ex a) :: Γ.map (rename Fin.succ)
  let Λ := ex a :: Δ.map (rename Fin.succ)
  have i := addSlot Γ (ex (ex a))
  have j := addSlot Δ (ex a)
  have l := addSlot Λ a
  have out := k (comp (comp i j) l) (get List.mem_cons_self)
  have final : Pf (a :: Λ.map (rename Fin.succ)) (rename Fin.succ (rename Fin.succ (rename Fin.succ goal))) d := by
    rw [Line.rename_comp,Line.rename_comp]
    exact out
  have z : Pf Λ (ex a) 0 := get List.mem_cons_self
  have y : Pf Δ (ex (ex a)) 0 := get List.mem_cons_self
  have one := z.exE (q:=rename Fin.succ (rename Fin.succ goal)) final
    (by simp only [price,depth_ex] at cheap ⊢; omega)
    (by simpa only [price,depth_rename] using room)
  have two := y.exE (q:=rename Fin.succ goal) one
    (by simp only [price,depth_ex] at cheap ⊢; omega)
    (by simpa only [price,depth_rename] using room)
  exact pad (h.exE two cheap room) (by omega)

/-- All six fields become ordinary low-height hypotheses in the fresh scope. -/
theorem openDecision (room : price goal + 64 ≤ K) (h : Pf Γ (decision w p x) e)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, extend f Γ Δ →
      ∀ a y t, Pf Δ (valid (w.map f) t) T → Pf Δ (edge (w.map f) t (f p)) T →
      Pf Δ (number a) T → Pf Δ (checkAt y a) T → Pf Δ (named (w.map f) y) T →
      Pf Δ (tr (w.map f) t (two (f x) y) (.eq 0 1)) T → Pf Δ (rename f goal) d) :
    Pf Γ goal (max d e + 144) := by
  have cheap : price (decision w p x) + 64 ≤ K := by
    have := decisionDepth w p x
    unfold price K
    omega
  unfold decision at h cheap
  apply openThree room cheap h
  intro Δ i sel
  have s := selectionDepth (w.map skip) (skip p) (skip x) 0 1 2
  simp only [selection,depth_and] at s
  unfold selection at sel
  have small : ∀ {a : HF.Formula (n+3)}, depth a ≤ 1100 → price a ≤ K := by
    intro a ha
    unfold price K
    omega
  have rest := sel.right (small (by simp only [depth_and]; omega))
  have rest' := rest.right (small (by simp only [depth_and]; omega))
  have tail := rest'.right (small (by simp only [depth_and]; omega))
  have last := tail.right (small (by simp only [depth_and]; omega))
  apply body i 2 1 0
  · exact pad (sel.left (small (by simp only [depth_and]; omega))) (by decide)
  · exact pad (rest.left (small (by simp only [depth_and]; omega))) (by decide)
  · exact pad (rest'.left (small (by simp only [depth_and]; omega))) (by decide)
  · exact pad (tail.left (small (by simp only [depth_and]; omega))) (by decide)
  · exact pad (last.left (small (by simp only [depth_and]; omega))) (by decide)
  · exact pad (last.right (small (by simp only [depth_and]; omega))) (by decide)

/-- The sole numeral decision law concerns a single name at a valid condition. -/
def decisionLaw (w : Site n) (p x : Fin n) :=
  (valid w p).imp ((named w x).imp
    ((tr w p (fun _ : Fin 1 => x) (number 0)).imp (decision w p x)))

def Decisions (Γ : List (HF.Formula n)) (w : Site n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    extend f Γ Δ → ∀ p x, Pf Δ (decisionLaw (w.map f) p x) (2^248)

theorem Decisions.map {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (law : Decisions Γ w) (i : extend f Γ Δ) : Decisions Δ (w.map f) :=
  fun j => law (comp i j)

theorem Decisions.apply {r : Nat} {σ : Fin r → Fin n}
    (law : Decisions Γ w) (v : Pf Γ (valid w p) (T+64))
    (c : Pf Γ (named w x) (T+64))
    (h : Pf Γ (tr w p (Fin.cases x σ) (number 0)) (T+64)) :
    Pf Γ (decision w p x) (2^248+3) := by
  have num : tr w p (Fin.cases x σ) (number 0) =
      tr w p (fun _ : Fin 1 => x) (number 0) := by
    have eq := Line.Ground.translateRename (number (0 : Fin 1))
      (fun _ => (0 : Fin (r+1))) p w.carrier w.order w.names (Fin.cases x σ)
    rw [Line.rename_number] at eq
    exact eq
  rw [num] at h
  exact pad (ap (ap (ap (law (sameContext Γ) p x) v) c) h) (by decide)

/-- Cut the proof of validity once before descent. -/
theorem decisionDown {r : Nat} {σ : Fin r → Fin n} {u : HF.Formula r} {t : Fin n}
    (laws : Laws Γ w) (small : depth u ≤ 2^244) (vp : Pf Γ (valid w p) (T+64))
    (vt : Pf Γ (valid w t) T) (link : Pf Γ (edge w t p) T)
    (h : Pf Γ (tr w p σ u) (T+64)) :
    Pf Γ (tr w t σ u) (2^248) := by
  have i := addContext Γ (valid w p)
  have result := down (laws.map i) (small.trans (by decide : 2^244 ≤ B+3))
    (p:=p) (get List.mem_cons_self) (carryValid i vt)
    (pad (carryEdge i link) (by omega)) (carryTr i h)
  apply (vp.cut result).enlarge
  · have a : depth (tr (w.map id) (id t) (id ∘ σ) u) ≤ 86 + 4 * depth u := Line.Ground.depth_bound ..
    simp only [price,valid,depth,K]
    omega
  · unfold T
    omega

end Q5Bounds.Frontend.SetProof.Force
end
