import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexPending

/-! # Closure at the fixed section

A registered single-valued operation takes fixed arguments to fixed
outputs. Read membership backwards along both section edges to recover
a member of the original section. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open SetArithmetic (rename two)
open Measure.Pinned (binary registered image renBinary)
open Force (Pf K pad ap get carry comp)
open Order.Compose (Hit Goal done sub renSub)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {E W R L Y x u : Fin n} {P : HF.Formula 2}

def closedAt (P : HF.Formula 2) (L : Fin n) := HF.Formula.all (.all
  (.imp (.mem 1 L.succ.succ) (.imp (binary P 0 1) (.mem 0 L.succ.succ))))

theorem closedMap (f : Fin n → Fin m) (P : HF.Formula 2) (L : Fin n) :
    rename f (closedAt P L) = closedAt P (f L) := by
  simp only [closedAt,rename,renBinary]; rfl

theorem closedSize (h : depth P ≤ 300) (L : Fin n) : depth (closedAt P L) ≤ 320 := by
  simp only [closedAt,depth,binary,depth_rename]; omega

theorem applyClosed (h : depth P ≤ 300) (rule : Pf Γ (closedAt P L) 0)
    (a : Pf Γ (.mem x L) d) (b : Pf Γ (binary P u x) d) : Pf Γ (.mem u L) (d+6) := by
  have c : Hit Γ (closedAt P L) 0 := ⟨rule,(closedSize h _).trans (by decide)⟩
  have t := c.atSlot x
  simp only [rename,renBinary] at t
  have m := t.atSlot u
  simp only [rename,renBinary] at m
  exact pad ((m.ap a).ap b).pf (by omega)

structure Section (Γ : List (HF.Formula n)) (E W R L Y : Fin n) : Prop where
  back : Pf Γ (covered E R) 0
  test : Pf Γ (registered E (.move (.mem 0 1 : HF.Formula 2))) 0
  wr : Pf Γ (entry E W R) 0
  ly : Pf Γ (entry E L Y) 0
  includeW : Pf Γ (sub W Y) 0
  fixed : Pf Γ (fixedOn E L) 0

theorem Section.map (s : Section Γ E W R L Y) (i : Force.extend f Γ Δ) :
    Section Δ (f E) (f W) (f R) (f L) (f Y) :=
  ⟨carry i s.back,renLaw _ i s.test,carry i s.wr,carry i s.ly,carry i s.includeW,carry i s.fixed⟩

private theorem Section.fixedPoint (s : Section Γ E W R L Y)
    (uu : Pf Γ (entry E u u) 1203) : Pf Γ (.mem u L) 1500 := by
  have img : Pf Γ (image E u) 1215 :=
    Deriv.exI (p:=entry E.succ u.succ 0) u uu (of_decide_eq_true rfl)
  have high : Pf Γ (.mem u R) 1216 :=
    ap (u:=image E u) (v:=.mem u R)
      ((s.back.allE u).enlarge (of_decide_eq_true rfl) le_rfl) img
  have w := applyTwo (P:=.mem 0 1) (by decide) s.test uu (pad s.wr (by decide))
  have l := applyTwo (P:=.mem 0 1) (by decide) s.test uu (pad s.ly (by decide))
  have wr : Pf Γ ((HF.Formula.mem u R).imp (.mem u W)) 1327 :=
    w.right (of_decide_eq_true rfl)
  have ly : Pf Γ ((HF.Formula.mem u Y).imp (.mem u L)) 1327 :=
    l.right (of_decide_eq_true rfl)
  have inc : Pf Γ ((HF.Formula.mem u W).imp (.mem u Y)) 2 :=
    (s.includeW.allE u).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap ly (ap inc (ap wr high))) (by decide)

theorem Section.close (s : Section Γ E W R L Y) (a : FunctionAt Γ E P)
    (mx : Pf Γ (.mem x L) 0) (b : Pf Γ (binary P u x) 0) : Pf Γ (.mem u L) 1500 := by
  have c : Pf Γ (entry E x x) 3 := ap (u:=.mem x L) (v:=entry E x x)
    ((s.fixed.allE x).enlarge (of_decide_eq_true rfl) le_rfl) mx
  let j := entry E x x
  have i : Force.extend id Γ (j :: Γ) := by
    intro p hp
    rw [renameId]
    exact .tail _ hp
  have z := (a.map i).arrow (x:=x) (y:=x) (u:=u) (v:=u)
    (get List.mem_cons_self) (Order.extra _ b) (Order.extra _ b)
  exact s.fixedPoint (z.inlineProof c)

theorem Section.closure (s : Section Γ E W R L Y) (a : FunctionAt Γ E P)
    (small : depth P ≤ 300) : Pf Γ (closedAt P L) 1512 := by
  let p := HF.Formula.mem (1 : Fin (n+2)) L.succ.succ
  let q := binary P (0 : Fin (n+2)) 1
  let Ω := q :: p :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have j : Force.extend (Fin.succ ∘ Fin.succ) Γ Ω := by
    intro r hr
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hr)))
  have t := (s.map j).close (x:=1) (u:=0) (a.map j)
    (get (.tail _ (.head _))) (get (.head _))
  have y : Order.Compose.Goal Γ (closedAt P L) 1512 := (done t).imp.imp.all.all
  exact y ((closedSize small _).trans (by decide))

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap
end
