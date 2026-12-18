import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRules

/-! # One ambient huge pair yields the relativized superhuge sentence

The first reflected source stays fixed while the second ordinal bound
varies. All witnesses are bound in the ordinary deduction before forcing.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Q5.Lower
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open CodeInduction
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n : Nat} {Γ : List (HF.Formula n)} {u k l b a g : Fin n}

private theorem atRow (Γ : List (HF.Formula n)) (p : HF.Formula (n+1)) :
    Force.extend Fin.succ Γ (p :: Γ.map (rename Fin.succ)) :=
  fun _ i => .tail _ (List.mem_map_of_mem i)

private theorem secondWitness (s : Ready Γ u k l) (x : Pr Γ (.mem a k) 64)
    (q : Pr Γ (ex (nextRow g a k)) 160) :
    Pr Γ (ask u (pick u g a)) 224 := by
  have i := depthInner
  have v := depthBig
  let Δ := nextRow g a k :: Γ.map (rename Fin.succ)
  have j := atRow Γ (nextRow g a k)
  have l' := s.map j
  have h : Pr Δ (nextRow g a k) 0 := take List.mem_cons_self
  have size : price (nextRow g a k) ≤ R :=
    cost (by simp only [nextRow,depth_and,depth,big,depth_rename]; omega)
  have sub : price (andF (.mem 0 k.succ) (big a.succ 0)) ≤ R :=
    cost (by simp only [depth_and,depth,big,depth_rename]; omega)
  have gt := h.left size
  have upper := (h.right size).left sub
  have pair := (h.right size).right sub
  have ha : Pr Δ (.mem a.succ k.succ) 64 := move j x
  have old := l'.old (pad upper (show 48 ≤ 64 by decide))
  have inside := l'.descend (l'.old ha) old pair
  have row := gt.andI inside (cost (by simp only [depth_and,depth,inner,depth_rename]; omega))
  have go : Pr Δ (rename Fin.succ (ask u (pick u g a))) 176 := by
    rw [atAsk]
    have lift : rename (Fin.cases 0 (Fin.succ ∘ Fin.succ)) (pick u g a) =
        pick u.succ g.succ a.succ := by
      rw [pick,Line.rename_and,rename,atInner]; rfl
    rw [lift]
    refine pad (askI 0 old (v:=pick u.succ g.succ a.succ) (e:=99) ?_ ?_) (by decide)
    · rw [pick,Line.rename_and,rename,atInner]
      exact row
    · simp only [ask,pick,inner,depth_and,depth,depth_rename]; omega
  exact q.exE go
    (room (by simp only [nextRow,depth_ex,depth_and,depth,big,depth_rename]; omega))
    (room (by simp only [ask,pick,inner,depth_and,depth,depth_rename]; omega))

theorem targets (s : Ready Γ u k l) (x : Pr Γ (.mem a k) 64)
    (source : Pr Γ (big a k) 64) : Pr Γ (later u a) 232 := by
  have j := into Γ u
  have h := s.map j
  have ha : Pr (branch Γ u) (.mem a.succ k.succ) 64 := move j x
  have b := move j source
  rw [atBig] at b
  have q := h.target (pad s.bound (show 8 ≤ 64 by decide)) ha b
  have i := depthInner
  exact close (secondWitness h ha q)
    (by simp only [ask,pick,inner,depth_and,depth,depth_rename]; omega)

private theorem firstWitness (s : Ready Γ u k l) (q : Pr Γ (ex (firstRow b k)) 104) :
    Pr Γ (ask u (choose u b)) 368 := by
  have v := depthBig
  let Δ := firstRow b k :: Γ.map (rename Fin.succ)
  have j := atRow Γ (firstRow b k)
  have l' := s.map j
  have h : Pr Δ (firstRow b k) 0 := take List.mem_cons_self
  have size : price (firstRow b k) ≤ R :=
    cost (by simp only [firstRow,depth_and,depth,big,depth_rename]; omega)
  have sub : price (andF (.mem 0 k.succ) (big 0 k.succ)) ≤ R :=
    cost (by simp only [depth_and,depth,big,depth_rename]; omega)
  have gt := h.left size
  have upper := (h.right size).left sub
  have pair := (h.right size).right sub
  have old := l'.old upper
  have next := targets l' (pad upper (by decide)) (pad pair (by decide))
  have i := laterDepth u.succ 0
  have row := gt.andI next (cost (by simp only [depth_and,depth]; omega))
  have go : Pr Δ (rename Fin.succ (ask u (choose u b))) 320 := by
    rw [atAsk]
    have lift : rename (Fin.cases 0 (Fin.succ ∘ Fin.succ)) (choose u b) =
        choose u.succ b.succ := by
      rw [choose,Line.rename_and,rename,later_map]; rfl
    rw [lift]
    refine pad (askI 0 old (v:=choose u.succ b.succ) (e:=256) ?_ ?_) (by decide)
    · rw [choose,Line.rename_and,rename,later_map]
      exact row
    · have a := laterDepth u.succ.succ 0
      simp only [ask,choose,depth_and,depth]; omega
  exact q.exE go
    (room (by simp only [firstRow,depth_ex,depth_and,depth,big,depth_rename]; omega))
    (room (by simp only [ask,choose,depth_and,depth]; omega))

theorem reflect (s : Ready Γ u k l) : Pr Γ (conclusion u) 376 := by
  have h := s.map (into Γ u)
  have i := laterDepth u.succ.succ 0
  exact close (firstWitness h (h.source s.bound))
    (by simp only [ask,choose,depth_and,depth]; omega)

theorem ordinary : Pr (inputs (0 : Fin 3) 1 2) (conclusion 0) 376 :=
  reflect (k:=1) (l:=2) (fun _ i => i)

open Q5Bounds.Choice.Relativize (rel)

def inRank := rel Superhuge.unbounded (0 : Fin 1) Fin.succ

theorem rankDepth : depth inRank ≤ 530 := by
  rw [inRank, ← conclusion_exact]
  exact conclusionDepth 0

end Q5Bounds.Frontend.SetProof.Measure
end
