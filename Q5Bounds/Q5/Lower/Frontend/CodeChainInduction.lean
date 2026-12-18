import Q5Bounds.Q5.Lower.Frontend.CodeChainActive

/-! # Induction on active children by two strengthenings of ordinary induction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation.Chain
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge comp)
open Line.Ground (beforeF progressiveF inductionF)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ : Fin r → Fin n} {u : HF.Formula (r+1)}

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open SetProof.Order (EqEnv extra)

def children (w : Site r) (u : HF.Formula (r+1)) : HF.Formula (r+1) :=
  let s := ((w.map Fin.succ).map Fin.succ).map Fin.succ
  .all (.all (.imp (Atoms.EqLogic.active s 0 1 2)
    (eval u (fun i => i.succ.succ.succ) 1)))

def activeProgress (w : Site r) (u : HF.Formula (r+1)) : HF.Formula r :=
  .all (.imp (children w u) u)

def principle (w : Site r) (u : HF.Formula (r+1)) : HF.Formula r :=
  .imp (activeProgress w u) (.all u)

theorem evalZero (u : HF.Formula (r+1)) : eval u Fin.succ 0 = u := by
  rw [eval,show (Fin.cases 0 Fin.succ : Fin (r+1) → Fin (r+1)) = id
    from funext (Fin.cases rfl fun _ => rfl),renameId]

variable {s : Site r} {Λ : List (HF.Formula (r+1))} {Θ : List (HF.Formula r)}

theorem childrenDepth (s : Site r) (a : depth u ≤ 2^250) :
    depth (children s u) ≤ 2^250 + 3 := by
  have i := Atoms.EqLogic.activeDepth (((s.map Fin.succ).map Fin.succ).map Fin.succ) 0 1 2
  simp only [children,depth,evalDepth]
  omega

private theorem recover (eqs : EqEnv Λ) (a : depth u ≤ 2^250)
    (ih : Pf Λ (beforeF (box (box u))) 0) : Pf Λ (children s u) 365 := by
  let a₀ := Atoms.EqLogic.active (((s.map Fin.succ).map Fin.succ).map Fin.succ) 0 1 2
  let Δ := a₀ :: (Λ.map (rename Fin.succ)).map (rename Fin.succ)
  have g : Force.extend Fin.succ Λ (Λ.map (rename Fin.succ)) :=
    fun _ h => List.mem_map_of_mem h
  have i : Force.extend (Fin.succ ∘ Fin.succ) Λ Δ := comp g Atoms.Mem.bind
  have h : Pf Λ (eval (beforeF (box (box u))) Fin.succ 0) 0 := by rwa [evalZero]
  have b : Pf Δ (eval u (fun t => t.succ.succ.succ) 1) 355 :=
    viaActive (eqs.map i) a (carryEval i h) (get (u:=a₀) List.mem_cons_self)
  have dep := childrenDepth s a
  apply b.impI.allI.allI.enlarge _ le_rfl
  simp only [price,children,depth] at dep ⊢
  unfold a₀ K
  omega

private theorem strengthen (a : depth u ≤ 2^250) (b : Pf Λ u d)
    (ih : Pf Λ (beforeF (box (box u))) 0) : Pf Λ (box (box u)) (d+114) := by
  have h₁ := boxDepth u
  have h₂ := boxDepth (box u)
  rw [← evalZero u] at b
  rw [← evalZero (beforeF (box (box u)))] at ih
  have v := trim (by omega) (by omega) ih
  have t := trim (by omega) (by omega) v
  rw [← evalZero (box (box u))]
  exact pad (joinBox (by omega) (joinBox (by omega) b t) v) (by omega)

private theorem step (eqs : EqEnv Θ) (a : depth u ≤ 2^250)
    (g : Pf Θ (activeProgress s u) 0) :
    Pf Θ (progressiveF (box (box u))) 486 := by
  let p := beforeF (box (box u))
  let Δ := p :: Θ.map (rename Fin.succ)
  have ih : Pf Δ p 0 := get List.mem_cons_self
  have dep := childrenDepth s a
  have k : price (activeProgress s u) ≤ K := by
    simp only [price,activeProgress,depth,K]; omega
  have x := extra p (g.fresh.enlarge (max_le le_rfl k) le_rfl)
  have q := ap x (recover (s:=s) (eqs.next p) a ih)
  have h := strengthen a q ih
  have z := boxDepth u
  have z' := boxDepth (box u)
  apply h.impI.allI.enlarge
  · simp only [price,depth,p,beforeF,depth_rename,K]
    omega
  · decide

private theorem project (a : depth u ≤ 2^250) (h : Pf Θ (.all (box (box u))) d) :
    Pf Θ (.all u) (d+54) := by
  have z := boxDepth u
  have z' := boxDepth (box u)
  have k : price (.all (box (box u))) ≤ K := by simp only [price,depth,K]; omega
  have b := h.fresh.enlarge (max_le le_rfl k) le_rfl
  rw [← evalZero (box (box u))] at b
  have v := (splitBox (by omega) (splitBox (by omega) b).1).1
  rw [evalZero] at v
  apply v.allI.enlarge _ le_rfl
  simp only [price,depth,K]
  omega

theorem ofOrdinary (eqs : EqEnv Θ) (a : depth u ≤ 2^250)
    (ord : Pf Θ (inductionF (box (box u))) d) :
    Pf Θ (principle s u) (d+1024) := by
  let p := activeProgress s u
  have g : Pf (p :: Θ) p 0 := get List.mem_cons_self
  have e := step (eqs.push p) a g
  have b := ap (extra p ord) e
  have dep := childrenDepth s a
  apply (project a b).impI.enlarge
  · simp only [p,activeProgress,price,depth,K]
    omega
  · omega

end Q5Bounds.Frontend.SetProof.Foundation.Chain
end
