import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSite

/-! The two intermediate images in the graph matrix. Keep them local.
Their existence is part of the finite graph, not a new ground axiom. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open SetArithmetic (rename)
open GraphKit
open GraphKit.Orders (regularF)
open Force (Pf K get carry comp pad)
open Q5Bounds.Frontend.SetProof.Order
open private Given Given.mk Given.size Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private matrixDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private Line.rename_comp Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m u h d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {j : Fin 8 → Fin n} {f : Fin n → Fin m} {l z y : Fin n}

def stageAt (l : Fin n) : HF.Formula n := rename (fun _ => l) dcStage

structure Saddle (Γ : List (HF.Formula n)) (j : Fin 8 → Fin n) (l z y : Fin n) : Prop where
  ls : Pf Γ (stageAt l) 192
  zs : Pf Γ (stageAt z) 192
  ys : Pf Γ (stageAt y) 192
  kz : Pf Γ (.mem (j 1) z) 192
  zl : Pf Γ (.mem z l) 192
  ly : Pf Γ (.mem l y) 192
  yt : Pf Γ (.mem y (j 3)) 192
  lu : Pf Γ (.mem l (j 2)) 192
  low : Pf Γ (entry (j 0) (j 1) l) 192
  high : Pf Γ (entry (j 0) l (j 3)) 192
  center : Pf Γ (entry (j 0) z y) 192

theorem moveStage (i : Force.extend f Γ Δ) (t : Pf Γ (stageAt l) d) :
    Pf Δ (stageAt (f l)) d := by
  have r := carry i t
  rw [stageAt,Line.rename_comp] at r
  exact r

theorem Saddle.map (t : Saddle Γ j l z y) (i : Force.extend f Γ Δ) :
    Saddle Δ (f ∘ j) (f l) (f z) (f y) :=
  ⟨moveStage i t.ls, moveStage i t.zs, moveStage i t.ys,carry i t.kz,carry i t.zl,
    carry i t.ly,carry i t.yt,carry i t.lu,carry i t.low,carry i t.high,carry i t.center⟩

theorem stageRegular (t : Pf Γ (stageAt l) 192) : Pf Γ (regularF l) 512 := by
  let g : Fin 1 → Fin n := fun _ => l
  have a : Given Γ (rename g dcStage) 192 := Given.mk t
    ((depth_rename ..).le.trans (Critical.stageDepth.trans (by decide)))
  have b := Given.left (Given.split a)
  exact pad (Given.pf (Given.left (Given.split (Given.right (Given.split b))))) (by decide)

private theorem oneBinder {P : HF.Formula (u+1)} {σ : Fin u → Fin n}
    (x : Given Γ (rename σ (ex P)) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a, Given Δ (rename (Fin.cases a (f ∘ σ)) P) 0 → Pf Δ .bot h) :
    Pf Γ .bot (max d h + 48) := by
  rw [Line.rename_ex] at x
  let R := rename (Fin.cases 0 (Fin.succ ∘ σ)) P
  have ext : Force.extend Fin.succ Γ (R :: Γ.map (rename Fin.succ)) :=
    fun _ h => .tail _ (List.mem_map_of_mem h)
  have sz : depth (ex R) ≤ 710 := Given.size x
  have s : depth R ≤ 710 := by rw [depth_ex] at sz; omega
  have b := go ext 0 (Given.mk (get List.mem_cons_self) s)
  exact (Given.pf x).exE (q:=.bot) b (by change price (ex R) + 64 ≤ K; rw [price]; unfold K; omega) (of_decide_eq_true rfl)

private theorem openRaw {σ : Fin 11 → Fin n}
    (b : Given Γ (rename σ Premise.bridgeBody) 0) :
    Saddle Γ (fun i => σ i.succ.succ.succ) (σ 2) (σ 1) (σ 0) := by
  have c := Given.left (Given.split b)
  have a := Given.right (Given.split b)
  have p := Given.left (Given.split a)
  have k := Given.right (Given.split a)
  have reg {i : Fin 11} {d : Nat} (t : Given Γ (rename σ (Premise.atIndex dcStage i)) d)
      (sz : d ≤ 192) : Pf Γ (stageAt (σ i)) 192 := by
    rw [Premise.atIndex,Line.rename_comp] at t
    exact pad (Given.pf t) sz
  have c' := Given.right (Given.split c)
  have p' := Given.right (Given.split p)
  have s := Given.right (Given.split p')
  have s' := Given.right (Given.split s)
  have k' := Given.right (Given.split k)
  exact ⟨reg (Given.left (Given.split c)) (by decide),
    reg (Given.left (Given.split c')) (by decide),
    reg (Given.right (Given.split c')) (by decide),
    pad (Given.pf (Given.left (Given.split p))) (by decide),
    pad (Given.pf (Given.left (Given.split p'))) (by decide),
    pad (Given.pf (Given.left (Given.split s))) (by decide),
    pad (Given.pf (Given.left (Given.split s'))) (by decide),
    pad (Given.pf (Given.right (Given.split s'))) (by decide),
    pad (Given.pf (Given.left (Given.split k))) (by decide),
    pad (Given.pf (Given.left (Given.split k'))) (by decide),
    pad (Given.pf (Given.right (Given.split k'))) (by decide)⟩

theorem withSaddle (x : Pf Γ (rename j matrix) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l z y, Saddle Δ (f ∘ j) l z y → Pf Δ .bot d) :
    Pf Γ .bot (d+1024) := by
  have a := Given.mk x ((depth_rename ..).le.trans (matrixDepth.trans (by decide)))
  have b := Given.right (Given.split a)
  have c := Given.right (Given.split b)
  have r := Given.left (Given.split c)
  have s := Given.right (Given.split (Given.left (Given.split r)))
  apply pad (oneBinder (h:=d+96) s ?_) (by omega)
  intro m Δ f i l q
  apply pad (oneBinder (h:=d+48) q ?_) (by omega)
  intro k Θ g o z t
  apply pad (oneBinder (h:=d) t ?_) (by omega)
  intro a Λ v w y p
  exact go (comp i (comp o w)) (v (g l)) (v z) y (openRaw p)

theorem withExpandedSaddle {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)}
    (i : Force.extend α (HeadSite.expanded Ω) Γ)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ l z y, Saddle Δ (f ∘ α ∘ HeadSite.graphSlots) l z y → Pf Δ .bot d) :
    Pf Γ .bot (d+1024) := by
  have t := carry i (HeadSite.full Ω)
  rw [Line.rename_comp] at t
  exact withSaddle t go

end Q5Bounds.Frontend.SetProof.Prepared.Bearing
end
