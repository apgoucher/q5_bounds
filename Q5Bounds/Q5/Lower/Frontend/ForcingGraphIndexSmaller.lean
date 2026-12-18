import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexInside
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexTight
import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankGraph

/-! A rank computation on the target supplies a rank for L below λ.
The separately chosen rank κ agrees with that value by uniqueness. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx lower)
open Uniform (inputScope)
open Graph (C up)
open GraphKit (ambient depth Clause levelFormula stageAbove boundedStage)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both)
open VonNeumannArithmetic (entry andF)
open Force (K)
open Stored (H D J imageOf six)
open GraphKit.Premise (aboveOmega)
open RawCollect (guardRank)
open Source.Forcing.Realize (dcStage)
variable {F : Ctx} {Γ : Assumptions F} {d h k n : Nat}
  {a c t : Idx F}

namespace Index
open GraphKit (rankFormula)
open SetArithmetic (two)
open private Stored.guardedForall from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
variable {G : Ctx} {x y u v e b : Idx F}

open private Stored.readAll Stored.readImp from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFunction
open private Stored.readMember Stored.readExists from Q5Bounds.Q5.Lower.Frontend.ForcingGraphDown
open Measure.Pinned (binary registered)
open SetArithmetic (rename)
open Force (Pf get)

open Order.Compose.Rho (rank renRank rankSize holds holdDepth gain)
open Force (ap pad carry)
open GraphKit (depth_and depth_ex)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem sameOutput {Ξ : List (HF.Formula n)} {i j a : Fin n}
    (u : Pf Ξ (rename Fin.elim0 (univalent rankFormula)) 0)
    (left : Pf Ξ (rank a i) 24) (right : Pf Ξ (rank a j) 0) : Pf Ξ (.eq i j) 32 := by
  change Pf Ξ (rename Fin.elim0 (.all (holds 0))) 0 at u
  have z := holdDepth (0 : Fin (0+1))
  unfold holds at u z
  have b := u.specialise a (capGap (by simp only [depth] at z ⊢; omega))
  have c := b.specialise i (capGap (by simp only [depth] at z ⊢; omega))
  have f := c.specialise j (capGap (by simp only [depth] at z ⊢; omega))
  simp only [rename,renRank] at f
  have law : Pf Ξ ((rank a i).imp ((rank a j).imp (.eq i j))) 6 := f
  exact pad (ap (ap law left) right) (by decide)

theorem useGain {Ξ : List (HF.Formula n)} {i j a : Fin n}
    (e : Order.EqEnv Ξ) (u : Pf Ξ (rename Fin.elim0 (univalent rankFormula)) 0)
    (k : Pf Ξ (rank a i) 0) (g : Pf Ξ (gain a j) 256) : Pf Ξ (.mem i j) 320 := by
  let A := andF (rank a.succ 0) (.mem 0 j.succ)
  let Δ := A :: Ξ.map (rename Fin.succ)
  have ext : Force.extend Fin.succ Ξ Δ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have h : Pf Δ A 0 := get List.mem_cons_self
  have s : depth A ≤ 100 := by
    have := rankSize a.succ 0
    simp only [A,depth_and,depth]; omega
  have uk := carry ext u
  rw [Line.rename_comp,show Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext fun i => i.elim0] at uk
  have kk := carry ext k
  rw [renRank] at kk
  have v := sameOutput uk (h.left (capGap (s.trans (by decide)))) kk
  have r := ap ((e.next A).mem v ((e.next A).refl j.succ)) (h.right (capGap (s.trans (by decide))))
  exact pad (g.exE (q:=.mem i j) r (fitsGap (by rw [depth_ex]; change depth A + 3 ≤ _; omega))
    (of_decide_eq_true rfl)) (by decide)

private def smallerSites : Fin 4 → Idx frame :=
  Fin.cases (arrive L) (Fin.cases target (Fin.cases kappa (fun _ => lambda)))

private def smallerFacts : List (HF.Formula 4) :=
  [rename Fin.elim0 (univalent rankFormula),rank 0 2,rank 1 3,.mem 0 1]
private def smallerTheory := smallerFacts ++ Stored.theory 4

private theorem smallerInputs (u : Tight)
    (l : D scope (mem (arrive L) target) (ceiling-2000)) :
    Stored.S scope smallerSites smallerTheory (ceiling-2000) := by
  have hk := ((readRank (P:=Third.scope) (up L)).1.lift .raw).weaken (ranked (up Third.Y))
  have ht := (readRank (P:=leftCtx) (up Third.Y)).1
  have hl := (((((liveL.lift .raw).weaken Third.law).lift .raw).weaken (ranked (up L))).lift .raw
    |>.weaken (ranked (up Third.Y)))
  have hy := (((Third.live.lift .raw).weaken (ranked (up L))).lift .raw).weaken (ranked (up Third.Y))
  have live : ∀ i, H scope (smallerSites i) (ceiling-2000) :=
    Fin.cases (Stored.grow hl) (Fin.cases (Stored.grow hy)
      (Fin.cases (Stored.grow hk) (fun _ => Stored.grow ht)))
  have s := Stored.init eqLaws (d:=ceiling-2000) (by decide) smallerSites live
  refine ⟨live,?_⟩
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · rw [Line.read_ambient]
    simp only [smallerFacts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · rw [Local.ambientRename,
        show (nm ∘ smallerSites) ∘ (Fin.elim0 : Fin 0 → Fin 4) = Fin.elim0 from funext fun i => i.elim0]
      exact u
    · rw [Order.Compose.Rho.rank,binary,Local.ambientRename,SetArithmetic.two_map]
      have h := ((readRank (P:=Third.scope) (up L)).2.lift .raw).weaken (ranked (up Third.Y))
      rw [Compose.weaken,value,binaryMap] at h
      exact Stored.grow h
    · rw [Order.Compose.Rho.rank,binary,Local.ambientRename,SetArithmetic.two_map]
      exact Stored.grow (readRank (P:=leftCtx) (up Third.Y)).2
    · exact l
  · exact s.facts _ h

theorem smallerWith (u : Tight) (l : D scope (mem (arrive L) target) (ceiling-2000)) :
    D scope (mem kappa lambda) ceiling := by
  have e : Order.EqEnv smallerTheory :=
    (Stored.env 4).weaken fun _ h => List.mem_append_right _ h
  have g := Order.Compose.Rho.lower (t:=0) (s:=1) (u:=3) e
    (get (.tail _ (.tail _ (.head _)))) (get (.tail _ (.tail _ (.tail _ (.head _)))))
  have r := useGain (i:=2) e (get (.head _)) (get (.tail _ (.head _))) g
  have t := r.transport le_rfl (smallerInputs u l)
  rw [Line.read_ambient] at t
  exact Stored.grow t

theorem smaller (u : Tight) : D scope (mem kappa lambda) ceiling :=
  smallerWith u levelMember

end Index
end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early
end
