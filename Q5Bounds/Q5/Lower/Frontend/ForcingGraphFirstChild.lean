import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstExtract
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLower
import Q5Bounds.Q5.Lower.Frontend.CodeDecideChildren

/-! # Shorter lengths from the check graph already at the site

Only the actual children of the checked name are read. The graph at
that name already supplies both the lower ordinal and its check.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open Hierarchy.FirstHead (predicateDepth success withCheck withLength test)
open Force (checkAt)
open Q5Bounds.Choice (dcFormula)
open Line.Ground (beforeF)
open Atoms.EqLogic (active)
open Order.Compose.Joint.Simple (isOrdinal)

variable {Ω : List (HF.Formula 0)} {f : Fin 5 → Fin n}
    {y j : Fin n}

abbrev world (Ω : List (HF.Formula 0)) := withCheck (failureFrame Ω)

def dcAt (C D p y : Fin n) := tr p C D (fun _ => y) dcFormula

private def pred (P Q : HF.Formula 3) : HF.Formula 4 :=
  .imp (.mem 0 3) (.all (.imp (rename (three 0 1 1) P) (rename (three 2 3 0) Q)))

private theorem checkedEarlier {g : Fin 4 → Fin n}
    {P Q : HF.Formula 3} (sm : depth (pred P Q) ≤ 503)
    (pre : Pf Γ (rename g (beforeF (pred P Q))) 0)
    (hj : Pf Γ (.mem j (g 0)) 24) (small : Pf Γ (.mem j (g 3)) 542)
    (chk : Pf Γ (rename (three y j j) P) 512) :
    Pf Γ (rename (three (g 1) (g 2) y) Q) 560 := by
  have b : depth (rename g (beforeF (pred P Q))) ≤ 505 := by
    simp only [beforeF,depth_rename,depth]; omega
  rw [beforeF,rename] at pre
  have t := (pre.allE j).enlarge (max_le le_rfl
    (Hierarchy.FirstHead.fits (b.trans (by decide)))) le_rfl
  simp only [rename,Line.rename_comp] at t
  have u : Pf Γ ((HF.Formula.mem j (g 0)).imp
      (rename (Fin.cases j (g ∘ Fin.succ)) (pred P Q))) 2 := by
    have e : atSlot j ∘ Fin.cases 0 (Fin.succ ∘ g) ∘
        Fin.cases 0 (fun i : Fin 3 => i.succ.succ) = Fin.cases j (g ∘ Fin.succ) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [e] at t
    exact t
  have k := ap u hj
  have h : depth (rename (Fin.cases j (g ∘ Fin.succ)) (pred P Q)) ≤ 503 :=
    (depth_rename ..).le.trans sm
  rw [pred,rename,rename,rename] at k h
  have a := ((ap k small).allE y).enlarge (r:=K) (max_le le_rfl
    (by simp only [price,depth,K] at h ⊢; omega)) le_rfl
  simp only [rename,Line.rename_comp,SetArithmetic.three_map] at a
  exact pad (ap a chk) (by decide)

private theorem current (e : Force.extend f (world Ω) Γ) :
    Pf Γ (rename (f ∘ Fin.succ) (beforeF Hierarchy.FirstHead.predicate)) 0 ∧
    Pf Γ (.mem (f 1) (f 4)) 0 ∧
    Pf Γ (Q5Bounds.Theory.ordinalFormula (f 4)) 512 ∧
    Pf Γ (checkAt (f 0) (f 1)) 512 ∧ Order.EqEnv Γ := by
  have h : Force.extend Fin.succ (failureFrame Ω) (withLength (failureFrame Ω)) :=
    fun _ j => .tail _ (.tail _ (List.mem_map_of_mem j))
  have k : Force.extend Fin.succ (withLength (failureFrame Ω)) (world Ω) :=
    fun _ j => .tail _ (.tail _ (List.mem_map_of_mem j))
  have d := comp k e
  have l := comp h d
  have o : Pf Γ (rename ((f ∘ Fin.succ) ∘ Fin.succ) (allAt 2)) 0 :=
    get (l _ (.tail _ (.tail _ (.head _))))
  rw [allAt,Line.rename_comp] at o
  have p : Pf Γ (rename f test) 512 := get (e _ (.tail _ (.head _)))
  rw [test,Line.rename_comp,SetArithmetic.three_map] at p
  exact ⟨get (d _ (.tail _ (.head _))),get (d (.mem 0 3) (.head _)),isOrdinal o,p,
    failureEq.map l⟩

theorem earlierAt (e : Force.extend f (world Ω) Γ)
    (hj : Pf Γ (.mem j (f 1)) 24) (chk : Pf Γ (checkAt y j) 512)
    (v : Pf Γ (.mem p (f 2)) 512) :
    Pf Γ (dcAt (f 2) (f 3) p y) 600 := by
  obtain ⟨pre,i,ord,_,_⟩ := current e
  have h := checkedEarlier (P:=GraphKit.Checks.formula) (Q:=allForceDC) predicateDepth pre hj (Order.Compose.trans ord i hj) chk
  have g : depth (rename (three (f 2) (f 3) y) allForceDC) ≤ 500 :=
    (depth_rename ..).le.trans (by
      have u := Hierarchy.FirstHead.successDepth
      rwa [success,depth_rename] at u)
  change Pf Γ (rename (three (f 2) (f 3) y) allForceDC) 560 at h
  rw [allForceDC,rename] at h g
  have t := (h.allE p).enlarge (max_le le_rfl
    (Hierarchy.FirstHead.fits (g.trans (by decide)))) le_rfl
  rw [rename,rename,rename,rename,renameAtomic,renameAtomic] at t
  have z : atSlot p ∘ Fin.cases 0 (Fin.succ ∘ three (f 2) (f 3) y) ∘ Atomic.slots =
      (fun _ : Fin 1 => y) := funext (Fin.cases rfl fun i => i.elim0)
  rw [z] at t
  exact pad (ap t v) (by decide)

theorem childAt (e : Force.extend f (world Ω) Γ) {w : Force.Site n}
    (v : Pf Γ (.mem p (f 2)) 512) (a : Pf Γ (Atoms.EqLogic.active w p y (f 0)) 512) :
    Pf Γ (dcAt (f 2) (f 3) p y) 1600 := by
  obtain ⟨_,_,_,t,eq⟩ := current e
  have ch := Decide.Graph.decode eq t a
  let part := andF (HF.Formula.mem 0 (f 1).succ) (checkAt y.succ 0)
  let Θ := part :: Γ.map (rename Fin.succ)
  have h : Pf Θ part 0 := get (.head _)
  have sm : price part ≤ K := by
    have d := Decide.childDepth y (f 1)
    rw [Decide.childAt,depth_ex] at d
    exact Hierarchy.FirstHead.fits (by unfold part; omega)
  have i : Force.extend Fin.succ Γ Θ := fun _ k => .tail _ (List.mem_map_of_mem k)
  have z := earlierAt (comp e i) (h.left sm) (pad (h.right sm) (by decide)) (carry i v)
  have r : price (dcAt (f 2) (f 3) p y) + 64 ≤ K := by
    have u := Critical.forceDepth dcFormula p (f 2) (f 3) (fun _ => y)
    have c : depth dcFormula ≤ 100 := by decide +kernel
    apply Hierarchy.FirstHead.room
    exact u.trans (by omega)
  refine pad (ch.exE (e:=600) ?_ (Decide.childPrice y (f 1)) r) (by decide)
  rw [dcAt,renameAtomic]
  exact z

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end

