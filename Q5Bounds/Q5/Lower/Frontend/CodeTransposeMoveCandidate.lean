import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveInduct
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMoveRank

/-! # Entries of the union of admissible offset graphs

Separate codes in the ambient level M. A code of an actual entry of an
admissible graph is in M because both endpoints are below the coordinate.
No bound is needed for the graph witnessing the Separation predicate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit Goal done iffF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M b τ β G E u v z : Fin n} {Q : HF.Formula n}

def potential (τ β u v : Fin n) :=
  ex (andF (Table.admissible 0 τ.succ β.succ) (entry 0 u.succ v.succ))

theorem potentialDepth (τ β u v : Fin n) : depth (potential τ β u v) ≤ 100 := by
  simp only [potential,depth_ex,depth_and,Table.depGraph,Table.depEntry]
  decide

theorem renPotential (f : Fin n → Fin m) :
    rename f (potential τ β u v) = potential (f τ) (f β) (f u) (f v) := by
  simp only [potential,Line.rename_ex,Line.rename_and,Table.renAdm]
  rfl

/-- The ambient level and the exact equation supplied by Separation. -/
def Candidate (Γ : List (HF.Formula n)) (E τ β : Fin n) : Prop :=
  ∃ b M, CheckRank.Frame Γ b M ∧ Pf Γ (.mem τ b) 0 ∧ Pf Γ (candidates E M τ β) 0

private theorem equationDepth (E M τ β : Fin n) : depth (candidates E M τ β) ≤ 100 := by
  simp only [candidates,iffF,candidate,depth_ex,depth_and,Table.depGraph,depth]
  decide

private theorem mapEquation (f : Fin n → Fin m) :
    rename f (candidates E M τ β) = candidates (f E) (f M) (f τ) (f β) := by
  simp only [candidates,iffF,candidate,Line.rename_and,Line.rename_ex,rename,Table.renAdm]
  rfl

theorem Candidate.map (c : Candidate Γ E τ β) (i : Force.extend f Γ Δ) :
    Candidate Δ (f E) (f τ) (f β) := by
  obtain ⟨b,M,high,hi,h⟩ := c
  have t := carry i h
  rw [mapEquation] at t
  exact ⟨f b, f M, high.map i, carry i hi, t⟩

private theorem spec (h : Pf Γ (candidates E M τ β) 0) (z : Fin n) :
    Hit Γ (iffF (.mem z E) (andF (.mem z M) (candidate z τ β))) 2 := by
  have s := (Hit.mk h ((equationDepth ..).trans (by decide))).atSlot z
  simp only [iffF,candidate,Line.rename_and,Line.rename_ex,rename,Table.renAdm] at s
  exact s

theorem withCandidate (high : CheckRank.Frame Γ b M) (hi : Pf Γ (.mem τ b) 0)
    (law : Order.closed n candidateRule.sentence ∈ Γ) (β : Fin n)
    (size : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ E, Candidate Δ E (f τ) (f β) → Pf Δ (rename f Q) d) :
    Pf Γ Q (max 6 d + 48) := by
  refine openAt (candidateAt law M τ β) ((equationDepth ..).trans (by decide))
    (size.trans (by decide)) ?_
  intro Θ i s
  exact body i 0 ⟨b.succ,M.succ,high.map i,carry i hi,s⟩

private theorem readCode (h : Pf Γ (candidates E M τ β) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered u v z) 24) (p : Pf Γ (.mem z E) 24) :
    Pf Γ (potential τ β u v) 144 := by
  have r := ((spec h z).left.ap p).right
  refine openAt (e:=96) r.pf (by simp only [depth_and,Table.depGraph,depth]; decide)
    ((potentialDepth ..).trans (by decide)) ?_
  intro Θ i a
  rw [renPotential]
  have k := Hit.mk a (by simp only [depth_and,Table.depGraph,depth]; decide)
  have p' := Graph.entryIntro (x:=u.succ) (y:=v.succ) (t:=z.succ) (carry i o) k.right.pf
  have t : Goal Θ (potential τ.succ β.succ u.succ v.succ) 96 := by
    refine Goal.witness 0 ?_
    rw [Line.rename_and,Table.renAdm]
    exact (done k.left.pf).leftRight (done p')
  exact t ((potentialDepth ..).trans (by decide))

private theorem readPotential (c : Candidate Γ E τ β) (h : Pf Γ (entry E u v) 0) :
    Pf Γ (potential τ β u v) 192 := by
  refine openAt (e:=144) h (of_decide_eq_true rfl) ((potentialDepth ..).trans (by decide)) ?_
  intro Θ i a
  rw [renPotential]
  obtain ⟨_,_,_,_,s⟩ := c.map i
  exact readCode (z:=0) s (a.left (of_decide_eq_true rfl)) (a.right (of_decide_eq_true rfl))

theorem Candidate.toEntry (c : Candidate Γ E τ β) (h : Pf Γ (entry E u v) 0) :
    Pf Γ (potential τ β u v) (2^116) :=
  pad (readPotential c h) (by decide)

/-- Open the witnessing graph with both facts available as height-zero hypotheses. -/
theorem Candidate.openEntry (c : Candidate Γ E τ β) (h : Pf Γ (entry E u v) 0)
    (size : depth Q ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ G, Pf Δ (Table.admissible G (f τ) (f β)) 0 → Pf Δ (entry G (f u) (f v)) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (max 512 d + 64) := by
  refine pad (openAt (e:=max 24 d + 6) (readPotential c h)
    (by simp only [depth_and,Table.depGraph,Table.depEntry]; decide)
    (size.trans (by decide)) ?_) (by omega)
  intro Θ i a
  let A := Table.admissible 0 τ.succ β.succ
  let B := entry 0 u.succ v.succ
  have k := Hit.mk a (by simp only [depth_and,Table.depGraph,Table.depEntry]; decide)
  have l := comp (plusHyp Θ A) (plusHyp _ B)
  have s : depth (rename Fin.succ Q) ≤ 1000 := by rw [depth_rename]; exact size
  have p := body (comp i l) 0 (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact pad (cite k.left.pf (k.left.size.trans (by decide)) s
    (cite (extra A k.right.pf) (k.right.size.trans (by decide)) s p)) (by omega)

private theorem codeInLevel (high : CheckRank.Frame Γ b M) (hi : Pf Γ (.mem τ b) 0)
    (g : Pf Γ (Table.admissible G τ β) 0) (h : Pf Γ (entry G u v) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered u v z) 24) :
    Pf Γ (.mem z M) (2^115 + 106) := by
  have k := Hit.mk g ((Table.depGraph ..).le.trans (by decide))
  have a := ((k.atSlot u).atSlot v).ap h
  let A := HF.Formula.mem u τ
  let B := HF.Formula.mem v τ
  let C := VonNeumannArithmetic.ordered u v z
  let i := comp (comp (plusHyp Γ A) (plusHyp _ B)) (plusHyp _ C)
  have r := pairAtCoordinate (a:=u) (w:=v) (d:=z) (high.map i) (carry i hi)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  exact ((r.inlineProof (extra B (extra A o))).inlineProof (extra A a.right.left.pf)).inlineProof
    a.left.pf

private theorem writeCode (s : Pf Γ (candidates E M τ β) 0)
    (g : Pf Γ (Table.admissible G τ β) 0) (m : Pf Γ (.mem z G) 24)
    (l : Pf Γ (.mem z M) (2^115+106)) : Pf Γ (.mem z E) (2^115+131) := by
  have t : Goal Γ (candidate z τ β) 60 := by
    refine Goal.witness G ?_
    rw [Line.rename_and,Table.renAdm]
    exact (done g).leftRight (done m)
  have k := (spec s z).right
  exact (k.ap (((done l).leftRight t) k.assume.size)).pf

theorem Candidate.fromEntry (c : Candidate Γ E τ β)
    (g : Pf Γ (Table.admissible G τ β) 0) (h : Pf Γ (entry G u v) 0) :
    Pf Γ (entry E u v) (2^116) := by
  refine pad (openAt (e:=2^115+167) h (of_decide_eq_true rfl)
    ((Table.depEntry ..).le.trans (by decide)) ?_) (by decide)
  intro Θ i a
  obtain ⟨_,_,high,hi,s⟩ := c.map i
  have g' := carry i g
  rw [Table.renAdm] at g'
  have o := a.left (of_decide_eq_true rfl)
  have l := codeInLevel (u:=u.succ) (v:=v.succ) (z:=0) high hi g' (carry i h) o
  exact Graph.entryIntro o (writeCode s g' (a.right (of_decide_eq_true rfl)) l)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
