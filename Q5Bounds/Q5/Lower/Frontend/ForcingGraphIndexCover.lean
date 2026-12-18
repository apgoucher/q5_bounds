import Q5Bounds.Q5.Lower.Frontend.CodeComposeCompute
import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyGround

/-! # A level computation contains every member of its argument

In a graph computing the level of s, each t ∈ s has a computation v
whose entire power set is contained in the answer. By the induction
hypothesis t ⊆ v, so t itself is in the answer. No ordinal hypothesis
and no uniqueness of the computation are needed. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Envelope
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth)
open Force (Pf K get ap pad)
open SetArithmetic (rename)
open Line.Ground (inductionF progressiveF beforeF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {t s u : Fin n}

def holds (s : Fin n) := HF.Formula.all ((level s.succ 0).imp (sub s.succ 0))
def prior (s : Fin n) := HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (holds 0))
def Q : HF.Formula 1 := holds 0

theorem renHolds (f : Fin n → Fin m) (s : Fin n) :
    rename f (holds s) = holds (f s) := by
  rw [holds,rename,rename,renLevel,renSub]
  rfl

theorem renPrior (f : Fin n → Fin m) (s : Fin n) :
    rename f (prior s) = prior (f s) := by
  rw [prior,rename,rename,rename,renHolds]
  rfl

theorem holdDepth (s : Fin n) : depth (holds s) ≤ 60 := by
  have h := levelDepth s.succ 0
  simp only [holds,sub,depth]
  omega

theorem use (p : Hit Γ (holds s) d) (r : Pf Γ (level s u) 72) :
    Pf Γ (sub s u) (max (d+2) 72+1) := by
  have a := p.atSlot u
  rw [rename,renLevel,renSub] at a
  exact (a.ap r).pf

theorem present (q : Hit Γ (holds t) 3) (a : Pf Γ (level s u) 0)
    (h : Pf Γ (.mem t s) 0) : Pf Γ (.mem t u) 180 := by
  have w := (Hit.mk a (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have b := w.opened
  have c := (b.left.rowAt b.right.pf).cover (t:=t.succ) (Force.carry (added P Γ) h)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) t.succ.succ 0) (powers u.succ.succ 0)
  have g := b.left.push D
  rw [renGood] at g
  have k := levelOf g c.opened.left.pf
  have e := (q.push P).push D
  rw [renHolds,renHolds] at e
  have t' := use e (pad k (by decide))
  have p := c.opened.right.atSlot t.succ.succ
  rw [rename,renSub,rename] at p
  have r := (p.ap t').pf
  exact pad (w.elim (c.elim (done r)) (by rw [depth]; decide)) (by decide)

theorem included (i : Pf Γ (prior s) 0) (a : Pf Γ (level s u) 0) : Pf Γ (sub s u) 186 := by
  let p := HF.Formula.mem 0 s.succ
  have j : Hit Γ (prior s) 0 := ⟨i,by
    have := holdDepth (0 : Fin (n+1))
    simp only [prior,depth]; omega⟩
  have f := (j.push p)
  rw [renPrior] at f
  have k := f.atSlot 0
  rw [rename,rename,renHolds] at k
  have l := Force.carry (added p Γ) a
  rw [renLevel] at l
  have r := present (k.ap (e:=0) (get List.mem_cons_self)) l (get List.mem_cons_self)
  have g : Goal Γ (sub s u) 186 := (done r).imp.all
  exact g (of_decide_eq_true rfl)

theorem progress (Γ : List (HF.Formula n)) :
    Pf Γ (.all (.imp (prior 0) (holds 0))) 198 := by
  let i := prior (0 : Fin (n+1))
  let Δ := i :: Γ.map (rename Fin.succ)
  let p := level (Fin.succ (0 : Fin (n+1))) 0
  have b : Pf Δ i 0 := get List.mem_cons_self
  have c := Force.carry (added p Δ) b
  rw [show i = prior 0 from rfl,renPrior] at c
  have r := included (u:=0) c (get List.mem_cons_self)
  have j := holdDepth (0 : Fin (n+1))
  have k := holdDepth (0 : Fin (n+2))
  have v : Goal Γ (.all (.imp (prior 0) (holds 0))) 198 := (done r).imp.all.imp.all
  exact v (by simp only [prior,depth]; omega)

theorem general (i : closed n (inductionF Q) ∈ Γ) : Pf Γ (.all (holds 0)) 199 := by
  have a : Pf Γ (closed n (inductionF Q)) 0 := get i
  simp only [closed,inductionF,progressiveF,beforeF,Q,rename,renHolds] at a
  exact ap a (progress Γ)

end Q5Bounds.Frontend.SetProof.Order.Compose.Envelope
end
