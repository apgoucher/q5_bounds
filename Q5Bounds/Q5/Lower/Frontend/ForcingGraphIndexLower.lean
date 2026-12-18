import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexPending

/-! # Every set is a subset of the level at its rank

Read one edge of the rank graph to get the child's actual rank, then
one edge of the level graph at that rank. The induction hypothesis
makes the child a subset of this second output, exactly the premise
of the power-set clause. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Enclose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_ex depth_and)
open Force (Pf K get ap pad)
open SetArithmetic (rename)
open Line.Ground (inductionF progressiveF beforeF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {t s u v w : Fin n}

open Force (carry comp)

def below (s u : Fin n) := HF.Formula.all ((level u.succ 0).imp (sub s.succ 0))
def holds (s : Fin n) := HF.Formula.all ((Rho.rank s.succ 0).imp (below s.succ 0))
def prior (s : Fin n) := HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (holds 0))
def Q : HF.Formula 1 := holds 0

theorem renBelow (f : Fin n → Fin m) (s u : Fin n) :
    rename f (below s u) = below (f s) (f u) := by
  rw [below,rename,rename,renLevel,renSub]
  rfl

theorem renHolds (f : Fin n → Fin m) (s : Fin n) :
    rename f (holds s) = holds (f s) := by
  rw [holds,rename,rename,Rho.renRank,renBelow]
  rfl

theorem renPrior (f : Fin n → Fin m) (s : Fin n) :
    rename f (prior s) = prior (f s) := by
  rw [prior,rename,rename,rename,renHolds]
  rfl

theorem holdDepth (s : Fin n) : depth (holds s) ≤ 80 := by
  have := Rho.rankSize s.succ 0
  have := levelDepth (0 : Fin (n+1)).succ 0
  simp only [holds,below,sub,depth]
  omega

theorem use (p : Hit Γ (holds s) d) (ru : Pf Γ (Rho.rank s u) 24)
    (lv : Pf Γ (level u v) 60) : Pf Γ (sub s v) (max (max (d+2) 24+3) 60+1) := by
  have a := p.atSlot u
  rw [rename,Rho.renRank,renBelow] at a
  have b := (a.ap ru).atSlot v
  rw [rename,renLevel,renSub] at b
  exact (b.ap lv).pf

private theorem enter (q : Hit Γ (holds t) 3) (a : Pf Γ (level s u) 0)
    (b₀ : Pf Γ (Rho.rank t v) 24) (h : Pf Γ (.mem v s) 24) : Pf Γ (.mem t u) 180 := by
  have w := (Hit.mk a (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have b := w.opened
  have c := (b.left.rowAt b.right.pf).cover (t:=v.succ) (Force.carry (added P Γ) h)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) v.succ.succ 0) (powers u.succ.succ 0)
  have g := b.left.push D
  rw [renGood] at g
  have k := levelOf g c.opened.left.pf
  have e := (q.push P).push D
  rw [renHolds,renHolds] at e
  have g' := carry (comp (added P Γ) (added D _)) b₀
  rw [Rho.renRank] at g'
  have t' := use e g' k
  have p := c.opened.right.atSlot t.succ.succ
  rw [rename,renSub,rename] at p
  have r := (p.ap t').pf
  exact pad (w.elim (c.elim (done r)) (by rw [depth]; decide)) (by decide)

private theorem member (E : EqEnv Γ) (p : Hit Γ (holds t) 3) (a : Pf Γ (Rho.rank s u) 0)
    (b : Pf Γ (level u v) 0) (ts : Pf Γ (.mem t s) 0) : Pf Γ (.mem t v) 304 := by
  have h := Hit.mk (Rho.lower E a ts) (by
    rw [Rho.gain,depth_ex,depth_and,depth]
    have := Rho.rankSize t.succ 0
    omega)
  let P := andF (Rho.rank t.succ 0) (.mem 0 u.succ)
  have q := p.push P
  rw [renHolds] at q
  have r := carry (added P Γ) b
  rw [renLevel] at r
  exact h.elim (p:=.mem t v) (e:=180) (done (enter q r h.opened.left.pf h.opened.right.pf)) (of_decide_eq_true rfl)

theorem included (E : EqEnv Γ) (i : Pf Γ (prior s) 0)
    (a : Pf Γ (Rho.rank s u) 0) (b : Pf Γ (level u v) 0) : Pf Γ (sub s v) 310 := by
  let p := HF.Formula.mem 0 s.succ
  have j : Hit Γ (prior s) 0 := ⟨i,by
    have := holdDepth (0 : Fin (n+1))
    simp only [prior,depth]; omega⟩
  have f := (j.push p)
  rw [renPrior] at f
  have k := f.atSlot 0
  rw [rename,rename,renHolds] at k
  have h := carry (added p Γ) a
  rw [Rho.renRank] at h
  have l := Force.carry (added p Γ) b
  rw [renLevel] at l
  have r := member (E.next p) (k.ap (e:=0) (get List.mem_cons_self)) h l (get List.mem_cons_self)
  have g : Goal Γ (sub s v) 310 := (done r).imp.all
  exact g (of_decide_eq_true rfl)

theorem progress (E : EqEnv Γ) :
    Pf Γ (.all (.imp (prior 0) (holds 0))) 328 := by
  let i := prior (0 : Fin (n+1))
  let Δ := i :: Γ.map (rename Fin.succ)
  let p := Rho.rank (Fin.succ (0 : Fin (n+1))) 0
  let q := level (Fin.succ (0 : Fin (n+2))) 0
  have b : Pf Δ i 0 := get List.mem_cons_self
  have c := carry (comp (added p Δ) (added q _)) b
  rw [show i = prior 0 from rfl,renPrior] at c
  have r : Pf (p :: Δ.map (rename Fin.succ)) (Rho.rank (Fin.succ (0 : Fin (n+1))) 0) 0 :=
    get List.mem_cons_self
  have l := carry (added q _) r
  rw [Rho.renRank] at l
  have t := included (v:=0) (((E.next i).next p).next q) c l (get List.mem_cons_self)
  have k := holdDepth (0 : Fin (n+1))
  have k₂ := holdDepth (0 : Fin (n+2))
  have v : Goal Γ (.all (.imp (prior 0) (holds 0))) 328 := (done t).imp.all.imp.all.imp.all
  exact v (by simp only [prior,depth]; omega)

theorem general (E : EqEnv Γ) (i : closed n (inductionF Q) ∈ Γ) :
    Pf Γ (.all (holds 0)) 329 := by
  have a : Pf Γ (closed n (inductionF Q)) 0 := get i
  simp only [closed,inductionF,progressiveF,beforeF,Q,rename,renHolds] at a
  exact ap a (progress E)

end Q5Bounds.Frontend.SetProof.Order.Compose.Enclose
end
