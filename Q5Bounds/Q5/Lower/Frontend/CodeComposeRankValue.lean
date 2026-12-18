import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankDescent
import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankInclude
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! # Every value of a rank computation is an ordinal -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Rho
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Force (Pf get ap pad carry)
open Line.Ground (inductionF progressiveF beforeF)
variable {n m : Nat} {Γ : List (HF.Formula n)} {s t u v w x : Fin n}

/-- A rank is ordinal even when its input is not. -/
def value (s : Fin n) := HF.Formula.all ((rank s.succ 0).imp (ordinalFormula 0))
def earlierValue (s : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (value 0))

theorem renValue (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (value s) = value (σ s) := by
  simp only [value,rename,renRank,renOrd]; rfl

theorem renEarlierValue (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (earlierValue s) = earlierValue (σ s) := by
  rw [earlierValue,rename,rename,rename,renValue]; rfl

theorem valueSize (s : Fin n) : depth (value s) ≤ 64 := by
  have := rankSize s.succ 0
  have := ordDepth (0 : Fin (n+1))
  simp only [value,depth]; omega

private theorem childValue (h : Pf Γ (earlierValue s) 0)
    (m : Pf Γ (.mem t s) 24) (a : Pf Γ (rank t w) 60) :
    Pf Γ (ordinalFormula w) 160 := by
  have sz : depth (earlierValue s) ≤ 430 := by
    have := valueSize (0 : Fin (n+1))
    simp only [earlierValue,depth]; omega
  have i := (Hit.mk h sz).atSlot t
  rw [rename,rename,renValue] at i
  have j := (i.ap m).atSlot w
  rw [rename,renRank,renOrd] at j
  exact pad (j.ap a).pf (by decide)

open private Order.orLeft from Q5Bounds.Q5.Lower.Frontend.CodeOrderDoubleton
open private send from Q5Bounds.Q5.Lower.Frontend.CodeComposeRankInclude

/-- Read the contribution from the same child a second time. Uniqueness
on children, used by send, lets the second reading use any computation. -/
private theorem inside (eq : EqEnv Γ) (ih : Pf Γ (prior s) 0)
    (m : Pf Γ (.mem t s) 24) (a : Pf Γ (rank t w) 60)
    (o : Pf Γ (ordinalFormula w) 160)
    (sx : Pf Γ (step x w) 24) (b : Pf Γ (rank s u) 0) :
    Goal Γ (sub x u) 1000 := by
  let P := HF.Formula.mem 0 x.succ
  let M := HF.Formula.mem 0 w.succ
  have j := added P Γ
  have E := eq.next P
  have z := stepMem (w:=w.succ) (x:=x.succ) (z:=0) E (carry j o) (carry j sx)
    (get (u:=P) List.mem_cons_self)
  have h := carry j ih
  have r := carry j a
  have f := carry j b
  rw [renPrior] at h
  rw [renRank] at r f
  have y : Pf (M :: P :: Γ.map (rename Fin.succ)) (step 0 w.succ) 24 :=
    pad (Order.orLeft (get (u:=M) (d:=0) List.mem_cons_self) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl)) (by decide)
  have got := send (E.push M) (extra M h) (extra M (carry j m)) (extra M r) y (extra M f)
  exact (done (got.inlineProof z)).imp.all.raise (by decide)

private def member (x u : Fin n) := andF (transitiveFormula x) (sub x u)

private theorem memberValue (eq : EqEnv Γ) (ih : Pf Γ (prior s) 0)
    (hv : Pf Γ (earlierValue s) 0) (a : Pf Γ (rank s u) 0)
    (xu : Pf Γ (.mem x u) 0) : Hit Γ (member x u) 1300 := by
  have A := read ⟨a,small (rankSize ..)⟩
  let P := trace 0 s.succ u.succ
  have B := A.opened
  have C := explain (atEntry B.left B.right.pf) (x:=x.succ) (Force.carry (added P Γ) xu)
  let D := andF (.mem 0 s.succ.succ) (fromChild (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renValid] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (step x.succ.succ.succ 0)
  have J := G.push E
  rw [renValid] at J
  have j := Force.comp (Force.comp (added P Γ) (added D _)) (added E _)
  have h := carry j ih
  have k := carry j hv
  have z := carry j a
  rw [renPrior] at h
  rw [renEarlierValue] at k
  rw [renRank] at z
  have L := C.opened.right.opened
  have env := ((eq.next P).next D).next E
  have m := (C.opened.left.push E).pf
  have r := output J L.left.pf
  have ord := childValue k m r
  have low := stepOrd (x:=x.succ.succ.succ) env ord L.right.pf
  have tp := (Hit.mk low (small (ordDepth ..))).left.pf
  have got := inside (x:=x.succ.succ.succ) env h m r ord L.right.pf z
  have sz : depth (member x u) ≤ 430 := of_decide_eq_true rfl
  exact ⟨pad (A.elim (C.elim (C.opened.right.elim ((done tp).leftRight got))) sz)
    (by decide),sz⟩

private theorem valueAt (eq : EqEnv Γ) (ih : Pf Γ (prior s) 0)
    (hv : Pf Γ (earlierValue s) 0) (a : Pf Γ (rank s u) 0) :
    Goal Γ (ordinalFormula u) 1354 := by
  let P := HF.Formula.mem 0 u.succ
  have j := added P Γ
  have h := carry j ih
  have k := carry j hv
  have z := carry j a
  rw [renPrior] at h
  rw [renEarlierValue] at k
  rw [renRank] at z
  have b := memberValue (x:=0) (eq.next P) h k z (get List.mem_cons_self)
  exact (done b.right.pf).imp.all.leftRight (done b.left.pf).imp.all

/-- Project the univalence law to the children of the current input. -/
private theorem restrict (s : Fin n) (all : Pf Γ (.all (holds 0)) 0) :
    Pf Γ (prior s) 8 := by
  have h := holdDepth (0 : Fin (n+1))
  have g := Hit.mk all (by rw [depth]; omega)
  let P := HF.Formula.mem 0 s.succ
  have b : Goal Γ (prior s) 8 := (done (g.fresh.under P).pf).imp.all
  exact b (by simp only [prior,depth]; omega)

private theorem progressValue (eq : EqEnv Γ) (all : Pf Γ (.all (holds 0)) 0)
    (hv : Pf Γ (earlierValue s) 0) : Goal Γ (value s) 1400 := by
  let P := prior s
  let T := rank s.succ 0
  have j := added T (P::Γ)
  have h := carry j (extra P hv)
  have k := carry j (get (Γ:=P::Γ) (d:=0) (u:=P) List.mem_cons_self)
  rw [renEarlierValue] at h
  unfold P at k
  rw [renPrior] at k
  have g := valueAt (u:=0) ((eq.push P).next T) k h (get List.mem_cons_self)
  have v : Goal (P::Γ) (value s) 1360 := g.imp.all
  exact done (pad ((v (small (valueSize ..))).inlineProof (restrict s all)) (by decide))

/-- One membership induction using the rank univalence law. There is no
assumption that every argument already has a rank. -/
theorem ordinalValues (eq : EqEnv Γ) (all : Pf Γ (.all (holds 0)) 0)
    (h : closed n (inductionF (value 0)) ∈ Γ) : Pf Γ (.all (value 0)) 1500 := by
  let P := earlierValue (0 : Fin (n+1))
  have a := carry (added P Γ) all
  rw [rename,renHolds] at a
  have z := progressValue (s:=0) (eq.next P) a (get List.mem_cons_self)
  have f := valueSize (0 : Fin (n+1))
  have g := valueSize (0 : Fin (n+2))
  have i : Pf Γ (.all (.imp (earlierValue 0) (value 0))) 1406 :=
    z.imp.all (by simp only [P,earlierValue,depth]; omega)
  have q : Pf Γ (closed n (inductionF (value 0))) 0 := get h
  simp only [closed,inductionF,progressiveF,beforeF,rename,renValue] at q
  have p : Pf Γ ((HF.Formula.all (.imp (earlierValue 0) (value 0))).imp (.all (value 0))) 0 := q
  exact pad (ap p i) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Rho
end
