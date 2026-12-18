import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUpper
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexLower

/-! # Extensionality identifies the section with the level at its rank. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Enclose
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex levelFormula singleFormula rankFormula)
open Force (Pf pad ap get carry comp)
open SetArithmetic (rename two)
open GraphCollect.Assemble.Gap (closedAt applyClosed closedMap univalent)
open Q5Bounds.Theory (transitiveFormula)
open private Order.make from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {L x u v s t y z w : Fin n}

theorem Upper.belowPower (a : Upper Γ L) (tl : Pf Γ (.mem t L) 236)
    (w₀ : Pf Γ (level t w) 60) (xw : Pf Γ (sub x w) 24) :
    Pf Γ (.mem x L) 590 := by
  have sing := Hit.mk (Order.make a.pairs t t) (of_decide_eq_true rfl)
  let P := doubleton t.succ t.succ 0
  let Q := level (Fin.succ (0 : Fin (n+1))) 0
  have i := added P Γ
  have j := added Q (P :: Γ.map (rename Fin.succ))
  have b := a.map i
  have l := b.total 0
  have r := applyClosed (P:=singleFormula) (x:=t.succ) (u:=0) (d:=236) (by decide +kernel)
    b.singles (carry i tl) (pad sing.opened.pf (by decide))
  have tx := b.eq.leftMem (x:=t.succ) (y:=t.succ) (z:=0) (pad sing.opened.pf (by decide))
  have c := b.map j
  have v := applyClosed (P:=levelFormula) (x:=1) (u:=0) (d:=242) (by decide +kernel)
    c.levels (carry j r) (pad l.opened.pf (by decide))
  have h := carry (comp i j) w₀
  rw [renLevel] at h
  have m := c.send (x:=x.succ.succ) (s:=1) (t:=t.succ.succ) (v:=0) (carry j tx) h
    (carry (comp i j) xw) l.opened.pf
  have k := c.down (x:=0) (y:=x.succ.succ) v m
  refine sing.elim (p:=.mem x L) (e:=542) ?_ (of_decide_eq_true rfl)
  exact l.elim (e:=494) (done k)

theorem Upper.backward (a : Upper Γ L) (k : Pf Γ (Rho.rank L s) 0)
    (l : Pf Γ (level s u) 0) (xu : Pf Γ (.mem x u) 0) :
    Pf Γ (.mem x L) 734 := by
  have A := (Hit.mk l (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have B := A.opened
  have C := (B.left.rowAt B.right.pf).justify (x:=x.succ) (carry (added P Γ) xu)
  let D := andF (.mem 0 s.succ.succ) (subsetAt (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renGood] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (sub x.succ.succ.succ 0)
  have J := G.push E
  rw [renGood] at J
  have j := comp (comp (added P Γ) (added D _)) (added E _)
  have h := carry j k
  rw [Rho.renRank] at h
  have V := C.opened.right.opened
  have b := a.map j
  have t := b.index (x:=1) h (C.opened.left.push E).pf
  have got := b.belowPower (t:=1) (w:=0) (x:=x.succ.succ.succ) t
    (levelOf J V.left.pf) V.right.pf
  refine A.elim (p:=.mem x L) (e:=686) ?_ (of_decide_eq_true rfl)
  exact C.elim (e:=638) (C.opened.right.elim (e:=590) (done got))

open Line.Ground (inductionF)

theorem Upper.identify (a : Upper Γ L) (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ind : closed n (inductionF Q) ∈ Γ) (k : Pf Γ (Rho.rank L s) 0)
    (l : Pf Γ (level s u) 0) : Pf Γ (.eq u L) 800 := by
  have t := Hit.mk (general a.eq ind) (by
    have := holdDepth (0 : Fin (n+1))
    rw [depth]
    omega)
  have e := t.atSlot L
  rw [renHolds] at e
  have d := use e (pad k (by decide)) (pad l (by decide))
  have right := Hit.mk d (of_decide_eq_true rfl)
  let P := HF.Formula.mem 0 u.succ
  have i := added P Γ
  have r := carry i k
  have v := carry i l
  rw [Rho.renRank] at r
  rw [renLevel] at v
  have b := (a.map i).backward (x:=0) r v (get List.mem_cons_self)
  have both := ((done b).imp.leftRight (done right.fresh.pf)).all
  exact pad (ap (Decide.CheckUnique.extAt (get (d:=0) ext) u L)
    (both (of_decide_eq_true rfl))) (by decide)

theorem Upper.sectionLevel (a : Upper Γ L)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ind : closed n (inductionF Q) ∈ Γ) (k : Pf Γ (Rho.rank L s) 0) :
    Pf Γ (level s L) 2000 := by
  have t := a.total s
  let P := level s.succ 0
  have i := added P Γ
  have b := a.map i
  have r := carry i k
  rw [Rho.renRank] at r
  have v := b.identify (u:=0) (DecoderArithmetic.Values.closedMap i ext)
    (DecoderArithmetic.Values.closedMap i ind) r t.opened.pf
  have z := b.eq.substitute levelFormula (by decide +kernel)
    (two 0 s.succ) (two L.succ s.succ) (d:=800)
    (Fin.cases v (Fin.cases (pad (b.eq.refl _) (by decide)) fun j => j.elim0))
  have h : Pf _ (level s.succ L.succ) 1900 :=
    pad (ap z t.opened.pf) (by decide +kernel)
  refine pad (d:=1948) (t.elim (p:=level s L) (e:=1900) ?_ (small (levelDepth ..))) (by decide)
  rw [renLevel]
  exact done h

end Q5Bounds.Frontend.SetProof.Order.Compose.Enclose
end
