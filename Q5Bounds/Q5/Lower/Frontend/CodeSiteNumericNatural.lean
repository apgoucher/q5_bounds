import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericNaturalBase
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveGuardForm

/-! # The number predicate in a live region

A live inductive set contains its witnesses for zero and successor, so
transitivity puts them in the region. The same argument applies to the
input of the successor clause. This lets us use the ambient number test
on every set that is inductive in the region. The converse uses the
region's own copy of omega.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra)
open HistoryAgreement.Graph (Ground)
open GuardRewrite (Bi)
open Q5Bounds.Choice.Relativize (rel)
namespace Arithmetic
variable {n : Nat} {Γ : List (HF.Formula n)} {x y w U : Fin n}
open AddAdvance (induct)
open Iteration (zeroMem stepMem starts closed existsNext)

private theorem startsRead (b : Ground Γ U) (mw : Pf Γ (.mem w U) 0) :
    Bi Γ (starts w) (firstIn U w) K 260 := by
  let P := zeroMem w.succ 0
  let G := HF.Formula.mem 0 U.succ
  let Q := andF (rel (empty 0) U.succ id) (.mem 0 w.succ)
  have h : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have i := Strong.bind Γ P
  have j := Strong.bind Γ G
  have l := lower (x:=w.succ) (y:=0) (b.map i) (carry i mw)
    (h.right (of_decide_eq_true rfl))
  have r := emptyRead (x:=0) (b.map j) (get List.mem_cons_self)
  exact (restrictEx (A:=P) (B:=Q) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    l (r.and (Bi.refl (.mem 0 w.succ)))).pad (by decide)

private theorem nextRead (b : Ground Γ U) (mw : Pf Γ (.mem w U) 0)
    (mx : Pf Γ (.mem x U) 0) :
    Bi Γ (existsNext w x) (stepIn U w x) K 310 := by
  let P := stepMem w.succ x.succ 0
  let G := HF.Formula.mem 0 U.succ
  let Q := andF (rel (successor x.succ 0) U.succ id) (.mem 0 w.succ)
  have h : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have i := Strong.bind Γ P
  have j := Strong.bind Γ G
  have l := lower (x:=w.succ) (y:=0) (b.map i) (carry i mw)
    (h.right (of_decide_eq_true rfl))
  have r := successorRead (x:=x.succ) (y:=0) (b.map j) (carry j mx)
    (get List.mem_cons_self)
  exact (restrictEx (A:=P) (B:=Q) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    l (r.and (Bi.refl (.mem 0 w.succ)))).pad (by decide)

private theorem closedRead (b : Ground Γ U) (mw : Pf Γ (.mem w U) 0) :
    Bi Γ (closed w) (inside U ((HF.Formula.mem 0 w.succ).imp (stepIn U.succ w.succ 0)))
      K 340 := by
  let M := HF.Formula.mem 0 w.succ
  let G := HF.Formula.mem 0 U.succ
  let A := M.imp (existsNext w.succ 0)
  let Δ := Γ.map (rename Fin.succ)
  have insert : Bi Δ A (G.imp A) K 160 := by
    apply Bi.ofProofs
    · exact (get (Γ:=G::A::Δ) (p:=A) (d:=0) (.tail _ List.mem_cons_self)).impI.impI.enlarge
        (of_decide_eq_true rfl) (by decide)
    · let i := Strong.bind Γ M
      have l := lower (x:=w.succ) (y:=0) (e:=0) (b.map i) (carry i mw) (get List.mem_cons_self)
      have h : Pf (M::(G.imp A)::Δ) (G.imp A) 0 := get (.tail _ List.mem_cons_self)
      have g : Pf (M::(G.imp A)::Δ) G 150 := l.weaken (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact List.mem_cons_self
        exact .tail _ (.tail _ hv))
      exact (ap (ap h g) (get (d:=0) List.mem_cons_self)).impI.impI.enlarge
        (of_decide_eq_true rfl) (by decide)
  have i := Strong.bind Γ G
  have r := nextRead (w:=w.succ) (x:=0) (b.map i) (carry i mw) (get List.mem_cons_self)
  have c := Gate.chain (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    insert ((Bi.refl M).imp r).guard
  exact c.all.pad (by decide)

theorem inductRead (b : Ground Γ U) (mw : Pf Γ (.mem w U) 0) :
    Bi Γ (induct w) (inductIn U w) K 360 :=
  ((startsRead b mw).and (closedRead b mw)).pad (by decide)

theorem numberIn (b : Ground Γ U) (nx : Pf Γ (number x) 0) :
    Pf Γ (rel (number x) U id) 1100 := by
  let G := HF.Formula.mem 0 U.succ
  let Δ := G :: Γ.map (rename Fin.succ)
  have i := Strong.bind Γ G
  have h := inductRead (w:=0) (b.map i) (get List.mem_cons_self)
  have v : Pf Δ ((induct 0).imp (.mem x.succ 0)) 2 :=
    extra G (nx.fresh.enlarge (of_decide_eq_true rfl) le_rfl)
  have t := (h.imp (Bi.refl (.mem x.succ 0))).use v (of_decide_eq_true rfl)
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem numberRead (b : Ground Γ U) (x : Fin n) :
    Bi Γ (number x) (rel (number x) U id) K 2100 := by
  apply Bi.ofProofs
  · have t := numberIn (x:=x) (b.map (Force.addContext Γ (number x))) (get List.mem_cons_self)
    exact t.impI.enlarge (of_decide_eq_true rfl) (by decide)
  · let R := rel (number x) U id
    have t := numberFromInside (w:=x) (b.map (Force.addContext Γ R)) (get List.mem_cons_self)
    exact t.impI.enlarge (of_decide_eq_true rfl) (by decide)

end Arithmetic
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
