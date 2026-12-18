import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosed
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewLevel
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewTotal

/-! # Every member of the computed level belongs to the section
An index β below the rank of L is the rank of a child or a member of
such a rank. Hence β ∈ L. Then V({β}) ∈ L by two applications of closure.
This is the power set of V(β), so transitivity puts the member in L. -/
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
open Decide.Graph (casesOr)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open private Lambda.send from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewLevel
open private Order.make from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {L x u v s t y z w : Fin n}

structure Upper (Γ : List (HF.Formula n)) (L : Fin n) : Prop where
  eq : EqEnv Γ
  transitive : Pf Γ (transitiveFormula L) 0
  ranks : Pf Γ (closedAt rankFormula L) 0
  levels : Pf Γ (closedAt levelFormula L) 0
  singles : Pf Γ (closedAt singleFormula L) 0
  pairs : pairLaw n ∈ Γ
  complete : closed n (Hierarchy.Compute.total .level) ∈ Γ
  unique : closed n (univalent levelFormula) ∈ Γ

theorem Upper.map (a : Upper Γ L) (i : Force.extend f Γ Δ) : Upper Δ (f L) := by
  have r := carry i a.ranks
  have l := carry i a.levels
  have s := carry i a.singles
  rw [closedMap] at r l s
  exact ⟨a.eq.map i,carry i a.transitive,r,l,s,i _ a.pairs,
    DecoderArithmetic.Values.closedMap i a.complete,
    DecoderArithmetic.Values.closedMap i a.unique⟩

theorem Upper.down (a : Upper Γ L) (h : Pf Γ (.mem x L) d) (j : Pf Γ (.mem y x) e) :
    Pf Γ (.mem y L) (max d e+6) := by
  have t : Hit Γ (transitiveFormula L) 0 := ⟨a.transitive,of_decide_eq_true rfl⟩
  have u : Hit Γ ((HF.Formula.mem x L).imp (sub x L)) 2 := t.atSlot x
  exact pad (ap ((u.ap h).atSlot y).pf j) (by omega)

private theorem rankChild (a : Upper Γ L) (h : Pf Γ (.mem t L) 24)
    (u : Pf Γ (Rho.rank t v) 60) (i : Hit Γ (Rho.step x v) 24) :
    Pf Γ (.mem x L) 92 := by
  have p := applyClosed (L:=L) (P:=rankFormula) (x:=t) (u:=v) (by decide +kernel)
    a.ranks (pad h (by decide)) u
  let Q := HF.Formula.eq x v
  have a₁ := a.eq.push Q
  have y := ap (a₁.mem (a₁.symm (get (u:=Q) (d:=0) List.mem_cons_self))
    (a₁.refl L)) (extra Q p)
  let B := HF.Formula.mem x v
  have j : Force.extend id Γ (B :: Γ) := by
    intro r hr
    rw [renameId]
    exact .tail _ hr
  have w := (a.map j).down (y:=x) (x:=v) (extra B p) (get (d:=0) List.mem_cons_self)
  exact casesOr i (of_decide_eq_true rfl) w y

theorem Upper.index (a : Upper Γ L) (l : Pf Γ (Rho.rank L u) 0)
    (xu : Pf Γ (.mem x u) 24) : Pf Γ (.mem x L) 236 := by
  have A := Rho.read ⟨l,small (Rho.rankSize ..)⟩
  let P := Rho.trace 0 L.succ u.succ
  have B := A.opened
  have C := Rho.explain (Rho.atEntry B.left B.right.pf) (x:=x.succ) (carry (added P Γ) xu)
  let D := andF (.mem 0 L.succ.succ) (Rho.fromChild (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [Rho.renValid] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (Rho.step x.succ.succ.succ 0)
  have J := G.push E
  rw [Rho.renValid] at J
  have j := comp (comp (added P Γ) (added D _)) (added E _)
  have h := C.opened.right.opened
  have got := rankChild (x:=x.succ.succ.succ) (t:=1) (v:=0) (a.map j)
    (C.opened.left.push E).pf (Rho.output J h.left.pf) h.right
  refine A.elim (p:=.mem x L) (e:=188) ?_ (of_decide_eq_true rfl)
  exact C.elim (e:=140) (C.opened.right.elim (e:=92) (done got))

theorem Upper.before (a : Upper Γ L) (s : Fin n) : Pf Γ (Lambda.prior s) 8 := by
  have h : Pf Γ (closed n (univalent levelFormula)) 0 := get a.unique
  change Pf Γ (rename Fin.elim0 (.all (Lambda.holds 0))) 0 at h
  rw [rename,Lambda.renHolds] at h
  have t : Hit Γ (.all (Lambda.holds 0)) 0 := ⟨h,by
    have := Lambda.holdDepth (0 : Fin (n+1))
    rw [depth]
    omega⟩
  have r : Goal Γ (Lambda.prior s) 8 :=
    (done (extra (.mem 0 s.succ) t.fresh.pf)).imp.all
  exact r (by
    have := Lambda.holdDepth (0 : Fin (n+1))
    simp only [Lambda.prior,depth]; omega)

theorem Upper.total (a : Upper Γ L) (s : Fin n) : Hit Γ (ex (level s.succ 0)) 2 := by
  have h : Pf Γ (closed n (Hierarchy.Compute.total .level)) 0 := get a.complete
  rw [closed,Hierarchy.Compute.total,rename,Hierarchy.Compute.predicate,
    Hierarchy.Compute.availableMap] at h
  have t : Hit Γ (.all (Hierarchy.Compute.available .level 0)) 0 := ⟨h,by
    have := Hierarchy.Compute.availableDepth .level (0 : Fin (n+1))
    rw [depth]
    omega⟩
  have v := t.atSlot s
  rw [Hierarchy.Compute.availableMap,Hierarchy.Compute.available,
    Hierarchy.Compute.resultEq,Hierarchy.levelSyntax] at v
  exact v

theorem Upper.send (a : Upper Γ L) (tx : Pf Γ (.mem t s) 80)
    (w₀ : Pf Γ (level t w) 60) (xw : Pf Γ (sub x w) 24)
    (v₀ : Pf Γ (level s v) 0) : Pf Γ (.mem x v) 488 := by
  let P := Lambda.prior s
  let M := HF.Formula.mem t s
  have m := a.eq.push P
  have r := Lambda.send (x:=x) (t:=t) (w:=w) (s:=s) (v:=v) (m.push M)
    (get (.tail _ (.head _))) (get (.head _))
    (extra _ (extra _ w₀)) (extra _ (extra _ xw)) (extra _ (extra _ v₀))
  exact r.inlineProof (extra P tx) |>.inlineProof (a.before s)

end Q5Bounds.Frontend.SetProof.Order.Compose.Enclose
end
