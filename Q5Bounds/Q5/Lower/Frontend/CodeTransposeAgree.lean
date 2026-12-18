import Q5Bounds.Q5.Lower.Frontend.CodeTransposeTable
import Q5Bounds.Q5.Lower.Frontend.CodePermutationBase
import Q5Bounds.Q5.Lower.Frontend.CodeGuardRewrite

/-! # Uniqueness of offsets over one segment -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GuardRewrite (Bi)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
variable {G H β a b c x : Fin n}

def equalAt (G H i : Fin n) : HF.Formula n :=
  .all (.all ((entry G.succ.succ i.succ.succ 1).imp
    ((entry H.succ.succ i.succ.succ 0).imp (.eq 1 0))))

def prior (G H i : Fin n) : HF.Formula n :=
  .all ((HF.Formula.mem 0 i.succ).imp (equalAt G.succ H.succ 0))

theorem equalUse (h : Hit Γ (equalAt G H i) d)
    (g : Pf Γ (entry G i j) 0) (r : Pf Γ (entry H i k) 0) :
    Pf Γ (.eq j k) (d+6) := by
  have p : Hit Γ ((entry G i j).imp ((entry H i k).imp (.eq j k))) (d+4) :=
    (h.atSlot j).atSlot k
  exact pad ((p.ap g).ap r).pf (by omega)

private theorem replaceOut (E : Order.EqEnv Γ) (e : Pf Γ (.eq b c) 100)
    (h : Pf Γ (entry G a b) 0) : Pf Γ (entry G a c) 12300 :=
  changeFirst E (entry (1 : Fin 3) 2 0) (of_decide_eq_true rfl) (two G a) e h

private theorem entryBi (E : Order.EqEnv Γ) (old : Hit Γ (equalAt G H a) 3)
    (g : Hit Γ (ex (entry G.succ a.succ 0)) 80)
    (h : Hit Γ (ex (entry H.succ a.succ 0)) 80) (b : Fin n) :
    Bi Γ (entry G a b) (entry H a b) K 12350 := by
  apply Bi.ofProofs
  · have t := (h.under (entry G a b)).pf
    refine Deriv.enlarge (Deriv.impI (openAt (Q:=entry H a b) t
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (e:=12300) ?_))
      (of_decide_eq_true rfl) le_rfl
    intro Δ f w
    have p : Pf Δ (entry G.succ a.succ b.succ) 0 :=
      carry f (get List.mem_cons_self)
    have u : Hit Δ (equalAt G.succ H.succ a.succ) 3 := (old.under _).map f
    have e := (E.push _).map f
    exact replaceOut e (pad (e.symm (equalUse u p w)) (by decide)) w
  · have t := (g.under (entry H a b)).pf
    refine Deriv.enlarge (Deriv.impI (openAt (Q:=entry G a b) t
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (e:=12300) ?_))
      (of_decide_eq_true rfl) le_rfl
    intro Δ f w
    have p : Pf Δ (entry H.succ a.succ b.succ) 0 :=
      carry f (get List.mem_cons_self)
    have u : Hit Δ (equalAt G.succ H.succ a.succ) 3 := (old.under _).map f
    exact replaceOut ((E.push _).map f) (pad (equalUse u w p) (by decide)) w

private theorem earlierBi (E : Order.EqEnv Γ) (old : Hit Γ (prior G H i) 0)
    (g : Hit Γ (initial G i) 77) (h : Hit Γ (initial H i) 77) (x : Fin n) :
    Bi Γ (earlier G i x) (earlier H i x) K 12429 := by
  let A := HF.Formula.mem (1 : Fin (n+2)) i.succ.succ
  let Δ := A :: GuardRewrite.lift (GuardRewrite.lift Γ)
  have u : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ w => List.mem_map_of_mem w
  have f : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ :=
    comp u (Order.added A (GuardRewrite.lift Γ))
  have l : Pf Δ A 0 := get List.mem_cons_self
  have p : Hit Δ (A.imp (equalAt G.succ.succ H.succ.succ 1)) 2 :=
    (old.map f).atSlot 1
  have q : Hit Δ (A.imp (ex (entry G.succ.succ.succ 2 0))) 79 :=
    (g.map f).atSlot 1
  have r : Hit Δ (A.imp (ex (entry H.succ.succ.succ 2 0))) 79 :=
    (h.map f).atSlot 1
  have t := entryBi (E.map f) (p.ap l) (q.ap l) (r.ap l) 0
  have z := t.and (Bi.refl (orF (.mem x.succ.succ 0) (.eq x.succ.succ 0)))
  exact Bi.ex (Bi.ex (Bi.guardAnd z))

private theorem chain (x : Hit Γ (iffF A B) 79) {Y : HF.Formula n}
    (y : Hit Γ (iffF X Y) 79) (w : Bi Γ B Y K 12442) :
    Pf Γ (A.imp X) 12446 := by
  have a := x.size
  have b := y.size
  have t := (x.left.under A).ap (get (d:=0) List.mem_cons_self)
  have h := (w.push A).use t.pf (by
    simp only [iffF,depth_and,depth] at a b
    simp only [price,K,depth]; omega)
  apply ((y.right.under A).ap h).pf.impI.enlarge _ (by decide)
  simp only [iffF,depth_and,depth] at a b
  simp only [price,K,depth]; omega

private theorem memberBi (E : Order.EqEnv Γ) (old : Hit Γ (prior G H i) 0)
    (g : Hit Γ (initial G i) 77) (h : Hit Γ (initial H i) 77)
    (v : Hit Γ (value G β i j) 77) (w : Hit Γ (value H β i k) 77) (x : Fin n) :
    Pf Γ (iffF (.mem x j) (.mem x k)) 12470 := by
  have a : Hit Γ (iffF (.mem x j) (orF (.mem x β) (earlier G i x))) 79 := v.atSlot x
  have b : Hit Γ (iffF (.mem x k) (orF (.mem x β) (earlier H i x))) 79 := w.atSlot x
  have t := (Bi.refl (.mem x β)).or (earlierBi E old g h x)
  exact (chain a b t).andI (chain b a t.symm) (of_decide_eq_true rfl)

private theorem parts (g : Pf Γ (admissible G τ β) 0)
    (p : Pf Γ (entry G i j) 0) :
    Hit Γ (andF (initial G i) (value G β i j)) 53 := by
  have r := Hit.mk g ((depGraph ..).le.trans (by decide))
  have t : Hit Γ ((entry G i j).imp
    (andF (.mem i τ) (andF (.mem j τ) (andF (initial G i) (value G β i j))))) 4 :=
    (r.atSlot i).atSlot j
  exact (t.ap p).right.right

theorem fixedStep (E : Order.EqEnv Γ) (ext : Ext Γ)
    (g : Pf Γ (admissible G τ β) 0) (h : Pf Γ (admissible H τ β) 0)
    (old : Pf Γ (prior G H i) 0)
    (p : Pf Γ (entry G i j) 0) (q : Pf Γ (entry H i k) 0) :
    Pf Γ (.eq j k) 12500 := by
  have a := parts g p
  have b := parts h q
  have r : Force.extend Fin.succ Γ (GuardRewrite.lift Γ) := fun _ w => List.mem_map_of_mem w
  have o : Hit (GuardRewrite.lift Γ) (prior G.succ H.succ i.succ) 0 :=
    ⟨carry r old,of_decide_eq_true rfl⟩
  have m := memberBi (G:=G.succ) (H:=H.succ) (i:=i.succ)
    (j:=j.succ) (k:=k.succ) (β:=β.succ) E.fresh o
    (a.left.map r) (b.left.map r) (a.right.map r) (b.right.map r) 0
  have ax : Deriv Γ (.all (.all (.imp (.all (andF (.imp (.mem 0 2) (.mem 0 1))
    (.imp (.mem 0 1) (.mem 0 2)))) (.eq 1 0)))) 0 0 := .hyp ext
  exact (((ax.allE j).allE k).mp (Deriv.allI (Δ:=Γ) m)).enlarge
    (of_decide_eq_true rfl) (by decide)

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
