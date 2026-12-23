import Q5Bounds.Q5.Lower.Frontend.CodeForceBundle
import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderSite
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureRules

/-! # Ordinals in the lower transitive region -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (Pf T Site tr Bundle)
open SetArithmetic (rename two)
open Superhuge (subset both)
open Two (domain)
open CodeInduction
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Superhuge (uncountableCardinal)

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p U l : Fin n} {ρ : Fin 7 → Fin n}

/-- A single absolute assertion about the height of U. -/
def ordinals (u k : Fin n) : HF.Formula n :=
  .all ((ordinalFormula 0).imp (both (.mem 0 u.succ) (.mem 0 k.succ)))

private def transIn (u x : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 u.succ) (.imp (.mem 0 x.succ)
    (.all (.imp (.mem 0 u.succ.succ) (.imp (.mem 0 1) (.mem 0 x.succ.succ))))))

variable {u x a b k : Fin n}

private theorem transAt (t : Pr Γ (transitiveFormula u) 0) (xa : Pr Γ (.mem a u) h)
    (ba : Pr Γ (.mem b a) 0) : Pr Γ (.mem b u) (max 2 h + 4) := by
  have l := ap (specialize t a (of_decide_eq_true rfl)) xa
  have m : Pr Γ (.imp (.mem b a) (.mem b u)) (max 2 h + 3) :=
    specialize l b (of_decide_eq_true rfl)
  exact ap m ba

private theorem outerTrans (t : Pr Γ (transitiveFormula u) 0) (xu : Pr Γ (.mem x u) 8)
    (f : Pr Γ (transIn u x) 28) : Pr Γ (transitiveFormula x) 48 := by
  let Δ := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Order.added _ _
  have mx : Pr Δ (.mem 0 x.succ) 0 := take List.mem_cons_self
  have mu : Pr Δ (.mem 0 u.succ) 12 := transAt (move i t) (move i xu) mx
  have g := ap (ap ((f.fresh.weaken (Θ:=Δ) (fun _ k => .tail _ k)).enlarge
    (show _ ≤ R from of_decide_eq_true rfl) le_rfl) mu) mx
  let Θ := HF.Formula.mem 0 1 :: Δ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Δ Θ := Order.added _ _
  have my : Pr Θ (.mem 0 1) 0 := take List.mem_cons_self
  have nu : Pr Θ (.mem 0 u.succ.succ) 16 := transAt (move (Force.comp i j) t) (move j mu) my
  have act : Pr Θ (.imp (.mem 0 u.succ.succ) (.imp (.mem 0 1) (.mem 0 x.succ.succ))) 34 :=
    (g.fresh.weaken (fun _ k => .tail _ k)).enlarge (of_decide_eq_true rfl) le_rfl
  exact (ap (ap act nu) my).impI.allI.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem outerOrdinal (t : Pr Γ (transitiveFormula u) 0)
    (xu : Pr Γ (.mem x u) 0) (f : Pr Γ (ord u x) 0) :
    Pr Γ (ordinalFormula x) 80 := by
  have z : Pr Γ (andF (transIn u x) (.all (.imp (.mem 0 u.succ)
      (.imp (.mem 0 x.succ) (transIn u.succ 0))))) 0 := f
  have l := outerTrans t (pad xu (by decide)) (pad (z.left (of_decide_eq_true rfl)) (by decide))
  let Δ := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Order.added _ _
  have mx : Pr Δ (.mem 0 x.succ) 0 := take List.mem_cons_self
  have mu : Pr Δ (.mem 0 u.succ) 6 := transAt (move i t) (move i xu) mx
  have g : Pr Δ (transIn u.succ 0) 28 :=
    ap (ap (((z.right (of_decide_eq_true rfl)).fresh.weaken (fun _ k => .tail _ k)).enlarge
    (of_decide_eq_true rfl) le_rfl) mu) mx
  have r := outerTrans (move i t) (pad mu (by decide)) g
  exact pad (l.andI (r.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl)
    (of_decide_eq_true rfl)) (by decide)

private theorem descends (t : Pr Γ (ordinalFormula k) 24) (xk : Pr Γ (.mem x k) 0) :
    Pr Γ (ordinalFormula x) 86 := by
  have get := t.right (of_decide_eq_true rfl)
  have l : Pr Γ (transitiveFormula x) 51 :=
    ap (specialize get x (of_decide_eq_true rfl)) xk
  let Δ := HF.Formula.mem 0 x.succ :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := Order.added _ _
  have mx : Pr Δ (.mem 0 x.succ) 0 := take List.mem_cons_self
  have z : Pr Δ (.imp (.mem x.succ k.succ) (.all (.imp (.mem 0 x.succ.succ)
      (.mem 0 k.succ.succ)))) 50 :=
    specialize (move i (t.left (of_decide_eq_true rfl))) x.succ (of_decide_eq_true rfl)
  have j := ap z (move i xk)
  have mk : Pr Δ (.mem 0 k.succ) 54 := ap (specialize j 0 (of_decide_eq_true rfl)) mx
  have r : Pr Δ (transitiveFormula 0) 55 :=
    ap (specialize (move i get) 0 (of_decide_eq_true rfl)) mk
  exact pad (l.andI (r.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl)
    (of_decide_eq_true rfl)) (by decide)

private def rankData : List (HF.Formula 7) :=
  [transitiveFormula 0, ordinals 0 1, uncountableCardinal 1]

private theorem lower : Pr rankData (low 0 1) 120 := by
  let Δ := (HF.Formula.mem 0 2 : HF.Formula 8) :: rankData.map (rename Fin.succ)
  have o : Pr Δ (uncountableCardinal 2) 0 := take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have t : Pr Δ (ordinals 1 2) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have e : Pr Δ (.mem 0 2) 0 := take List.mem_cons_self
  have d := descends (o.left (of_decide_eq_true rfl)) e
  have a : Pr Δ (both (.mem 0 1) (.mem 0 2)) 87 :=
    ap (specialize t 0 (of_decide_eq_true rfl)) d
  exact (ap (a.right (of_decide_eq_true rfl)) e).impI.allI.enlarge (by decide) (by decide)

private theorem higher : Pr rankData (cut 0 1) 116 := by
  let Δ := ord (1 : Fin 8) 0 :: HF.Formula.mem 0 1 :: rankData.map (rename Fin.succ)
  have t : Pr Δ (transitiveFormula 1) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have z : Pr Δ (ordinals 1 2) 0 := take (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have e : Pr Δ (.mem 0 1) 0 := take (.tail _ List.mem_cons_self)
  have d := outerOrdinal t e (take List.mem_cons_self)
  have a : Pr Δ (both (.mem 0 1) (.mem 0 2)) 81 :=
    ap (specialize z 0 (of_decide_eq_true rfl)) d
  exact (ap (a.left (of_decide_eq_true rfl)) e).impI.impI.allI.enlarge (by decide) (by decide)

attribute [local irreducible] Force.tr

theorem ordinalCuts (laws : Force.Laws Γ w) (v : Pf Γ (Force.valid w p) T)
    (nt : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (t : Pf Γ (tr w p ρ (transitiveFormula 0)) h)
    (o : Pf Γ (tr w p ρ (ordinals 0 1)) h)
    (k : Pf Γ (tr w p ρ (uncountableCardinal 1)) h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p ρ (cut 0 1)) (h+2400) ∧
    Pf Γ (tr w p ρ (low 0 1)) (h+2400) := by
  have ready : Bundle.Ready Γ w p ρ rankData h := by
    refine ⟨⟨fun q iq => ?_⟩,v,nt⟩
    simp only [rankData,List.mem_cons,List.not_mem_nil,or_false] at iq
    rcases iq with rfl | rfl | rfl
    · exact t
    · exact o
    exact k
  have sm : ∀ q ∈ rankData, depth q ≤ 2^220 := by
    simp only [rankData,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    decide +kernel
  exact ⟨Force.pad (ready.force higher le_rfl sm laws enough) (by omega),
    ready.force lower le_rfl sm laws enough⟩

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end
