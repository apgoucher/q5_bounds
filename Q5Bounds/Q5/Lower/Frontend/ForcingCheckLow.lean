import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowRules

/-! # Every checked smaller ordinal is fixed in the collected graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Force (Pf K T N checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose Order.Compose.Joint
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b s u v z d j t x y A C R h g k U : Fin n}

open GroundRules (Ready)
variable {E : Fin n}

def fixed (E L : Fin n) :=
  HF.Formula.all ((HF.Formula.mem 0 L.succ).imp (entry E.succ 0 0))

def fixedLow (E κ : Fin n) := HF.Formula.all
  ((HF.Formula.mem 0 κ.succ).imp (.all ((checkAt 0 1).imp (entry E.succ.succ 0 0))))

def family (E κ L : Fin n) := andF (low κ L) (fixedLow E κ)

def uniform (E : Fin n) := HF.Formula.all (.all
  ((regularF 1).imp ((level 1 0).imp ((fixed E.succ.succ 0).imp (family E.succ.succ 1 0)))))

theorem renFixed (f : Fin n → Fin m) (E L : Fin n) :
    rename f (fixed E L) = fixed (f E) (f L) := by
  simp only [fixed,rename,Graph.entryEq]
  rfl

theorem lowDepth (κ L : Fin n) : depth (low κ L) ≤ 53 := by
  have a := claimDepth 0 κ.succ L.succ
  rw [low,depth]
  omega

theorem fixedDepth (E L : Fin n) : depth (fixed E L) ≤ 62 := by
  have a := Graph.entDepth E.succ 0 0
  simp only [fixed,depth]
  omega

theorem familyDepth (E κ L : Fin n) : depth (family E κ L) ≤ 70 := by
  have a := Graph.entDepth E.succ.succ 0 0
  have b := lowDepth κ L
  simp only [family,depth_and,fixedLow,depth,CheckSeparation.checkHeight]
  omega

theorem uniformDepth (E : Fin n) : depth (uniform E) ≤ 205 := by
  have a := regDepth (1 : Fin (n+2))
  have b := levelDepth (1 : Fin (n+2)) 0
  have c := fixedDepth E.succ.succ 0
  have d := familyDepth E.succ.succ 1 0
  simp only [uniform,depth]
  omega

theorem atLevel (r : Ready Γ rules) (reg : Pf Γ (regularF κ) 24)
    (lev : Pf Γ (level κ L) 24) (fx : Pf Γ (fixed E L) 24) :
    Pf Γ (family E κ L) (T+2400) := by
  let P := HF.Formula.mem 0 κ.succ
  let Q := checkAt (0 : Fin (n+2)) 1
  have a := Hit.mk (lowAt r reg lev) (small (lowDepth ..))
  have b := a.fresh.start.fresh.start
  have z := ((Hit.mk fx (small (fixedDepth ..))).push P).push Q
  rw [renFixed,renFixed] at z
  have m := z.atSlot 0
  rw [rename,rename,Graph.entryEq] at m
  have k := m.ap b.pf
  have p : Goal Γ (fixedLow E κ) (T+2317) := (done k.pf).imp.all.imp.all
  exact ((done a.pf).leftRight p).raise (by decide) (small (familyDepth ..))

/-- The fixed segment is exactly the one in the eight-slot graph premise. -/
theorem fromPremise (r : Ready Γ rules) {α : Fin 8 → Fin n}
    (reg : Pf Γ (regularF (α 1)) 24)
    (fx : Pf Γ (rename α GraphKit.Premise.fixed) 0) :
    Pf Γ (family (α 0) (α 1) (α 7)) (T+2400) := by
  rw [GraphKit.Premise.fixed,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at fx
  change Pf Γ (andF (level (α 1) (α 7)) (fixed (α 0) (α 7))) 0 at fx
  have a := Hit.mk fx (by
    have b := levelDepth (α 1) (α 7)
    have c := fixedDepth (α 0) (α 7)
    rw [depth_and]
    omega)
  exact atLevel r reg a.left.pf a.right.pf

theorem renFamily (f : Fin n → Fin m) (E κ L : Fin n) :
    rename f (family E κ L) = family (f E) (f κ) (f L) := by
  simp only [family,Line.rename_and,low,fixedLow,rename,renClaim,renCheck,Graph.entryEq]
  rfl

theorem atCheck {i j : Nat} (p : Pf Γ (family E κ L) e)
    (h : Pf Γ (.mem d κ) i) (k : Pf Γ (checkAt t d) j) :
    Pf Γ (entry E t t) (max (max e i) j + 30) := by
  have b := (Hit.mk p (small (familyDepth ..))).right.atSlot d
  simp only [rename,renCheck,Graph.entryEq] at b
  have u := (b.ap h).atSlot t
  rw [rename,renCheck,Graph.entryEq] at u
  exact pad (u.ap k).pf (by omega)

theorem uniformAt (r : Ready Γ rules) (E : Fin n) :
    Pf Γ (uniform E) (T+2414) := by
  let Ξ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  let Δ := fixed E.succ.succ 0 :: level 1 0 :: regularF 1 :: Ξ
  have i : Force.extend (Fin.succ ∘ Fin.succ) Γ Δ := by
    intro p h
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem h))))
  have p : Pf Δ (family E.succ.succ 1 0) (T+2400) :=
    atLevel (r.map i) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (done p).imp.imp.imp.all.all (small (uniformDepth E))

/-- Directly consume the three projections of the first hierarchy matrix. -/
theorem projected (r : Ready Γ rules) (reg : Pf Γ (regularF κ) 1200)
    (lev : Pf Γ (level κ L) 1200) (fx : Pf Γ (fixed E L) 1200) :
    Pf Γ (family E κ L) (T+4096) := by
  have a := (Hit.mk (uniformAt r E) (small (uniformDepth ..))).atSlot κ
  simp only [rename,renReg,renLevel,renFixed,renFamily] at a
  have b := a.atSlot L
  simp only [rename,renReg,renLevel,renFixed,renFamily] at b
  exact pad (((b.ap reg).ap lev).ap fx).pf (by decide)

open Q5Bounds.Q5
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open RawAccessibleNames (guard)
open Proof
open GraphCollect (opened roster classKey rosterRank)
open GraphKit (ambient)

private theorem live : Deduction opened (guard top) K (2^253+4644) := by
  have v : Deduction opened (roster classKey .here) 0 0 := .hyp .here
  apply v.left.enlarge _ (by decide)
  have r := rosterRank classKey .here
  change max 0 (formulaRank ((roster classKey .here).imp (guard top))) ≤ K
  rw [formulaRank,RawCollect.guardRank]
  unfold K
  omega

/-- With the graph in the newest raw slot this requires no extra hypotheses. -/
theorem atOpened :
    Deduction opened (ambient (uniform 0) (fun _ : Fin 1 => top)) K (2^253+T+8740) := by
  have b : Supply opened (fun _ : Fin 1 => top) [] K (2^253+4644) :=
    ⟨fun _ => live,fun _ h => (List.not_mem_nil h).elim⟩
  exact (paid.run b (uniformAt (GroundRules.ready rules []) 0)).enlarge le_rfl (by decide)

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
