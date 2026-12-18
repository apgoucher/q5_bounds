import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankResidual

/-! # Restricting ambient laws to a transitive set -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open Prepared.Tag (closedAt)
open Order.Compose (iffF)
open private Line.downF Line.powersF Line.omegaF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private LaverWA0.VonNeumannArithmetic.inductiveSet from Q5Bounds.Theory.VonNeumannArithmetic
variable {n d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
  {P : HF.Formula (n+1)} {x y z c : Fin n}

abbrev Proof (Γ : List (HF.Formula n)) (p : HF.Formula n) (d : Nat) := Deriv Γ p 4096 d

def downAt (c : Fin n) :=
  HF.Formula.all (.all (.imp (.mem 1 c.succ.succ) (.imp (.mem 0 1) (.mem 0 c.succ.succ))))

def inside (c : Fin n) (P : HF.Formula (n+1)) :=
  HF.Formula.imp (.all (.imp (.mem 0 c.succ) (.imp P .bot))) .bot

def restrictAt (c : Fin n) (P : HF.Formula (n+1)) :=
  HF.Formula.all (.imp (.mem 0 c.succ) P)

theorem useHyp (h : p ∈ Γ) : Proof Γ p 0 :=
  (Deriv.hyp h).enlarge (Nat.zero_le _) le_rfl

theorem more (q : HF.Formula n) (a : Proof Γ p d) : Proof (q :: Γ) p d :=
  a.weaken fun _ h => .tail _ h

theorem up (a : Proof Γ p d) :
    Proof (Γ.map (rename Fin.succ)) (rename Fin.succ p) d := a.subst _

theorem descend (h : Proof Γ (downAt c) 0)
    (i : Proof Γ (.mem x c) d) (j : Proof Γ (.mem y x) e) :
    Proof Γ (.mem y c) (max (max 4 d + 1) e + 1) := by
  have a : Proof Γ ((HF.Formula.mem x c).imp (.imp (.mem y x) (.mem y c))) 4 :=
    ((h.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  exact (a.mp i).mp j

theorem insideI (i : Fin n) (h : Proof Γ (.mem i c) d)
    (v : Proof Γ (rename (atSlot i) P) e) (sm : price (inside c P) ≤ 4096) :
    Proof Γ (inside c P) (max d e+12) := by
  let N := HF.Formula.all (.imp (.mem 0 c.succ) (.imp P .bot))
  have k : price N ≤ 4096 := by
    simp only [N,inside,price,depth] at sm ⊢
    omega
  have a : Proof (N :: Γ) ((HF.Formula.mem i c).imp ((rename (atSlot i) P).imp .bot)) 2 :=
    ((useHyp (p:=N) List.mem_cons_self).allE i).enlarge (max_le le_rfl k) le_rfl
  exact ((a.mp (more N h)).mp (more N v)).impI.enlarge (max_le le_rfl sm) (by omega)

theorem restrictAll (c : Fin n) (h : Proof Γ (.all P) d)
    (sm : price (restrictAt c P) ≤ 4096) : Proof Γ (restrictAt c P) (d+8) := by
  refine (more (.mem 0 c.succ) (h.fresh.enlarge (r:=4096) (e:=d+2) ?_ le_rfl)).impI.allI.enlarge ?_ le_rfl
  all_goals simp only [restrictAt,price,depth] at sm ⊢; omega

abbrev Deduces (p : HF.Formula 1) (a : PureZFCore.Axiom) :=
  Proof [Line.downF,p] (closedAt (PureZFCore.sentence a)) 4096

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Core
end
