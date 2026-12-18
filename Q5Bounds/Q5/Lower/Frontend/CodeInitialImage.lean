import Q5Bounds.Q5.Lower.Frontend.CodeInitialCore

/-! # The image of an ordinal in the initial section is ordinal

A rank computation at Y supplies one for x ∈ W ⊆ Y. Its output is x
by the ordinal rank law. Transport this single identity along the two
copies of x ↦ y and use ordinal-valuedness of the output.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Order.Compose
open SetArithmetic (rename two)
open GraphKit (rankFormula depth depth_ex depth_and depth_rename)
open Force (Pf pad ap get)
open Measure.Pinned (binary)
open Q5Bounds.Theory (ordinalFormula)
variable {n : Nat} {Γ : List (HF.Formula n)} {E W R L Y κ l x y : Fin n}

private theorem identityAt (c : Core Γ E W R L Y κ l) (mx : Pf Γ (.mem x W) 0)
    (ox : Pf Γ (ordinalFormula x) 0) : Pf Γ (Rho.rank x x) 900 := by
  have t : Pf Γ ((HF.Formula.mem x W).imp (.mem x Y)) 2 :=
    (c.part.includeW.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  have w := Rho.lower (s:=Y) (u:=l) (t:=x) (c.upper.eq.push (.mem x Y))
    (Order.extra _ c.second) (get List.mem_cons_self)
  have size : depth (Rho.gain x l) ≤ 430 := by
    have := Rho.rankSize x.succ 0
    simp only [Rho.gain,depth_ex,depth_and,depth]; omega
  have g := Hit.mk (w.inlineProof (ap t mx)) size
  have a := Hit.mk c.ordinalId (by have := Rho.fSize (0 : Fin (n+1)); rw [depth]; omega)
  have atX := a.atSlot x
  rw [Rho.renF] at atX
  let P := andF (Rho.rank x.succ 0) (.mem 0 l.succ)
  have q := ((atX.ap ox).fresh.under P).ap g.opened.left.pf
  have r := Rho.rankSize x x
  rw [Rho.rank,binary,depth_rename] at r
  have eq := c.upper.eq.next P
  have change := eq.substitute rankFormula (r.trans (by decide)) (d:=25)
    (two 0 x.succ) (two x.succ x.succ)
    (Fin.cases q.pf (Fin.cases (pad (eq.refl _) (by decide)) fun i => i.elim0))
  have same := ap change g.opened.left.pf
  refine g.elim (p:=Rho.rank x x) (e:=852) ?_ (small (Rho.rankSize ..))
  rw [Rho.renRank]
  exact done (pad same (by omega))

theorem Core.imageOrd (c : Core Γ E W R L Y κ l) (mx : Pf Γ (.mem x W) 0)
    (ox : Pf Γ (ordinalFormula x) 0) (xy : Pf Γ (entry E x y) 0) :
    Pf Γ (ordinalFormula y) (2^231) := by
  have h := applyTwo (c.rank.sm.trans (by decide)) c.rank.send xy xy
  have move : Pf Γ ((Rho.rank x x).imp (Rho.rank y y)) 124 := h.left (capGap (by
    have := c.rank.sm
    simp only [depth_and,depth,binary,depth_rename]; omega))
  exact pad (c.ord (x:=y) (ap move (identityAt c mx ox))) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
