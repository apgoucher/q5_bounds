import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyDCWitness

/-! # Reducing the localization premise to one instance of forced failure -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
open Q5Bounds.Q5 Q5Bounds.Q5.Lower GraphKit
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Line.Ground (beforeF inductionF progressiveF)
open Force (K Pf get pad ap)
open Q5Bounds.Frontend.SetProof.Order (extra)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Critical.allOrder Critical.sets Critical.lim
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth

variable {n d e : Nat} {Γ : List (HF.Formula n)}

open Prepared (telescope shiftSlots openBlock telescopeDepth)

/-- In slots s, R, x, t, i, C, D, κ the condition s is valid and
    forces the full failure, including DC below t. -/
def recordF : HF.Formula 8 :=
  andF (.mem 0 5) (forced 0 5 6 1 2 3)

def failureF := telescope 5 3 recordF

private theorem failSmall : depth Critical.failure ≤ 120 := by
  simp only [Critical.failure,depth,depth_and,depth_ex,depth_rename]
  decide +kernel

private theorem smallRecord {u : HF.Formula 8} {y : Nat}
    (a : depth u ≤ 86 + 4 * y) (b : y ≤ 120) :
    depth (andF (.mem 0 5) u) ≤ 574 := by
  rw [depth_and,depth]
  omega

private theorem recordDepth : depth recordF ≤ 574 :=
  smallRecord (Critical.forceDepth Critical.failure (0 : Fin 8) 5 6 (three 1 2 3)) failSmall

private theorem smallScope {u : HF.Formula 8} (sm : depth u ≤ 574) :
    depth (telescope 5 3 u) ≤ 583 := by
  rw [telescopeDepth]
  exact Nat.add_le_add_right sm _

theorem failureDepth : depth failureF ≤ 583 := smallScope recordDepth

theorem fromFailure {Δ : List (HF.Formula 5)} (eql : Order.EqEnv Δ)
    (pair : Order.pairLaw 5 ∈ Δ)
    (c : Pf Δ (rename (two 2 4) (Orders.setF Orders.carrierF)) d)
    (r : Pf Δ (rename (two 3 4) (Orders.setF Orders.edgeF)) d)
    (hi : Pf Δ (.mem 1 4) d) (t : Pf Δ test d) (h : Pf Δ failureF d) :
    Pf Δ (bad 4) (max 80 d + 459) := by
  let f := shiftSlots 5 3
  let Θ := recordF :: Δ.map (rename f)
  have j : Force.extend f Δ Θ := fun _ ha => .tail _ (List.mem_map_of_mem ha)
  have a := Force.carry j c
  have b := Force.carry j r
  have u := Force.carry j t
  rw [Line.rename_comp,SetArithmetic.two_map] at a b
  rw [test,Line.rename_comp,SetArithmetic.three_map] at u
  have p : Pf Θ recordF 0 := get List.mem_cons_self
  have fit := fits (recordDepth.trans (by decide))
  have s : Pf Θ (.mem 0 5) 24 := p.left fit
  have v : Pf Θ (forced 0 5 6 1 2 3) 24 := p.right fit
  have y := byPair (s:=0) (C:=5) (D:=6) (R:=1) (x:=2) (t:=3) (i:=4) (κ:=7)
    (eql.map j) (j _ pair) (pad a (le_max_right 80 d))
    (pad b (le_max_right 80 d)) (pad (Force.carry j hi) (le_max_right 80 d))
    (pad s (by omega)) (pad u (le_max_right 80 d)) (pad v (by omega))
  have w : Pf Θ (rename f (bad 4)) (max 80 d + 312) := by
    rw [bad,Line.rename_comp]
    exact pad y (by omega)
  exact pad (openBlock (n:=5) (m:=3) (u:=recordF) (v:=bad 4) h w
    (room (failureDepth.trans (by decide))) (room ((badDepth 4).trans (by decide)))) (by omega)

def withLength (Δ : List (HF.Formula 3)) : List (HF.Formula 4) :=
  .mem 0 3 :: beforeF predicate :: Δ.map (rename Fin.succ)

def withCheck (Δ : List (HF.Formula 3)) : List (HF.Formula 5) :=
  success.imp .bot :: test :: (withLength Δ).map (rename Fin.succ)

private theorem abstractFailure {Δ : List (HF.Formula 3)}
    {H : HF.Formula 4} {P Q B : HF.Formula 5}
    (sm : depth (.all (.imp H (.imp (.mem 0 3)
      (.all (P.imp ((Q.imp .bot).imp B)))))) ≤ 632)
    (h : Pf (Q.imp .bot :: P ::
       (HF.Formula.mem 0 (3 : Fin 4) :: H :: Δ.map (rename Fin.succ)).map (rename Fin.succ)) B d) :
    Pf Δ (.all (.imp H (.imp (.mem 0 3)
      (.all (P.imp ((Q.imp .bot).imp B)))))) (d+16) := by
  apply h.impI.impI.allI.impI.impI.allI.enlarge _ le_rfl
  simp only [price,K,depth] at sm ⊢
  omega

/-- Only the assertion on the three witnesses remains in the open scope.
    Their container is supplied by the original Pairing and equality laws. -/
theorem locateOfFailure {Δ : List (HF.Formula 3)} (eql : Order.EqEnv Δ)
    (pair : Order.pairLaw 3 ∈ Δ) (c : Pf Δ carrier d) (r : Pf Δ relation d)
    (h : Pf (withCheck Δ) failureF d) :
    Pf Δ locate (max 80 d + 475) := by
  have j : Force.extend Fin.succ Δ (withLength Δ) :=
    fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i))
  have k : Force.extend Fin.succ (withLength Δ) (withCheck Δ) :=
    fun _ i => .tail _ (.tail _ (List.mem_map_of_mem i))
  have a := Force.carry k (Force.carry j c)
  have b := Force.carry k (Force.carry j r)
  rw [carrier,Line.rename_comp,Line.rename_comp,SetArithmetic.two_map] at a
  rw [relation,Line.rename_comp,Line.rename_comp,SetArithmetic.two_map] at b
  have t : Pf (withCheck Δ) test d := get (.tail _ List.mem_cons_self)
  have u : Pf (withCheck Δ) (.mem 1 4) d :=
    get (k (.mem 0 3) List.mem_cons_self)
  have v := fromFailure ((eql.map j).map k) (k _ (j _ pair)) a b u t h
  exact abstractFailure (H:=beforeF predicate) (P:=test) (Q:=success) (B:=bad 4) locateDepth v

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
end
