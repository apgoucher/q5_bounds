import Q5Bounds.Q5.Lower.Frontend.CodeTotalNameLabel

/-! # Rank preserving witnesses for the name action -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total

open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Goal done Hit renIn)
open Decide
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M H F x y z v w u a b p q r s : Fin n} {t : Target}
    {P Q : HF.Formula n} {ν α β γ δ ρ : Fin n}

open Order.Compose (trans)
open Order.Compose.Rank (Layer carryIn)
open private isPair from Q5Bounds.Q5.Lower.Frontend.CodePermutationName

/-- The two components come from independent graphs. Preserve the two
intermediate ordinals from the original pair when constructing the new one. -/
private theorem assembleName (pairs : Order.pairLaw n ∈ Γ)
    (lo : Layer Γ γ) (mid : Layer Γ δ) (hi : Layer Γ ν)
    (gd : Pf Γ (.mem γ δ) 24) (dn : Pf Γ (.mem δ ν) 24)
    (o : Pf Γ (ordered u r v) 0) (left : Pf Γ (value H γ u) (2^190))
    (right : Pf Γ (labelImage F γ r) (2^190+1616)) :
    Pf Γ (image .name H F ν v) (2^190+1712) := by
  refine byValue (d:=2^190+1664) left ((imageSize ..).trans (by decide)) ?_
  intro m Δ f i x lx ux
  rw [renImage]
  have h := carry i right
  rw [renLabelImage] at h
  refine byLabel (d:=2^100+1600) h ((imageSize ..).trans (by decide)) ?_
  intro j Θ g k y ly ry
  rw [renImage]
  have ik := comp i k
  have lx' := carryIn k lx
  refine byNewPair (d:=196) (Graph.carryPair ik pairs) (lo.map ik) (mid.map ik)
    (hi.map ik) (carry ik gd) (carry ik dn) lx' ly
    ((imageSize ..).trans (by decide)) ?_
  intro n' Ξ σ t w tag level
  rw [renImage]
  have i' := comp ik t
  have k' := comp k t
  have e := carry k' ux
  rw [Graph.entryEq] at e
  have l := carry t ry
  rw [renLabel] at l
  exact imageIntro level (nameMatchIntro (u:=σ (g (f u))) (r:=σ (g (f r)))
    (v:=σ (g (f v))) (a:=σ (g x)) (s:=σ y) (w:=w) (carry i' o) tag e l)

/-- The recursive name argument uses γ itself. A singleton label uses
an ordinal strictly below γ. Both are strictly below the given ν. -/
private theorem pairImage (a : CheckRank.Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (recH : Below Γ H ν) (recF : Below Γ F ν)
    (l : Pf Γ (inLevelF v ν) 24) (o : Pf Γ (ordered u r v) 0) :
    Pf Γ (image .name H F ν v) (2^190+3212) := by
  refine byLowerPair (d:=2^190+1712) (l:=u) (r:=r) a nb l (pad o (by decide))
    ((imageSize ..).trans (by decide)) ?_
  intro m Δ f i γ δ gd dn gb _ lo mid lu lr
  rw [renImage]
  have hi := (a.below nb).map i
  have gn := trans hi.ordinal dn gd
  have left := recH i γ (f u) (pad gn (by decide)) (pad lu (by decide))
  have right := atLabel (a.map i) gb hi (pad gn (by decide)) (Graph.carryPair i pairs)
    (recF.map i) lr
  exact assembleName (Graph.carryPair i pairs) lo mid hi gd dn
    (u:=f u) (r:=f r) (v:=f v) (carry i o) left right

theorem nameCost (a : CheckRank.Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (recH : Below Γ H ν) (recF : Below Γ F ν)
    (l : Pf Γ (inLevelF v ν) 24) : Pf Γ (image .name H F ν v) (2^190+3328) := by
  refine byShape (d:=2^190+3308) (e:=64) (isPair v) (of_decide_eq_true rfl)
    ((imageSize ..).trans (by decide)) ?_ ?_
  · have h : Pf (isPair v :: Γ) (isPair v) 0 := get List.mem_cons_self
    refine openPair (e:=2^190+3212) h (of_decide_eq_true rfl)
      ((imageSize ..).trans (by decide)) ?_
    intro Θ i o
    rw [renImage]
    have j := comp (plusHyp Γ (isPair v)) i
    have ll := carryIn j l
    exact pairImage (u:=1) (r:=0) (v:=v.succ.succ) (a.map j) (carry j nb)
      (Graph.carryPair j pairs) (recH.map j) (recF.map j) ll o
  · exact imageIntro (extra _ l) (fixedNonpair (H:=H) (F:=F) (v:=v)
      (a.ground.equality.push _) (get List.mem_cons_self))

/-- Totality for an individual member of an arbitrary set. The two
recursive graph hypotheses are used only at earlier levels. -/
theorem name (a : CheckRank.Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (recH : Below Γ H ν) (recF : Below Γ F ν)
    (l : Pf Γ (inLevelF v ν) 24) : Pf Γ (image .name H F ν v) (2^230) :=
  pad (nameCost a nb pairs recH recF l) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
