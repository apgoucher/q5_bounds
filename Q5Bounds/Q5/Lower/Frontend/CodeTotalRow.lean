import Q5Bounds.Q5.Lower.Frontend.CodeTotalRowBuild

/-! # Totality of the member relation for syntactic condition rows -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Hit Goal done)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Decide
open Q5Bounds.Choice.SetForcing.Term (rowF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

namespace Total
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {F S M b ν γ δ ρ σ τ i j a u v w x y p q : Fin n}
    {Q : HF.Formula n}

private theorem replaceParts (k : CheckRank.Frame Γ b M)
    (pairs : Order.pairLaw n ∈ Γ) (s : Swaps Γ S) (recF : Below Γ F ν)
    (gb : Pf Γ (.mem γ b) 24)
    (lo : Order.Compose.Rank.Layer Γ γ) (mid : Order.Compose.Rank.Layer Γ δ)
    (hi : Order.Compose.Rank.Layer Γ ν) (gd : Pf Γ (.mem γ δ) 24)
    (dn : Pf Γ (.mem δ ν) 24) (pl : Pf Γ (inLevelF p γ) 24)
    (qr : Pf Γ (inLevelF q γ) 24) (parts : Row Γ v τ i y a p q)
    (src : Pf Γ (rowF v τ i y a) 0) : Pf Γ (image .condition F S ν v) (2^200+3200) := by
  refine byLeftRow (Q:=image .condition F S ν v) (d:=2^190+3200) k gb pairs s pl parts.left
    ((imageSize ..).trans (by decide)) ?_
  intro m Δ f c j l sw left hl
  rw [renImage]
  have gn := Order.Compose.trans hi.ordinal dn gd
  refine byRightRow (Q:=image .condition (f F) (f S) (f ν) (f v)) (d:=2^100+1600) (k.map c)
    (γ:=f γ) (carry c gb) (Graph.carryPair c pairs) (Below.map recF c) (hi.map c)
    (carry c gn) (Order.Compose.Rank.carryIn c qr) (parts.map c).right
    ((imageSize ..).trans (by decide)) ?_
  intro m' Θ g z u r e right hr
  rw [renImage]
  have cz := comp c z
  have hl' := Order.Compose.Rank.carryIn z hl
  refine byNewPair (Q:=image .condition (g (f F)) (g (f S)) (g (f ν)) (g (f v))) (d:=268)
    (Graph.carryPair cz pairs) (lo.map cz) (mid.map cz) (hi.map cz) (carry cz gd)
    (carry cz dn) hl' hr ((imageSize ..).trans (by decide)) ?_
  intro m'' Λ h t w out hw
  rw [renImage]
  have zt := comp z t
  have all := comp c zt
  exact imageIntro hw (newRowMember (τ:=h (g (f τ))) (i:=h (g (f i))) (y:=h (g (f y)))
    (a:=h (g (f a))) (j:=h (g j)) (u:=h u) (p:=h (g l)) (q:=h r)
    (carry all src) (carry zt sw) (carry t e) (carry zt left) (carry t right) out)

private theorem positiveRow (k : CheckRank.Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (pairs : Order.pairLaw n ∈ Γ) (s : Swaps Γ S) (recF : Below Γ F ν)
    (l : Pf Γ (inLevelF v ν) 24) (src : Pf Γ (rowF v τ i y a) 0) :
    Pf Γ (image .condition F S ν v) (2^200+4796) := by
  refine openRow (Q:=image .condition F S ν v) (e:=2^200+4700)
    src ((imageSize ..).trans (by decide)) ?_
  intro m Δ f c p q parts
  rw [renImage]
  refine byLowerPair (Q:=image .condition (f F) (f S) (f ν) (f v)) (d:=2^200+3200)
    (k.map c) (ν:=f ν) (carry c nb) (Order.Compose.Rank.carryIn c l) parts.root
    ((imageSize ..).trans (by decide)) ?_
  intro m' Θ g z γ δ gd dn gb _ lo mid pl qr
  rw [renImage]
  have cz := comp c z
  exact replaceParts (k.map cz) (Graph.carryPair cz pairs) (s.map cz) (Below.map recF cz)
    gb lo mid ((k.below nb).map cz) gd dn pl qr (parts.map z) (carry cz src)

/-- Every member has a condition match in its original level. -/
theorem condition (a : CheckRank.Frame Γ b M) (nb : Pf Γ (.mem ν b) 24)
    (p : Order.pairLaw n ∈ Γ) (s : Swaps Γ S) (recF : Below Γ F ν)
    (l : Pf Γ (inLevelF v ν) 24) : Pf Γ (image .condition F S ν v) (2^230) := by
  refine pad (byShape (Q:=image .condition F S ν v) (isRow v)
    (by rw [isRowDepth]; decide) ((imageSize ..).trans (by decide))
    (d:=2^200+4988) (e:=64) ?_ ?_) (by decide)
  · have h : Pf (isRow v :: Γ) (isRow v) 0 := get List.mem_cons_self
    refine openFour (Q:=image .condition F S ν v) (e:=2^200+4796)
      h (by rw [rowDepth]; decide) ((imageSize ..).trans (by decide)) ?_
    intro Δ z src
    have i := comp (plusHyp Γ (isRow v)) z
    rw [renImage]
    exact positiveRow (a.map i) (ν:=up4 ν) (carry i nb) (Graph.carryPair i p)
      (s.map i) (Below.map recF i) (Order.Compose.Rank.carryIn i l)
      (τ:=3) (i:=2) (y:=1) (a:=0) src
  · exact imageIntro (extra _ l) (fixedNonrow (s.eq.push _) (get List.mem_cons_self))

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
