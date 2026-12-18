import Q5Bounds.Q5.Lower.Frontend.CodeTotalNameIntro
import Q5Bounds.Q5.Lower.Frontend.CodeTotalPairSingle

/-! # The image of a raw label stays in its given level -/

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

/-- Rebuild a singleton in level γ over an image in the same lower
level ρ as its original point. The recursive graph is needed only at ρ. -/
private theorem moveSingleton (a : CheckRank.Frame Γ b M) (gb : Pf Γ (.mem γ b) 24)
    (hi : Layer Γ ν) (gn : Pf Γ (.mem γ ν) 512) (pairs : Order.pairLaw n ∈ Γ)
    (recF : Below Γ F ν) (l : Pf Γ (inLevelF r γ) 24) (o : Pf Γ (doubleton p p r) 0) :
    Pf Γ (labelImage F γ r) (2^190+1548) := by
  refine byLowerSingleton (d:=2^190+48) (l:=p) a gb l (pad o (by decide))
    ((labelImageSize ..).trans (by decide)) ?_
  intro m Δ f i ρ rg _ lo hp
  rw [renLabelImage]
  have rn := trans (hi.map i).ordinal (t:=f γ) (carry i gn) rg
  have h := recF i ρ (f p) (pad rn (by decide)) (pad hp (by decide))
  refine byValue (d:=2^100+1600) h ((labelImageSize ..).trans (by decide)) ?_
  intro j Θ g k q hq e
  rw [renLabelImage]
  have ik := comp i k
  refine byNewSingleton (d:=148) (Graph.carryPair ik pairs) (lo.map k)
    ((a.below gb).map ik) (carry k rg) hq ((labelImageSize ..).trans (by decide)) ?_
  intro n' Ξ σ u s tag level
  rw [renLabelImage]
  exact labelIntro level (singletonLabel (p:=σ (g (f p))) (q:=σ q) (r:=σ (g (f r)))
    (F:=σ (g (f F))) (carry (comp ik u) o) tag (carry u e))

/-- The fallback alternative leaves a nonsingleton label unchanged. -/
theorem atLabel (a : CheckRank.Frame Γ b M) (gb : Pf Γ (.mem γ b) 24)
    (hi : Layer Γ ν) (gn : Pf Γ (.mem γ ν) 512) (pairs : Order.pairLaw n ∈ Γ)
    (recF : Below Γ F ν) (l : Pf Γ (inLevelF r γ) 24) :
    Pf Γ (labelImage F γ r) (2^190+1616) := by
  let A := ex (doubleton 0 0 r.succ)
  refine byShape (d:=2^190+1596) (e:=64) A (of_decide_eq_true rfl)
    ((labelImageSize ..).trans (by decide)) ?_ ?_
  · have h : Pf (A :: Γ) A 0 := get List.mem_cons_self
    refine openAt (e:=2^190+1548) h (of_decide_eq_true rfl)
      ((labelImageSize ..).trans (by decide)) ?_
    intro Δ i o
    rw [renLabelImage]
    have j := comp (plusHyp Γ A) i
    exact moveSingleton (p:=0) (r:=r.succ) (γ:=γ.succ) (a.map j) (carry j gb)
      (hi.map j) (carry j gn) (Graph.carryPair j pairs) (recF.map j) (carryIn j l) o
  · exact labelIntro (extra _ l) (fixedLabel (F:=F) (r:=r) (a.ground.equality.push _)
      (get List.mem_cons_self))

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
