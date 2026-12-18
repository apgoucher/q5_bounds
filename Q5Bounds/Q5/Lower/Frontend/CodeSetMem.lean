import Q5Bounds.Q5.Lower.Frontend.CodeSetMemRegular

/-! # The two atomic membership laws from the order alone -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Atoms
open Q5Bounds.Q5.Lower
open LaverWA0
open SetArithmetic (two)
open GraphKit (depth)
open Force (Pf Site valid edge tr N K get pad)
open private CodeInduction.Line.Ground.depth_bound
  from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open Mem

variable {n : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {Ω : List (HF.Formula 1)}

private theorem add (o : Force.Preorder Γ w) (a : HF.Formula n) :
    Force.Preorder (a :: Γ) w :=
  o.map Mem.plus

theorem memDownAt (o : Force.Preorder Γ w) (p q x y : Fin n) :
    Pf Γ ((valid w p).imp ((valid w q).imp ((edge w q p).imp
      ((tr w p (two x y) (.mem 0 1)).imp (tr w q (two x y) (.mem 0 1)))))) (2^240) := by
  let Δ := mem w p x y :: edge w q p :: valid w q :: valid w p :: Γ
  have l : Force.Preorder Δ w :=
    add (add (add (add o (valid w p)) (valid w q)) (edge w q p)) (mem w p x y)
  have vp : Pf Δ (valid w p) V := get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have vq : Pf Δ (valid w q) 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have e : Pf Δ (edge w q p) 0 := get (.tail _ List.mem_cons_self)
  have linkQP := vq.andI e (cap (linkDepth w q p) (by decide))
  have h := downward (x:=x) (y:=y) l vp (pad linkQP (by decide)) (get List.mem_cons_self)
  apply h.impI.impI.impI.impI.enlarge _ (by decide)
  have da := validDepth w p
  have db := validDepth w q
  have dc := edgeDepth w q p
  have dd := memDepth w p x y
  have de := memDepth w q x y
  simp only [price,depth,K]
  omega

theorem memRegularAt (o : Force.Preorder Γ w) (p x y : Fin n) :
    Pf Γ (Force.regMem w p x y) (2^240) := by
  let nn := tr w p (two x y) (N (N Mem.atom))
  have l := add (add o (valid w p)) nn
  have h := regular (x:=x) (y:=y) (p:=p) l (get List.mem_cons_self)
  apply h.impI.impI.enlarge _ (by decide)
  have da := validDepth w p
  have db := memDepth w p x y
  have dc : depth nn ≤ 100 :=
    (CodeInduction.Line.Ground.depth_bound (N (N Mem.atom)) p w.carrier w.order w.names
      (two x y)).trans (by decide)
  simp only [price,depth,K]
  omega

theorem memberLaw (o : Force.Preorder Γ w) : Force.MemberLaw Γ w :=
  ⟨memRegularAt o, fun ι => memRegularAt (o.map ι)⟩

theorem downMemOfOrder (o : Force.Preorder (context Ω) site) :
    Pf (context Ω) (descent (.mem 0 1)) (2^240) := memDownAt o 0 1 2 3

theorem regularMemOfOrder (o : Force.Preorder (context Ω) site) :
    Pf (context Ω) (regularity (.mem 0 1)) (2^240) := memRegularAt o 0 2 3

end Q5Bounds.Frontend.SetProof.Atoms
end
