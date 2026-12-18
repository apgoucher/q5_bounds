import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedUnfold
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairSyntax

/-! # The two arithmetic branches of the bounded pair test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open Values (carry room fit)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z a b c i j t u v k l : Fin n}

private theorem fromSmall (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (l : Pf Γ (.mem x y) 0) (op : Pf Γ (pairOp x y z) 0) :
    Pf Γ (pairF x y z) (2^221) := by
  have r := fit ((pairOpSize x y z).trans (by decide))
  have lower := lhsTo A (ap (op.left r) (ltFrom A nx ny (pad l (by decide))))
  have w : Pf Γ (Unpair.lower x y z) (max 0 (max (max 24 (2^220)+1) 3300+48)+24) :=
    l.andI lower (fit (by change depth (Unpair.lower x y z) ≤ 4000; rw [Unpair.lowerDepth];decide))
  exact pad (Unpair.left (p:=Unpair.lower x y z) (q:=Unpair.upper x y z)
    w (by rw [Unpair.lowerDepth];decide) (by rw [Unpair.upperDepth];decide)) (by decide)

private theorem fromLarge (A : Commutative.Facts Γ)
    (l : Pf Γ (.imp (.mem x y) .bot) 0) (op : Pf Γ (pairOp x y z) 0) :
    Pf Γ (pairF x y z) (2^221) := by
  have r := fit ((pairOpSize x y z).trans (by decide))
  have t := ltTo (x:=x) (y:=y) (A.map (Force.addContext Γ (ltAt x y))) (get List.mem_cons_self)
  have a : Pf Γ ((ltAt x y).imp .bot) (2^220+3) :=
    (ap (extra (ltAt x y) l) t).impI.enlarge
      (max_le le_rfl (fit (by have := ltSize x y; rw [depth,depth];omega))) (by decide)
  have b := rhsTo A (ap (op.right r) a)
  have w := l.andI b (fit (by change depth (Unpair.upper x y z) ≤ 4000; rw [Unpair.upperDepth];decide))
  exact pad (Unpair.right (p:=Unpair.lower x y z) (q:=Unpair.upper x y z)
    w (by rw [Unpair.lowerDepth];decide) (by rw [Unpair.upperDepth];decide)) (by decide)

/-- The two guarded equations recover the disjunctive arithmetic graph. -/
theorem pairOpTo (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (pairOp x y z) 0) : Pf Γ (pairF x y z) (2^222) := by
  let p := HF.Formula.mem x y
  let q := p.imp .bot
  have u := fromSmall (x:=x) (y:=y) (z:=z) (A.map (Force.addContext Γ p))
    (extra p nx) (extra p ny) (get List.mem_cons_self) (extra p h)
  have v := fromLarge (x:=x) (y:=y) (z:=z) (A.map (Force.addContext Γ q))
    (get List.mem_cons_self) (extra q h)
  have cases : Pf Γ (orF p q) 2 := (get (Γ:=q :: Γ) (d:=0) (p:=q)
    List.mem_cons_self).impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (Unpair.splitAt cases u v (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [MP.Tag.size];decide)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
