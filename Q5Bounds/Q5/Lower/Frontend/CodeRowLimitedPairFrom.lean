import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairMake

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

theorem lhsSize (x y z : Fin n) : depth (lhs x y z) ≤ 200 := by
  have h := pairOpSize x y z
  rw [pairOp,depth_and,depth] at h
  omega

theorem rhsSize (x y z : Fin n) : depth (rhsPair x y z) ≤ 200 := by
  have h := pairOpSize x y z
  rw [pairOp,depth_and,depth,depth] at h
  omega

private theorem lo (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (Unpair.lower x y z) 0) : Pf Γ (pairOp x y z) (2^221) := by
  have r := fit (p:=Unpair.lower x y z) (by rw [Unpair.lowerDepth];decide)
  have p := ltFrom A nx ny (pad (h.left r) (by decide))
  have l := lhsSize x y z
  have u := rhsSize x y z
  have v := ltSize x y
  have q : Pf Γ (lhs x y z) 300 := by
    refine pad (read (T:=lhs x y z) (e:=180) (h.right r)
      (by rw [depth_ex,depth_and,Unpair.prodDepth,Unpair.plusDepth];decide)
      (l.trans (by decide)) ?_) (by decide)
    intro Δ f s t
    rw [lhsMap]
    exact lhsMake (A.map f).data.basis.env s (pad t (by decide))
      (fit ((lhsSize ..).trans (by decide)))
  let N := (ltAt x y).imp .bot
  have a : Pf Γ ((ltAt x y).imp (lhs x y z)) 302 :=
    (extra (ltAt x y) q).impI.enlarge (max_le le_rfl (fit (by rw [depth];omega))) le_rfl
  have b : Pf Γ (N.imp (rhsPair x y z)) (2^220+20) := by
    have bad := ap (get (p:=N) (d:=0) List.mem_cons_self) (extra N p)
    apply (extra ((rhsPair x y z).imp .bot) bad).impI.classical.impI.enlarge _ (by decide)
    simp only [N,price,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
    omega
  exact pad (a.andI b (fit ((pairOpSize x y z).trans (by decide)))) (by decide)

private theorem hi (A : Commutative.Facts Γ)
    (h : Pf Γ (Unpair.upper x y z) 0) : Pf Γ (pairOp x y z) (2^221) := by
  have r := fit (p:=Unpair.upper x y z) (by rw [Unpair.upperDepth];decide)
  have l := lhsSize x y z
  have u := rhsSize x y z
  have v := ltSize x y
  have q : Pf Γ (rhsPair x y z) 400 := by
    refine pad (openTwo (T:=rhsPair x y z) (e:=228) (h.right r)
      (by rw [depth_ex,depth_ex,depth_and,depth_and,Unpair.prodDepth,Unpair.plusDepth,Unpair.plusDepth];decide)
      (u.trans (by decide)) ?_) (by decide)
    intro Δ f s t w
    rw [rhsPairMap]
    exact rhsMake (A.map f).data.basis.env s t w
      (fit ((rhsSize ..).trans (by decide)))
  let N := (ltAt x y).imp .bot
  have a : Pf Γ ((ltAt x y).imp (lhs x y z)) (2^220+20) := by
    have t := ltTo (x:=x) (y:=y) (A.map (Force.addContext Γ (ltAt x y))) (get List.mem_cons_self)
    have bad := ap (extra (ltAt x y) (h.left r)) t
    apply (extra ((lhs x y z).imp .bot) bad).impI.classical.impI.enlarge _ (by decide)
    simp only [price,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
    omega
  have b : Pf Γ (N.imp (rhsPair x y z)) 402 :=
    (extra N q).impI.enlarge (max_le le_rfl (fit (by simp only [N,depth];omega))) le_rfl
  exact pad (a.andI b (fit ((pairOpSize x y z).trans (by decide)))) (by decide)

theorem pairOpFrom (A : Commutative.Facts Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (pairF x y z) 0) : Pf Γ (pairOp x y z) (2^222) := by
  let p := Unpair.lower x y z
  let q := Unpair.upper x y z
  have a := lo (x:=x) (y:=y) (z:=z) (A.map (Force.addContext Γ p))
    (extra p nx) (extra p ny) (get List.mem_cons_self)
  have b := hi (x:=x) (y:=y) (z:=z) (A.map (Force.addContext Γ q)) (get List.mem_cons_self)
  have g : Pf Γ (orF p q) 0 := h
  exact pad (Unpair.splitAt g a b (by unfold p; rw [Unpair.lowerDepth];decide)
    (by unfold q; rw [Unpair.upperDepth];decide) (pairOpSize x y z)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
