import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftStep
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftUnique

/-! # Reduction of the left successor equation to additive interchange -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v r s : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open private Unpair.twoOpen Unpair.underTwo from Q5Bounds.Q5.Lower.Frontend.CodeDecoderNext
open GroundMatrix.Terms

abbrev Ind (Γ : List (HF.Formula n)) := Order.closed n (Values.sep (point 1 0)) ∈ Γ

theorem Exchange.map (E : Exchange Γ) (k : Force.extend f Γ Δ) : Exchange Δ :=
  fun i => E (Force.comp k i)

theorem small : depth (point (1 : Fin 2) 0) ≤ 1000 := by
  have q := pairSize (2 : Fin 3) 0 1
  rw [point,depth,depth,AddAdvance.succDepth]
  change depth (pair (1 : Fin 2).succ 0 (0 : Fin 2).succ) ≤ 200 at q
  omega

open private LeftProof.advance from Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftStep

theorem paired (A : Data Γ) (X : Exchange Γ) (I : Ind Γ)
    (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512) :
    Pf Γ (point x i) (2^212+696) := by
  have c : Values.Cases Γ (point 1 0) x (2^212) := by
    refine ⟨small,?_,?_⟩
    · intro m Δ f k a h
      rw [testAt]
      let p := successor (f x).succ 0
      have u := start (b:=0) (i:=a.succ) ((A.map k).basis.env.next p)
        (num (bind Δ p) (num k nx)) (carry (bind Δ p) h) (get List.mem_cons_self)
      exact pad (close (x:=f x) (i:=a) u) (by decide)
    intro m Δ f k a b s h
    rw [testAt] at h ⊢
    let p := successor (f x).succ 0
    have j := bind Δ p
    have z := Force.comp k j
    have t := carry j h
    rw [pointMap] at t
    have v := specialize (b:=0) t (get List.mem_cons_self)
    have r : Pf (p :: Δ.map (rename Fin.succ)) (pair (f x).succ 0 b.succ) (2^210+1960) := by
      refine pad (takePair (p:=pair (f x).succ 0 b.succ) (e:=2^210+1864) v (pairSize ..) ?_) (by decide)
      intro l Θ g y t u m h r
      rw [pairMap]
      have o := Force.comp z y
      have e : Pf _ (successor (f x).succ 0) 24 :=
        get (Γ:=p :: Δ.map (rename Fin.succ)) List.mem_cons_self
      have ne := succMap y e
      have ns := succMap y (succMap j s)
      have l := LeftProof.advance (A.map o) (X.map o) (num o nx) ne ns m h r
      exact l
    exact pad (close (x:=f x) (i:=b) r) (by decide)
  rw [← testAt]
  exact c.induct A.seed I ni

theorem atIndex (A : Data Γ) (X : Exchange Γ) (I : Ind Γ) (C : Compare Γ)
    (s : Pf Γ (successor x b) 24) (m : Pf Γ (prodF x i t) 48)
    (h : Pf Γ (plus t i u) 48) : Pf Γ (prodF b i u) (2^213) := by
  have z : Pf Γ (MulAdvance.product x i t) 48 := m
  have l := z.left (show price (MulAdvance.product x i t) ≤ K by rw [price,MulAdvance.productDepth]; decide)
  have y := (z.right (show price (MulAdvance.product x i t) ≤ K by rw [price,MulAdvance.productDepth]; decide)).left
    (by simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)
  have a := specialize (paired A X I (pad l (by decide)) (pad y (by decide))) s
  refine pad (takePair (p:=prodF b i u) (e:=26000) a (by rw [Unpair.prodDepth]; decide) ?_) (by decide)
  intro k Δ f j r v p q g
  rw [Line.rename_prod]
  exact align (A.map j) (closedMap j C) (prodMap j m) (plusMap j h) p q g

theorem derive (A : Data Γ) (X : Exchange Γ) (I : Ind Γ) (C : Compare Γ) : Left Γ := by
  let p := successor (4 : Fin (n+5)) 3
  let q := prodF (4 : Fin (n+5)) 2 1
  let r := plus (1 : Fin (n+5)) 2 0
  let Ξ := ((((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)).map
    (rename Fin.succ)).map (rename Fin.succ)
  let Δ := r :: q :: p :: Ξ
  let f := fun i : Fin n => i.succ.succ.succ.succ.succ
  have k : Force.extend f Γ Δ := by
    intro u h
    have v : rename Fin.succ (rename Fin.succ (rename Fin.succ (rename Fin.succ
        (rename Fin.succ u)))) ∈ Ξ :=
      List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem
        (List.mem_map_of_mem (List.mem_map_of_mem h))))
    simp only [Line.rename_comp] at v
    exact .tail _ (.tail _ (.tail _ v))
  have a := atIndex (x:=4) (b:=3) (i:=2) (t:=1) (u:=0) (A.map k) (X.map k)
    (closedMap k I) (closedMap k C)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  unfold Δ Ξ at a
  have b := a.impI.impI.impI.allI.allI.allI.allI.allI
  apply b.enlarge _ (by decide)
  simp only [p,q,r,price,depth,AddAdvance.succDepth,Unpair.prodDepth,Unpair.plusDepth]
  decide

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
