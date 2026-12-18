import Q5Bounds.Q5.Lower.Frontend.CodeDecoderExchangeRows

/-! # Building adjacent sums by numerical induction

At zero the two old arguments are the outputs. After one step the
previous upper output becomes the new lower output and one successor
supplies the new upper output. Both graph updates run in parallel.
-/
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

private theorem initial (E : Env Γ) (nx : Pf Γ (number x) 512) (e : Pf Γ (empty i) 24)
    (sx : Pf Γ (successor x b) 24) : Pf Γ (addPair x b i) 4170 := by
  have nb := AddAdvance.isSuccNumber E nx sx
  exact addEmit (d:=4098) (sumZero E (pad nx (by decide)) e)
    (pad sx (by decide)) (sumZero E (pad nb (by decide)) e)

private theorem advanceLower (A : Data Γ) (h : Pf Γ (plus x i t) 48)
    (s : Pf Γ (successor i j) 24) (g : Pf Γ (successor t u) 48) :
    Pf Γ (plus x j u) 1368 := by
  let p := successor t u
  have a := advanceSum (v:=u) (A.map (Force.addContext Γ p))
    (pad (extra p h) (by decide)) (extra p s) (get List.mem_cons_self)
  exact a.inlineProof g

private theorem advanceBoth (A : Data Γ) (s : Pf Γ (successor i j) 24)
    (l : Pf Γ (plus x i t) 48) (g : Pf Γ (successor t u) 48)
    (r : Pf Γ (plus b i u) 48) : Pf Γ (addPair x b j) 1488 := by
  have old := advanceLower A l s g
  have nu := plusNumber r
  refine Values.pickSucc (p:=addPair x b j) (e:=1440) A (pad nu (by decide))
    ((addPairSize ..).trans (by decide)) ?_
  intro m Δ f k v nv sv
  rw [addPairMap]
  have step := advanceSum (A.map k) (pad (plusMap k r) (by decide)) (succMap k s) sv
  exact addEmit (d:=1368) (plusMap k old) (pad sv (by decide)) (pad step (by decide))

theorem adjacent (A : Data Γ) (I : AddInd Γ)
    (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512) : Pf Γ (addPoint x i) 4872 := by
  have c : Values.Cases Γ (addPoint 1 0) x 4176 := by
    refine ⟨addSmall,?_,?_⟩
    · intro m Δ f k a h
      rw [addTestAt]
      let p := successor (f x).succ 0
      have u := initial (b:=0) (i:=a.succ) ((A.map k).basis.env.next p)
        (num (bind Δ p) (num k nx)) (carry (bind Δ p) h) (get List.mem_cons_self)
      exact addClose (x:=f x) (i:=a) u
    intro m Δ f k a b s h
    rw [addTestAt] at h ⊢
    let p := successor (f x).succ 0
    have j := bind Δ p
    have z := Force.comp k j
    have t := carry j h
    rw [addPointMap] at t
    have v := addSpecialize (b:=0) t (get List.mem_cons_self)
    have r : Pf (p :: Δ.map (rename Fin.succ)) (addPair (f x).succ 0 b.succ) 1584 := by
      refine takeAddPair (p:=addPair (f x).succ 0 b.succ) (e:=1488) v (addPairSize ..) ?_
      intro l Θ g y t u m h r
      rw [addPairMap]
      have o := Force.comp z y
      have ns := succMap y (succMap j s)
      exact advanceBoth (A.map o) ns m h r
    exact pad (addClose (x:=f x) (i:=b) r) (by decide)
  rw [← addTestAt]
  exact c.induct A.seed I ni

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair.LeftProof
end
