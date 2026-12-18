import Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeStep

/-! # Addition and multiplication commute on internal numbers

Use the zero projection of one instance of the induction to discharge
the hypothesis of the common-output projection in another. Uniqueness
of the arithmetic graph then identifies the requested output. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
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
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

theorem run (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (point x y) (2^218+915) := by
  have a : Values.Cases Γ (point 1 0) x (2^218+219) := by
    refine ⟨by rw [pointDepth];decide,?_,?_⟩
    · intro m Δ f k i e
      rw [testAt]
      have E := (A.map k).basis.env
      have n := num k nx
      exact combine (d:=2^218+171) (pad (stageZero E e) (by decide))
        (pad (initialZero E n e) (by decide)) (pad (initialReady E n e) (by decide))
    intro m Δ f k i j s h
    rw [testAt] at h ⊢
    have b := A.map k
    have n := num k nx
    exact combine (d:=2^218+171) (pad (stageNext b.basis.env (takeStage h) s) (by decide))
      (pad (stepZero b n (takeZero h) s) (by decide))
      (stepReady b (closedMap k C) (L.map k) (closedMap k D) n (takeReady h) s)
  rw [← testAt]
  exact a.induct A.seed I ny

theorem beginAt (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) : Pf Γ (starts x) (2^218+970) := by
  let p := empty (0 : Fin (n+1))
  have k := bind Γ p
  have a := A.map k
  have h : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have z := run a (closedMap k C) (L.map k) (closedMap k D) (closedMap k I)
    (pad (a.basis.env.zero h) (by decide)) (num k nx)
  have v := ap (takeZero z) h
  apply v.impI.allI.enlarge _ (by decide)
  simp only [p,price,depth,AddAdvance.emptyDepth,zeroDepth]
  exact of_decide_eq_true rfl

theorem common (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (agree x y) (2^218+971) :=
  ap (takeReady (run A C L D I nx ny)) (beginAt A C L D I nx)

theorem decompose (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) : Pf Γ (casesF x) (2^220) := by
  have a := run A C L D I nx nx
  have b := a.left (by change price (point x x) ≤ K;rw [price,pointDepth];decide)
  exact pad (b.right (fit ((stageSize ..).trans (by decide)))) (by decide)

theorem addSmall (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (p : Pf Γ (plus x y z) 48) : Pf Γ (plus y x z) (2^219) := by
  have v := common A C L D I nx ny
  have h := v.left (by change price (agree x y) ≤ K;rw [price,agreeDepth];decide)
  refine pad (take (p:=plus y x z) (e:=26000) addSize h (by rw [Unpair.plusDepth];decide) ?_) (by decide)
  intro m Δ f k t l r
  rw [Line.rename_plus]
  have g : Pf Δ (plus (f x) (f y) t) 24 := l
  have w : Pf Δ (plus (f y) (f x) t) 24 := r
  have e := Unpair.LeftProof.sameAdd (A.map k) (closedMap k C) (pad g (by decide)) (plusMap k p)
  exact Unpair.LeftProof.moveOutput (A.map k).basis.env (pad e (by decide)) (pad w (by decide))

theorem mul (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (p : Pf Γ (prodF x y z) 48) : Pf Γ (prodF y x z) (2^220) := by
  have v := common A C L D I nx ny
  have h := v.right (by change price (agree x y) ≤ K;rw [price,agreeDepth];decide)
  refine pad (take (p:=prodF y x z) (e:=26000) mulSize h (by rw [Unpair.prodDepth];decide) ?_) (by decide)
  intro m Δ f k t l r
  rw [Line.rename_prod]
  have g : Pf Δ (prodF (f x) (f y) t) 24 := l
  have w : Pf Δ (prodF (f y) (f x) t) 24 := r
  have e := Unpair.LeftProof.sameMul (A.map k) (closedMap k C) (pad g (by decide)) (prodMap k p)
  exact Unpair.LeftProof.moveProduct (A.map k).basis.env (pad e (by decide)) (pad w (by decide))

theorem add (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (D : AddInd Γ)
    (I : Ind Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (p : Pf Γ (plus x y z) 48) : Pf Γ (plus y x z) (2^220) :=
  pad (addSmall A C L D I nx ny p) (by decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
