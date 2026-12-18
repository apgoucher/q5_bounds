import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialDiv

/-! # Adjoining the next factor of a common multiple

If x belongs to i+1, either x was an old index or x=i. In the first
case the old factor persists. In the second case it is exactly the
new factor.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (Div divIntro divSizeSmall rewriteMul)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry bind)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {M l i j x y z a b s u v : Fin n}

private theorem atEnd (A : Base Γ) (nm : Pf Γ (number M) 512)
    (sj : Pf Γ (successor i j) 24) (p : Pf Γ (prodF j M v) 0)
    (e : Pf Γ (.eq x i) 0) (s : Pf Γ (successor x y) 0) :
    Pf Γ (Div y v) 4000 := by
  have E := A.facts.data.basis.env
  have u := Unpair.shiftSucc E (pad e (by decide)) (pad s (by decide))
  let S := successor i y
  have q := (AddAdvance.sameSucc (b:=y) (E.push S) (extra S sj)
    (get List.mem_cons_self)).inlineProof u
  have r := rewriteMul A (pad q (by decide)) (pad (E.refl M) (by decide))
    (pad (E.refl v) (by decide)) (pad p (by decide))
  exact pad (divIntro nm r) (by decide)

private theorem atEarlier (A : Base Γ) (h : Pf Γ (Common i M) 0)
    (p : Pf Γ (prodF j M v) 0) (nx : Pf Γ (number x) 0)
    (xi : Pf Γ (.mem x i) 0) (s : Pf Γ (successor x y) 0) :
    Pf Γ (Div y v) (2^228+528) := by
  let D := Div y M
  have q := Common.hit h (pad nx (by decide)) xi s
  exact (push (D:=y) (A.map (Force.addContext Γ D))
    (get List.mem_cons_self) (extra D p)).inlineProof q

theorem Common.next (A : Base Γ) (nm : Pf Γ (number M) 512)
    (sj : Pf Γ (successor i j) 24) (h : Pf Γ (Common i M) 0)
    (p : Pf Γ (prodF j M v) 0) : Pf Γ (Common j v) (2^228 + 600) := by
  refine pad (Common.intro (d:=2^228+552) j v ?_) (by decide)
  intro m Δ f e x y nx member sy
  let P := HF.Formula.mem x (f i)
  let Q := HF.Formula.eq x (f i)
  have w := Values.succMap e sj
  have pp := Unpair.prodMap e p
  have u := carry e h
  rw [Common.map] at u
  have lr := ap (AddAdvance.successorTest (pad w (by decide)) x).1 member
  have l := atEarlier (x:=x) (A.map (Force.comp e (Force.addContext Δ P)))
    (extra P u) (extra P pp) (extra P nx) (get List.mem_cons_self) (extra P sy)
  have r := atEnd (x:=x) (A.map (Force.comp e (Force.addContext Δ Q)))
    (extra Q (Values.num e nm)) (extra Q w) (extra Q pp) (get List.mem_cons_self) (extra Q sy)
  exact Unpair.splitAt lr l r (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (divSizeSmall ..)

theorem Common.empty (ez : Pf Γ (LaverWA0.VonNeumannArithmetic.empty i) 24) (M : Fin n) :
    Pf Γ (Common i M) 100 := by
  refine pad (Common.intro (d:=60) i M ?_) (by decide)
  intro m Δ f e x y _ hx _
  have u : Pf Δ ((HF.Formula.mem x (f i)).imp .bot) 26 :=
    ((carry e ez).allE x).enlarge (of_decide_eq_true rfl) le_rfl
  let R := Div y (f M)
  apply (extra (R.imp .bot) (ap u hx)).impI.classical.enlarge _ (by decide)
  have : depth R ≤ 200 := divSizeSmall ..
  change max (max AddSeed.K (price ((R.imp .bot).imp .bot))) (price R) ≤ _
  simp only [price,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
