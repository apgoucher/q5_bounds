import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMultipleConflict
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialRead

/-! # An empty initial segment has the all-zero bit pattern -/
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

open MP.Witness.Reach.Pure (Mod)
variable {r D H : Fin n}

private theorem vacuous (u : Pf Γ .bot d) (cost : depth p ≤ 200) : Pf Γ p (d+10) := by
  apply (extra (p.imp .bot) u).impI.classical.enlarge _ le_rfl
  simp only [price,depth,AddSeed.K,GroundMatrix.Terms.Addition.cap]
  omega

private theorem initialBit (A : Base Γ) (m : Mod Γ M i s z D)
    (p : Pf Γ (.mem x M) 0) (ez : Pf Γ (empty r) 24)
    (one : Pf Γ (successor r v) 0) (nv : Pf Γ (number v) 512) (H : Fin n) :
    Pf Γ (Bit D H i r v) (2^230+64) := by
  let P := Div D v
  let Q := Mark H i r
  have ps : depth P ≤ 200 := divSizeSmall ..
  have qs : depth Q ≤ 200 := of_decide_eq_true rfl
  have no := notOne (A.map (Force.addContext Γ P)) (m.map (Force.addContext Γ P))
    (extra P nv) (extra P p) (extra P ez) (extra P one) (get List.mem_cons_self)
  have never : Pf (Q::Γ) ((HF.Formula.mem i r).imp .bot) 26 :=
    ((extra Q ez).allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have h : Pf (Q::Γ) Q 0 := get List.mem_cons_self
  have bad := ap never (h.left (of_decide_eq_true rfl))
  have f : Pf Γ (P.imp Q) (2^230+12) := (vacuous no qs).impI.enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  have g : Pf Γ (Q.imp P) 39 := (vacuous bad ps).impI.enlarge
    (max_le le_rfl (fit (by rw [depth]; omega))) le_rfl
  exact pad (f.andI g (fit ((Bit.size ..).trans (by decide)))) (by decide)

theorem product.start (A : Base Γ) (ez : Pf Γ (empty r) 24)
    (nr : Pf Γ (number r) 512) (p : Pf Γ (.mem x M) 0) (l H : Fin n) :
    Pf Γ (product l M H r) (2^231) := by
  refine pad (Values.pickSucc (p:=product l M H r) (e:=2^230+200)
    A.facts.data nr ((product.size ..).trans (by decide)) ?_) (by decide)
  intro m Δ f e v nv t
  rw [product.map]
  let S := successor (f r) v
  have a := Force.comp e (Force.addContext Δ S)
  have stage : Pf (S::Δ) (Stage (f l) (f M) (f H) (f r) v) (2^230+96) := by
    refine Stage.intro (d:=2^230+64) _ _ _ _ _ ?_
    intro b Ξ g j i s z D h _
    have m := Force.comp a j
    have one : Pf (S::Δ) S 0 := get List.mem_cons_self
    exact initialBit (A.map m) h (carry m p) (r:=g (f r)) (carry m ez)
      (Values.succMap j one) (Values.num j (pad (extra S nv) (by decide))) (g (f H))
  exact pad (product.intro (pad nv (by decide)) (stage.inlineProof t)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
