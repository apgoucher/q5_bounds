import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailPairs
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagBook

/-! # Opening the request at the positive comparison

The request specifies its second component r and hides the first under
a single guarded existential. Read the arithmetic graph on that exact
witness, then pass both components to the comparison.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf K pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {X x r z a u t y p : Fin n}

theorem withRequest (A : Base Γ) (h : Pf Γ (pairAt Line.requestRoot X r) 144)
    (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {l : Fin n → Fin m}, Force.extend l Γ Δ →
      ∀ x, Pf Δ (number x) 0 → Pf Δ (pairF x (l r) (l X)) 0 → Pf Δ (rename l Q) d) :
    Pf Γ Q (d+2^226) := by
  let S := Native.pair X.succ 0 r.succ
  let H := guard S
  have sz : depth H ≤ 800 := by
    change depth (guard (ex (andF (.eq 0 X.succ.succ) (Pairs.inside 1 r.succ.succ 0)))) ≤ _
    simp only [DecoderArithmetic.Path.guard,Pairs.inside,depth_and,depth_ex,depth,
      Row.MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have body : Pf (H :: Γ) Q (d+7000+96) := by
    refine Native.take (P:=S) (get List.mem_cons_self) sz
      (by unfold price Row.K; omega) ?_
    intro Δ e nx hx
    let j := Force.comp (Force.addContext Γ H) e
    let R := pairF 0 r.succ X.succ
    let k := Force.addContext Δ R
    let w := Force.addContext Δ S
    have p := Pairs.readPair (x:=0) (v:=X.succ) (y:=r.succ)
      (A.map (Force.comp j w)) (AddSeed.get List.mem_cons_self)
    have v := (p.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof hx
    have q := go (Force.comp j k) 0 (extra _ nx) (get List.mem_cons_self)
    exact pad (q.inlineProof v) (by omega)
  exact pad (body.inlineProof h) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
