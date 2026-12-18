import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeFarPair

/-! # The predecessor of a distant index is distant in the previous window -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}

open Probe.Logic.Special.Alignment (extendBound shiftSame)
open Unary.Alignment (Push readAgree withTagZero takeBoth)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic.Commutative (pred decompose casesF)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {s' t' c L R : Fin n}

open Rejection.Trail.Native (casesAt)
open DecoderArithmetic
open MP.Witness.Reach
private theorem beforePred (A : Base Γ) (nz : Pf Γ (number z) 0) (sz : Pf Γ (successor z w) 0)
    (sx : Pf Γ (successor x i) 0) (out : Pf Γ ((HF.Formula.mem i w).imp .bot) 0) :
    Pf Γ ((HF.Formula.mem x z).imp .bot) 5000 := by
  let P := HF.Formula.mem x z
  let Q := successor z w
  let H := successor x i
  let N := number z
  have E := Force.comp (Force.comp (Force.addContext Γ P) (Force.addContext (P::Γ) Q))
    (Force.comp (Force.addContext (Q::P::Γ) H) (Force.addContext (H::Q::P::Γ) N))
  have F := A.map E
  have v := Unpair.successorBelow F.facts.data (Grow.comparisons F)
    (x:=x) (a:=i) (y:=z) (AddSeed.get (.tail _ List.mem_cons_self))
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have h := AddSeed.ap (AddAdvance.successorTest (a:=z) (b:=w)
    (AddSeed.get (Γ:=N::H::Q::P::Γ) (.tail _ (.tail _ List.mem_cons_self))) i).2 v
  have t := ((h.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra H (extra Q (extra P nz))))
  have p := (t.inlineProof (extra Q (extra P sx))).inlineProof (extra P sz)
  exact (ap (extra P out) p).impI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem beforeZero (A : Base Γ) (nz : Pf Γ (number z) 0) (sz : Pf Γ (successor z w) 0)
    (out : Pf Γ ((HF.Formula.mem i w).imp .bot) 0) :
    Pf (empty i :: Γ) .bot 3000 := by
  let P := empty i
  let Q := successor z w
  let N := number z
  have E := Force.comp (Force.addContext Γ P)
    (Force.comp (Force.addContext (P::Γ) Q) (Force.addContext (Q::P::Γ) N))
  have F := A.map E
  have v := Unpair.emptyBelow F.facts.data (Grow.comparisons F)
    (a:=i) (x:=z) (b:=w) (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get List.mem_cons_self) (AddSeed.get (.tail _ List.mem_cons_self))
  have h := ((v.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra Q (extra P nz))).inlineProof (extra P sz)
  exact pad (ap (extra P out) h) (by decide)

theorem farPred (A : Base Γ) (nz : Pf Γ (number z) 0) (sz : Pf Γ (successor z w) 0)
    (ni : Pf Γ (number i) 0) (out : Pf Γ ((HF.Formula.mem i w).imp .bot) 0)
    (small : depth P ≤ 2000)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
       Pf Δ (number 0) 0 → Pf Δ (successor 0 i.succ) 0 →
       Pf Δ ((HF.Formula.mem 0 z.succ).imp .bot) 0 → Pf Δ (rename Fin.succ P) d) :
    Pf Γ P (d+2^222) := by
  let N := number i
  have F := (A.map (Force.addContext Γ N)).facts
  have r := decompose (x:=i) F.data F.compare F.left F.addInd F.ind
    (AddSeed.get List.mem_cons_self)
  have cases := (r.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof ni
  let R := pred i
  have b : Pf (R::Γ) P (d+11000) := by
    refine pad (takeBoth (Q:=P) (d:=d+10000) (e:=0) (get List.mem_cons_self)
      (of_decide_eq_true rfl) small ?_) (by omega)
    intro Δ f nj st
    have e := Force.comp (Force.addContext Γ R) f
    let B := (HF.Formula.mem 0 z.succ).imp .bot
    have lt := beforePred (A.map e) (MP.numMap e nz) (w:=w.succ) (carry e sz)
      (i:=i.succ) st (carry e out)
    have u := go (Force.comp e (Force.addContext Δ B)) (extra B nj) (extra B st)
      (get List.mem_cons_self)
    exact pad (u.inlineProof lt) (by omega)
  let C := casesF i
  have zero : Pf (empty i :: Γ) P (d+11000) := by
    have h := beforeZero A nz sz out
    apply (extra (P.imp .bot) h).impI.classical.enlarge _ (by omega)
    simp only [price,depth,Strong.K]
    omega
  have left : Pf (empty i :: C :: Γ) P (d+11000) := zero.weaken (by
    intro p m; rcases List.mem_cons.mp m with rfl | u
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ u))
  have right : Pf (R :: C :: Γ) P (d+11000) := b.weaken (by
    intro p m; rcases List.mem_cons.mp m with rfl | u
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ u))
  have c := casesAt (P:=empty i) (R:=R) (Γ:=C::Γ) (Q:=P) (d:=d+11000)
    (get List.mem_cons_self) (of_decide_eq_true rfl)
    (by unfold price Strong.K; omega) left right
  exact pad (c.inlineProof cases) (by omega)

theorem extendFar (C : Push Γ U T h s t s' t') (p : Pf Γ (far k T s t z) 80)
    (nz : Pf Γ (number z) 0) (sz : Pf Γ (successor z w) 0) :
    Pf Γ (far k T s' t' w) (2^233) := by
  refine pad (farIntro (d:=2^232+33000+2^222) ?_) (by decide)
  intro m Δ f e i j ni out sh
  refine farPred (C.base.map e) (MP.numMap e nz) (w:=f w) (carry e sz) ni out
    ((pairOfSize ..).trans (by decide)) ?_
  intro Ξ u nx sx lt
  rw [pairOfMap]
  have v := carry (Force.comp e u) p
  rw [farMap] at v
  have s := carry u sh
  rw [shiftMap] at s
  exact farStep (C.map (Force.comp e u)) v nx (MP.numMap u ni) sx lt s

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
