import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeFarStep

/-! # Preparing the two index intervals for a quantified premise -/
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

theorem windowRead (p : Pf Γ (window k T s t z) 48)
    (zi : Pf Γ (successor z i) 0) (ij : Pf Γ (successor i j) 0)
    (jh : Pf Γ (successor j h) 0) :
    Pf Γ (halves k T s t i j h) 64 := by
  have sz := windowSize k T s t z
  have u := (p.allE i).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename] at u
  simp only [window,depth] at sz
  have v := (u.allE j).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename];omega))) le_rfl
  rw [Line.rename_comp,rename] at v
  have l := (v.allE h).enlarge (max_le le_rfl (fit (by
    simp only [depth,depth_rename];omega))) le_rfl
  rw [Line.rename_comp] at l
  simp only [rename,halvesMap] at l
  exact pad (ap (ap (ap l zi) ij) jh) (by decide)

theorem windowIntro (go : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i j h, Pf Δ (successor (g z) i) 0 → Pf Δ (successor i j) 0 →
    Pf Δ (successor j h) 0 → Pf Δ (halves k (g T) (g s) (g t) i j h) d) :
    Pf Γ (window k T s t z) (d+18) := by
  let P := successor z.succ.succ.succ 2
  let Q := successor (2 : Fin (n+3)) 1
  let V := successor (1 : Fin (n+3)) 0
  let H := Γ.map (rename Fin.succ)
  let B := H.map (rename Fin.succ)
  let C := P :: B.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have l : Force.extend Fin.succ H B := fun _ h => List.mem_map_of_mem h
  have e := Force.comp j (Force.comp l (Force.comp (Strong.bind B P)
    (Force.comp (Force.addContext C Q) (Force.addContext (Q::C) V))))
  have u := go e 2 1 0 (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  change Pf _ (halves k T.succ.succ.succ s.succ.succ.succ t.succ.succ.succ 2 1 0) _ at u
  have sz := halvesSize k T.succ.succ.succ s.succ.succ.succ t.succ.succ.succ 2 1 0
  apply u.impI.impI.impI.allI.allI.allI.enlarge _ le_rfl
  have ds {o} (a b : Fin o) : depth (successor a b) = 7 := rfl
  simp only [price,depth,Strong.K,P,Q,V,ds]
  omega

theorem numericStep (A : Base Γ) (ni : Pf Γ (number i) 0) (step : Pf Γ (successor i j) 0) :
    Pf Γ (number j) 750 := by
  let P := number i
  let Q := successor i j
  have a := AddAdvance.isSuccNumber (x:=i) (a:=j) ((A.facts.data.basis.env.push P).push Q)
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
  exact pad (((a.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof
    (extra P step)).inlineProof ni) (by decide)

private theorem halvesStep (C : Push Γ U T x s t s' t') (u : Pf Γ (halves k T s t w i j) 64)
    (nw : Pf Γ (number w) 0) (wi : Pf Γ (successor w i) 0)
    (ni : Pf Γ (number i) 0) (ij : Pf Γ (successor i j) 0)
    (nj : Pf Γ (number j) 0) (jh : Pf Γ (successor j h) 0) :
    Pf Γ (halves k T s' t' i j h) (2^233+2000) := by
  have sz := fit ((halvesSize k T s t w i j).trans (by decide))
  have b := u.left sz
  have r := u.right sz
  let L := far k T s t j
  let e := Force.addContext Γ L
  have v := extendFar (k:=k) (C.map e) (z:=j) (get List.mem_cons_self)
    (extra L nj) (extra L jh)
  have m := v.inlineProof r
  have d : Pf Γ (bound T s' t' (if k then j else i)) (2^232+20214) := by
    cases k
    · exact extendBound C (z:=w) (pad b (by decide)) (pad nw (by decide)) wi
    · exact extendBound C (z:=i) (pad b (by decide)) (pad ni (by decide)) ij
  exact pad (d.andI m (fit ((halvesSize k T s' t' i j h).trans (by decide)))) (by decide)

theorem pushWindow (C : Push Γ U T x s t s' t')
    (p : Pf Γ (window k T s t z) 48) (nw : Pf Γ (number w) 0)
    (zw : Pf Γ (successor z w) 0) :
    Pf Γ (window k T s' t' w) (2^233+5000) := by
  refine pad (windowIntro (d:=2^233+4900) ?_) (by decide)
  intro m Δ f e i j h wi ij jh
  have v := carry e p
  rw [windowMap] at v
  have wt := MP.numMap e nw
  have u := windowRead v (i:=f w) (carry e zw) wi ij
  let B := number i
  let D := number j
  let b := Force.addContext Δ B
  let l := Force.comp b (Force.addContext (B::Δ) D)
  have n := numericStep (C.base.map e) wt wi
  have q := numericStep ((C.base.map e).map b) (get List.mem_cons_self) (extra B ij)
  have y := halvesStep ((C.map e).map l) (extra D (extra B u)) (extra D (extra B wt))
    (extra D (extra B wi)) (get (.tail _ List.mem_cons_self)) (extra D (extra B ij))
    (get List.mem_cons_self) (extra D (extra B jh))
  exact pad ((y.inlineProof q).inlineProof n) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
