import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflProp
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeBody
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

open MP.Tag (mapPair mapLit)
open GuardRewrite (Bi)
open Propositional (law)
open Probe.Logic.Special.Alignment (paired linkage)
open HistoryAgreement.Graph (Ground)
open private Probe.Logic.Special.Alignment.constantTo from Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflProp
open Source.Forcing.Arithmetic (prodF)
open private DecoderArithmetic.Unpair.LeftProof.initial from Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftStep
open private DecoderArithmetic.Values.upper from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitPair
variable {g : Fin n → Fin m} {τ : Fin n}

theorem zeroPair (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 0)
    (lit : AddSeed.Pf Γ (numeralF x 0) 0) :
    Pf Γ (pairF x x x) 6000 := by
  rw [numeralF] at lit
  have env := A.facts.data.basis.env
  have add := DecoderArithmetic.Unpair.sumZero env (AddSeed.pad nx (by decide))
    (AddSeed.pad lit (by decide))
  have mul := DecoderArithmetic.Unpair.LeftProof.initial env (AddSeed.pad nx (by decide))
    (AddSeed.pad lit (by decide))
  have empty : AddSeed.Pf Γ ((HF.Formula.mem x x).imp .bot) 2 :=
    (lit.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  let P := (HF.Formula.mem x x).imp .bot
  let Q := prodF x x x
  let R := plus x x x
  have sq := DecoderArithmetic.Values.upper (Γ:=R::Q::P::Γ) (x:=x) (y:=x) (u:=x) (v:=x) (z:=x)
    (AddSeed.get (.tail _ (.tail _ List.mem_cons_self)))
    (AddSeed.get (.tail _ List.mem_cons_self)) (AddSeed.get List.mem_cons_self)
    (AddSeed.get List.mem_cons_self)
  rw [DecoderArithmetic.Values.asPair] at sq
  have j := ((sq.inlineProof (AddSeed.extra Q (AddSeed.extra P add))).inlineProof
    (AddSeed.extra P mul)).inlineProof empty
  exact j.enlarge (by decide) (by decide)

theorem below {s t : Fin m} (g₁ : Force.extend g Γ Δ) (w : Pf Δ (agrees k (g U) (g T) s t (g z)) 0)
    (child : Pf Γ (body k U T D z a b) d) :
    Bi Δ (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t) Strong.K (d+34) := by
  have c := carry g₁ child
  rw [bodyMap] at c
  have u : Pf Δ (law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t)) (d+10) :=
    pad (bodyUse c w) (by omega)
  have h := fit (p:=law (sat (g U) (g D) (g a) s) (sat (g U) (g D) (g b) t))
    (by simp only [law,depth_and,depth,satDepth];decide)
  exact Bi.ofProofs (u.left h) (u.right h)

variable {j' i' : Fin n}

theorem stepBinary {op : Nat} (hop : op ∈ [5,6,7,8]) (A : Base Γ) (G : Ground Γ U)
    (na : Pf Γ (number a) 512) (ni : Pf Γ (number i) 512) (nj : Pf Γ (number j) 512)
    (label : Pf Γ (numeralF h op) 0) (outer : Pf Γ (pairF h r a) 0) (inner : Pf Γ (pairF i j r) 0)
    (nb : Pf Γ (number b) 512) (ni' : Pf Γ (number i') 512) (nj' : Pf Γ (number j') 512)
    (label' : Pf Γ (numeralF w op) 0) (outer' : Pf Γ (pairF w τ b) 0) (inner' : Pf Γ (pairF i' j' τ) 0)
    (child₁ : Pf Γ (body k U T D z i i') d)
    (child₂ : Pf Γ (body k U T D z j j') d) :
    Pf Γ (body k U T D z a b) (max d (2^232)+2400) := by
  refine bodyIntro (d:=max d (2^232)+2390) ?_
  intro m Δ g e s t u
  obtain ⟨l,r,_⟩ := unpack u
  have p := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad l (by decide))
    (MP.numMap e na) (MP.numMap e ni) (MP.numMap e nj)
    (mapLit e label) (mapPair e outer) (mapPair e inner)
  have q := Gate.binaryShort (D:=g D) op hop (A.map e) (G.map e) (pad r (by decide))
    (MP.numMap e nb) (MP.numMap e ni') (MP.numMap e nj')
    (mapLit e label') (mapPair e outer') (mapPair e inner')
  have bv := paired hop (below e u child₁) (below e u child₂)
  exact pad (linkage ((Gate.satCombineSize ..).trans (by decide))
    ((Gate.satCombineSize ..).trans (by decide)) p q bv) (by omega)

theorem bottom (A : Base Γ) (G : Ground Γ U)
    (nx : AddSeed.Pf Γ (number x) 0) (lit : AddSeed.Pf Γ (numeralF x 0) 0) :
    Pf Γ (body k U T D z x x) (2^232+10000) := by
  let P := pairF x x x
  have e := Force.addContext Γ P
  have base : Pf (P::Γ) (body k U T D z x x) (2^232+2400) := by
    refine bodyIntro (d:=2^232+2390) ?_
    intro m Δ g j s t u
    obtain ⟨l,r,_⟩ := unpack u
    have f := Force.comp e j
    have nx' : Pf Δ (number (g x)) 512 := (DecoderArithmetic.Values.num f nx).enlarge (by decide) (by decide)
    have n : Pf Δ (numeralF (g x) 0) 0 := mapLit f (lit.enlarge (by decide) le_rfl)
    have b := MP.Tag.mapPair j (get (d:=0) (p:=P) List.mem_cons_self)
    have p := Gate.constantShort (D:=g D) false (A.map f) (G.map f) (pad l (by decide))
      nx' nx' nx' n b n
    have q := Gate.constantShort (D:=g D) false (A.map f) (G.map f) (pad r (by decide))
      nx' nx' nx' n b n
    exact pad ((Probe.Logic.Special.Alignment.constantTo p q).andI (Probe.Logic.Special.Alignment.constantTo q p)
      (fit (by simp only [depth_and,depth,satDepth];decide))) (by decide)
  exact pad (base.inlineProof (zeroPair A nx lit)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
