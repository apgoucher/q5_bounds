import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollectAnswer

/-! # Verification of an arbitrary Collection instance

The antecedent supplies totality on the parameter set. The rank's own
Collection law gives a cover. Its entries are read at the shifted codes
using the same relation and the same old assignment throughout.
-/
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
variable {X R Y W Z σ : Fin n} {G : HF.Formula 1} {S : Fin 6 → Fin n}
  {Λ : List (HF.Formula 0)} {l : Nat} {ρ : Fin l → Fin n}
open GuardRewrite (Bi)
open Row.Propositional (law combine)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (memAt allAt someAt)
open MatrixEval (op)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
attribute [local instance] instCodingPattern

namespace Coll

theorem consequent (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (M : Mark Γ true S z p q) (rows : Rows Γ (S 2) (S 3) p X R)
    (ls : Pf Γ (.mem s (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (rx : Pf Γ (ordered x s X) 0) (lX : Pf Γ (.mem X (S 2)) 0)
    (lb : Pf Γ (.mem b (S 2)) 0) (cover : Pf Γ (collectOn R x b) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q (someAt (allAt line)) a) :
    Pf Γ (sat (S 2) (S 3) a X) (2^237+130000) := by
  refine pad (underSome (d:=2^237+82000) B lX na read lb ?_) (by decide)
  intro m Δ f i t c rt lt nc rc
  refine pad (underAll (d:=2^237+42000) (B.map i) lt nc rc ?_) (by decide)
  intro l Θ g j y v a' ly ry lv na' read'
  have e := Force.comp i j
  have r := carry e rx
  have o := carry j rt
  rw [Order.renameOrdered] at r o
  have stk := stackThree (carry e ls) (carry e lx) r (carry e lX) (carry e lb) o
    (carry j lt) ly ry
  have u : Query Θ (g (f (S 2))) (g (f X)) (g (f b)) (g t) y v :=
    ⟨carry e lX,carry e lb,o,carry j lt,ly,ry,lv⟩
  refine pad (lineIntro (d:=2^237+41000) (B.map e) paid lv stk na' read' ?_) (by decide)
  intro a'' na'' read''
  let h := Force.addContext Θ (.mem y (g (f x)))
  let k := Force.comp e h
  have cov := carry k cover
  rw [collectMap] at cov
  exact answer (B.map k) paid (M.map k) (rows.map k) (u.map h)
    (MP.numMap h na'') (read''.map h) (get List.mem_cons_self) cov

end Coll

theorem collectionSemantic (available : Available G Λ)
    (paid : adjoinF ∈ Λ) (filter : RawSeparate.sepF Coll.H ∈ Λ) :
    Semantic G Λ true := by
  apply semanticOfOuter
  intro n Γ S z p q s x X a B M ls lx rx lX na read
  change Read Γ p q p q (op 7 Coll.premise (someAt (allAt Coll.line))) a at read
  obtain ⟨c,u,nc,nu,rc,ru,h⟩ := literalOp B lX na read
  let V := sat (S 2) (S 3) c X
  let W := sat (S 2) (S 3) u X
  let i := Force.addContext Γ V
  have out : Pf (V::Γ) W (2^236+2^237+140000) := by
    refine pad (Coll.filter (d:=2^236+(2^237+130000)+2000)
      ((B.map i).laws _ filter) (S 2) (S 3) p X (by unfold W; rw [satDepth]; decide) ?_) (by decide)
    intro m Δ f j R w
    have k := Force.comp i j
    have r := carry k rx
    rw [Order.renameOrdered] at r
    have antecedent := carry j (get List.mem_cons_self : Pf (V::Γ) V 0)
    unfold V at antecedent
    rw [satMap] at antecedent
    have t := Coll.total (B.map k) paid (carry k lX) (carry k lx) (carry k ls) r
      (MP.numMap k nc) (rc.map k) antecedent w
    unfold W
    rw [satMap]
    refine Coll.withCover (d:=2^237+130000) available (B.map k) w.sub (carry k lx) t
      (by rw [satDepth]; decide) ?_
    intro l Θ g a' b lb cover
    rw [satMap]
    have e := Force.comp k a'
    have o := carry e rx
    rw [Order.renameOrdered] at o
    have ne := MP.numMap e nu
    have re := ru.map e
    exact Coll.consequent (B.map e) paid (M.map e) (w.map a')
      (carry e ls) (carry e lx) o (carry e lX) lb cover ne re
  have arr : Pf Γ (.imp V W) (2^236+2^237+140000+2) :=
    out.impI.enlarge (max_le le_rfl (fit (by simp only [V,W,depth,satDepth]; decide))) le_rfl
  exact pad (h.symm.use arr (fit (by simp only [combine,depth,satDepth]; decide))) (by decide)

theorem collectionClause (available : Available G Λ) (paid : adjoinF ∈ Λ)
    (filter : RawSeparate.sepF Coll.H ∈ Λ) :
    Clause G Λ collTest := Semantic.collect (collectionSemantic available paid filter)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
