import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCover
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollEnter
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeQuantified
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSep

/-! # The antecedent of Collection covers the parameter set

For each member y of x, open the decoded implication on the actual
assignment with y at the head. Insert its existential witness into the
filtered ambient graph, retaining the two stacks on which it was proved.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth)
open Strong (Pf fit pad carry get extra ap)
open SetArithmetic (rename two)
open Row.MP (sat satMap satDepth)
open Probe.Logic (Read)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open MatrixEval (op)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (allAt memAt someAt)
local instance anteCodingPattern : MatrixEval.Coding Pattern := ⟨.lit, .node⟩

variable {n : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
    {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {X x y s a p q R u : Fin n}

def premise : Pattern := allAt (op 7 (memAt (.lit 0) (.lit 1)) (someAt .x))

private theorem atMember (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (ls : Pf Γ (.mem s (S 2)) 0) (ord : Pf Γ (ordered x s X) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q premise a)
    (ante : Pf Γ (sat (S 2) (S 3) a X) 0) (rows : Rows Γ (S 2) (S 3) p X R)
    (mem : Pf Γ (.mem y x) 0) (ly : Pf Γ (.mem y (S 2)) 0)
    (lu : Pf Γ (.mem u (S 2)) 0) (uy : Pf Γ (ordered y X u) 0) :
    Pf Γ (meet R (S 2) y) (2^235+80000) := by
  unfold premise at read
  obtain ⟨i,ni,code,v⟩ := readAllAt B lX na read ante ly uy
  obtain ⟨j,k,nj,nk,left,right,e⟩ := literalOp B lu ni code
  have stack : Stack Γ (S 2) u (two y x) := ⟨X,lX,ly,uy,s,ls,lx,ord,trivial⟩
  have eq := literalMember B paid lu stack 0 1 nj left
  have test : Pf Γ (sat (S 2) (S 3) j u) (2^235+25) :=
    eq.symm.use mem (fit (by rw [depth,depth,satDepth]; decide))
  have arrow : Pf Γ ((sat (S 2) (S 3) j u).imp (sat (S 2) (S 3) k u)) (2^233+40001) :=
    e.use v (fit (by simp only [Propositional.combine,depth,satDepth]; decide))
  refine pad (readSome (Q:=meet R (S 2) y) (d:=20048) B lu nk right (ap arrow test)
    ((meetSize ..).trans (by decide)) ?_) (by decide)
  intro m Δ f ext z w t lz zw _ _ head holds
  rw [meetMap]
  have lifted := carry ext uy
  rw [Order.renameOrdered] at lifted
  cases head
  exact meetIntro lz ((rows.map ext).enter (B.ground.map ext) (carry ext ly) lz lifted zw holds)

theorem total (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (lX : Pf Γ (.mem X (S 2)) 0) (lx : Pf Γ (.mem x (S 2)) 0)
    (ls : Pf Γ (.mem s (S 2)) 0) (ord : Pf Γ (ordered x s X) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q premise a)
    (ante : Pf Γ (sat (S 2) (S 3) a X) 0) (rows : Rows Γ (S 2) (S 3) p X R) :
    Pf Γ (collectOn R x (S 2)) (2^236) := by
  refine pad (coverIntro (d:=2^235+81000) ?_) (by decide)
  intro m Δ f i y mem
  have ly := Unary.Lookup.lower (B.ground.map i) (pad (carry i lx) (by decide)) mem
  let L := HF.Formula.mem y (f (S 2))
  let Q := meet (f R) (f (S 2)) y
  have l : Pf (L::Δ) L 0 := get List.mem_cons_self
  have b : Pf (L::Δ) Q (2^235+80128) := by
    refine withLivePair (Q:=Q) (d:=2^235+80000) ((B.ground.map i).map (Force.addContext Δ L))
      l (extra L (carry i lX)) ((meetSize ..).trans (by decide)) ?_
    intro o Θ g j u lu uy
    let e := Force.comp (Force.comp i (Force.addContext Δ L)) j
    have order := carry e ord
    have yes := carry e ante
    rw [Order.renameOrdered] at order
    rw [satMap] at yes
    unfold Q
    rw [meetMap]
    exact atMember (B.map e) paid (carry e lX) (carry e lx) (carry e ls)
      order (MP.numMap e na) (read.map e) yes (rows.map e) (carry j (extra L mem))
      (carry j l) lu uy
  exact pad (b.inlineProof ly) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end

