import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAtomScanWrite
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeSlots

/-! # The two atomic rules of the schema scanner

Both rules use the same pair of slot assumptions. The depth stamp is
also chosen just once. The write guards separately ensure that the
particular codes issued to the row fit within the table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open Trail (Fits Stage)
open Probe.Calc (Tree)
open AtomScan (test)
variable {n m : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
  {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
  {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
  {L r R l M c v x y x₁ x₂ y₁ y₂ : Fin n}

private def atomicRows (k : Bool) : MatrixEval.P :=
  .both (writeBody (if k then 1 else 0) (test false 17 19) (test false 18 20))
    (writeBody (if k then 1 else 0) (test true 17 19) (test true 18 20))

private theorem atomsAt (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : Term.law ∈ Λ) (ny : AddSeed.Pf Γ (number y) 0)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (a₂ : Tree Γ st.slots ρ st.reg (.var 19) x₂ 3)
    (b₂ : Tree Γ st.slots ρ st.reg (.var 20) y₂ 3) (k : Bool) :
    Fits Γ (st.view ρ (atomsTest (if k then 1 else 0))) (2^241) := by
  refine openSlots (goal:=atomicRows k) run dep ny a₁ b₁ a₂ b₂ k ?_
  intro o Θ g j d1 d2 d3 one two three first second
  refine (withStamp (d:=2^238+24) (run.book.basis.map j) k
    (pos.map j).numeric (dep.map j).numeric ?_).pad (by decide)
  intro b Ξ f u i h w t z p
  let e := Force.comp j u
  have write := AtomScan.write (d1:=f d1) (d2:=f d2) (d3:=f d3) (run.map e) paid p (pos.map e) (dep.map e)
    (a₁.map e) (b₁.map e) (a₂.map e) (b₂.map e) (Strong.carry u one)
    (Strong.carry u two) (Strong.carry u three) (first.map u) (second.map u)
  exact Stage.both (write false) (write true)

theorem atoms (paid : Term.law ∈ Λ) : Branch G Λ atomsTest := by
  intro n Γ S L r R l M c v a ρ lim k m Δ g i x y u w z p nx ny nu nw nz np
  let b := ((a.place lim).map i).push x 15 (by decide)
  let b' := (b.push y 16 (by decide)).push u 17 (by decide)
  let j := ((b'.push w 18 (by decide)).push z 19 (by decide)).push p 20 (by decide)
  exact atomsAt (x:=x) (y:=y) (x₁:=u) (y₁:=w) (x₂:=z) (y₂:=p) j paid ny.num.arithmetic
    (.reg ⟨.there (.there (.there (.there (.there .here)))),rfl,rfl⟩ nx.num.arithmetic)
    (.reg ⟨.there (.there (.there (.there .here))),rfl,rfl⟩ ny.num.arithmetic)
    (.reg ⟨.there (.there (.there .here)),rfl,rfl⟩ nu.num.arithmetic)
    (.reg ⟨.there (.there .here),rfl,rfl⟩ nw.num.arithmetic)
    (.reg ⟨.there .here,rfl,rfl⟩ nz.num.arithmetic)
    (.reg ⟨.here,rfl,rfl⟩ np.num.arithmetic) k

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
